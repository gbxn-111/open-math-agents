import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R3_H2_R2
import Mathlib

/-!
# Effective height of Morse witnesses for Maxwell equilibria

Credit to @gbxn-111 for the proof of R3.H2.R2.H1.

We transfer any finite lower bound k for the nondegenerate count to
nonneutral integer data of height at most 2^(2^(B n^e)), keeping n fixed.
The argument bounds the height independently of k.

* Eliminate polynomial variables by a box version of Perron's argument
  with bounded integer coefficients. Use the lowest and highest coefficients
  in one variable to exclude zeros and to bound lifts locally.
* For an open set with boundary in an integer hypersurface, find a point
  on a bounded rational grid. Maximize the squared defining polynomial
  times a squared barrier, after tilting by generic powers of t. Eliminate
  the gradient, then take the initial coefficient in t. A positive root
  estimate and a Lipschitz bound control rounding.
* Parametrize an equilibrium polynomially using its position, the individual
  force vectors summing to zero and one scale per site, squaring the charges
  in the target. Eliminate the cleared force determinant and the squared
  norm of these variables to obtain an exceptional hypersurface.
* Off this hypersurface, compactness and local uniqueness prevent loss
  of a k-point sample in a limit. The open set of configurations admitting
  such a sample therefore satisfies the grid lemma. Clear denominators by
  scaling both sites and charges. Handle one charge separately.

The field and implicit function calculations below adapt the credited
R3.H1 proof. All eliminations and height estimates are in MaxwellHeight.
-/

/- ## Degree and coefficient estimates for integer polynomials -/

noncomputable section
namespace MaxwellHeight
open Finset Filter
open scoped Topology BigOperators

open MvPolynomial
variable {I J : Type} {α : Type*}

abbrev Poly (I : Type) := MvPolynomial I ℤ

/-- Sum of the absolute values of the coefficients. -/
def wt (p : Poly I) := ∑ m ∈ p.support, (coeff m p).natAbs

lemma wt_extend (p : Poly I) {s : Finset (I →₀ ℕ)} (h : p.support ⊆ s) :
    wt p = ∑ m ∈ s, (coeff m p).natAbs := by
  refine Finset.sum_subset h (fun m _ hm => ?_)
  have : coeff m p = 0 := by simpa [mem_support_iff] using hm
  rw [this]; rfl

lemma coeff_le_wt (p : Poly I) (m : I →₀ ℕ) : (coeff m p).natAbs ≤ wt p := by
  by_cases hm : m ∈ p.support
  · exact Finset.single_le_sum (f := fun j => (coeff j p).natAbs) (fun _ _ => Nat.zero_le _) hm
  · have : coeff m p = 0 := by simpa [mem_support_iff] using hm
    simp [this]

@[simp] lemma wt_monomial (m : I →₀ ℕ) (a : ℤ) : wt (monomial m a) = a.natAbs := by
  classical
  by_cases h : a = 0 <;> simp [wt, support_monomial, h]

@[simp] lemma wt_zero : wt (0 : Poly I) = 0 := by simp [wt]
@[simp] lemma wt_C (a : ℤ) : wt (C a : Poly I) = a.natAbs := wt_monomial _ _
@[simp] lemma wt_one : wt (1 : Poly I) = 1 := wt_monomial 0 1
@[simp] lemma wt_X (i : I) : wt (X i) = 1 := wt_monomial _ 1
@[simp] lemma wt_neg (p : Poly I) : wt (-p) = wt p := by simp [wt]

lemma wt_add (p q : Poly I) : wt (p + q) ≤ wt p + wt q := by
  classical
  rw [wt_extend (p+q) support_add, wt_extend p subset_union_left,
    wt_extend q (subset_union_right (s₁ := p.support)), ← sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by rw [coeff_add]; apply Int.natAbs_add_le

lemma wt_sub (p q : Poly I) : wt (p - q) ≤ wt p + wt q := by
  simpa [sub_eq_add_neg] using wt_add p (-q)

lemma wt_sum (s : Finset α) (p : α → Poly I) :
    wt (∑ i ∈ s, p i) ≤ ∑ i ∈ s, wt (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (wt_add _ _).trans (Nat.add_le_add_left ih _)

lemma wt_mul (p q : Poly I) : wt (p * q) ≤ wt p * wt q := by
  classical
  conv_lhs => rw [p.as_sum, q.as_sum, sum_mul]
  refine (wt_sum _ _).trans ?_
  unfold wt
  rw [sum_mul]
  refine sum_le_sum fun m hm => ?_
  rw [mul_sum, mul_sum]
  refine (wt_sum _ _).trans <| sum_le_sum fun k hk => ?_
  simp [monomial_mul, Int.natAbs_mul]

lemma wt_pow (p : Poly I) (d : ℕ) : wt (p ^ d) ≤ wt p ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, pow_succ]
    exact (wt_mul _ _).trans (Nat.mul_le_mul_right _ ih)

lemma wt_prod (s : Finset α) (p : α → Poly I) :
    wt (∏ i ∈ s, p i) ≤ ∏ i ∈ s, wt (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact (wt_mul _ _).trans (Nat.mul_le_mul_left _ ih)

lemma td_sum {s : Finset α} {p : α → Poly I} {D : ℕ}
    (h : ∀ i ∈ s, (p i).totalDegree ≤ D) :
    (∑ i ∈ s, p i).totalDegree ≤ D :=
  (totalDegree_finsetSum s p).trans (Finset.sup_le h)

lemma td_prod (s : Finset α) (p : α → Poly I) :
    (∏ i ∈ s, p i).totalDegree ≤ ∑ i ∈ s, (p i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

lemma expt_le {p : Poly I} {m : I →₀ ℕ} (hm : m ∈ p.support) (i : I) :
    m i ≤ p.totalDegree :=
  (le_degreeOf_of_mem_support i hm).trans (degreeOf_le_totalDegree p i)

lemma wt_pd (p : Poly I) (i : I) : wt (pderiv i p) ≤ wt p * p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  refine (wt_sum _ _).trans ?_
  rw [wt, sum_mul]
  refine sum_le_sum fun m hm => ?_
  rw [pderiv_monomial, wt_monomial, Int.natAbs_mul, Int.natAbs_natCast]
  exact Nat.mul_le_mul_left _ (expt_le hm i)

lemma td_pd [Fintype I] (p : Poly I) (i : I) :
    (pderiv i p).totalDegree ≤ Fintype.card I * p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  refine td_sum fun m hm => ?_
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans ?_
  rw [Finsupp.sum_fintype _ _ (by simp)]
  simpa using Finset.sum_le_sum (s := (univ : Finset I))
    (fun j _ => (Nat.sub_le (m j) ((Finsupp.single i 1 : I →₀ ℕ) j)).trans (expt_le hm j))

end MaxwellHeight
end

/- ## A bounded integer dependence -/

noncomputable section
namespace MaxwellHeight
open Finset Filter
open scoped Topology BigOperators

open MvPolynomial

variable {I L : Type} [Fintype I]

abbrev Idx (I : Type) (K : ℕ) := I → Fin (K+1)

def mIdx {K : ℕ} (u : Idx I K) : I →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (u i).val)

@[simp] lemma mIdx_app {K : ℕ} (u : Idx I K) (i : I) : mIdx u i = (u i).val := rfl

lemma mIdx_inj {K : ℕ} : Function.Injective (mIdx (I := I) (K := K)) := by
  intro u v huv
  funext i
  exact Fin.ext (congrArg (fun z : I →₀ ℕ => z i) huv)

lemma grid_ext {S : ℕ} {p q : Poly I} (hp : p.totalDegree ≤ S)
    (hq : q.totalDegree ≤ S)
    (h : ∀ u : Idx I S, coeff (mIdx u) p = coeff (mIdx u) q) : p = q := by
  ext m
  by_cases hm : ∀ i, m i ≤ S
  · let u : Idx I S := fun i => ⟨m i, Nat.lt_succ_of_le (hm i)⟩
    have e : mIdx u = m := by ext i; rfl
    simpa only [e] using h u
  · have aux (r : Poly I) (hr : r.totalDegree ≤ S) : coeff m r = 0 := by
      by_contra hc
      exact hm (fun i => (expt_le (mem_support_iff.mpr hc) i).trans hr)
    rw [aux p hp, aux q hq]

def pigeT (N W : ℕ) := 2 * N * W + 1

lemma pige_card (M N W : ℕ) (hM : 0 < M) (hN : 2*M ≤ N) :
    (2 * (N * (pigeT N W * W)) + 1) ^ M < (pigeT N W + 1) ^ N := by
  calc
    _ < ((pigeT N W + 1)^2)^M := by
      apply Nat.pow_lt_pow_left _ hM.ne'
      unfold pigeT
      nlinarith
    _ ≤ _ := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) hN

variable [Fintype L]

/-- Integral dependence by comparing the number of coefficient grids. -/
theorem grid_depend (a : L → Poly I) (S W : ℕ)
    (hD : ∀ l, (a l).totalDegree ≤ S) (hW : ∀ l, wt (a l) ≤ W)
    (hN : 2 * (S+1)^Fintype.card I ≤ Fintype.card L) :
    ∃ c : L → ℤ, (∃ l, c l ≠ 0) ∧ (∀ l, (c l).natAbs ≤ pigeT (Fintype.card L) W) ∧
      ∑ l, C (c l) * a l = 0 := by
  classical
  let N := Fintype.card L
  let T := pigeT N W
  let B := N * (T * W)
  let F := fun u : Idx L T => ∑ l, C ((u l).val : ℤ) * a l
  have hF (u : Idx L T) : (F u).totalDegree ≤ S := by
    refine td_sum fun l _ => (totalDegree_mul _ _).trans ?_
    simpa only [totalDegree_C, zero_add] using hD l
  have hFW (u : Idx L T) : wt (F u) ≤ B := by
    refine (wt_sum _ _).trans ?_
    have h (l : L) (_ : l ∈ (univ : Finset L)) :
        wt (C ((u l).val : ℤ) * a l) ≤ T * W := by
      refine (wt_mul _ _).trans (Nat.mul_le_mul ?_ (hW l))
      simp only [wt_C, Int.natAbs_natCast]
      exact Nat.le_of_lt_succ (u l).isLt
    simpa [B, N] using Finset.sum_le_sum h
  have hb (u : Idx L T) (v : Idx I S) :
      (coeff (mIdx v) (F u)).natAbs ≤ B := (coeff_le_wt _ _).trans (hFW u)
  let G : Idx L T → Idx I S → Fin (2*B+1) :=
    fun u v => ⟨(coeff (mIdx v) (F u) + (B : ℤ)).toNat, by have := hb u v; omega⟩
  have hcard : Fintype.card (Idx I S → Fin (2*B+1)) < Fintype.card (Idx L T) := by
    simp only [Idx, Fintype.card_fun, Fintype.card_fin]
    exact pige_card _ _ _ (by positivity) hN
  obtain ⟨u, v, huv, he⟩ := Fintype.exists_ne_map_eq_of_card_lt G hcard
  have hEq : F u = F v := by
    refine grid_ext (hF u) (hF v) fun m => ?_
    have e := congrArg Fin.val (congrFun he m)
    dsimp only [G] at e
    have h1 := hb u m
    have h2 := hb v m
    omega
  refine ⟨fun l => ((u l).val : ℤ) - ((v l).val : ℤ), ?_, ?_, ?_⟩
  · by_contra! h
    apply huv
    funext l
    exact Fin.ext (by have := h l; omega)
  · intro l
    change (((u l).val : ℤ) - ((v l).val : ℤ)).natAbs ≤ T
    have := (u l).isLt
    have := (v l).isLt
    omega
  · simp only [map_sub, sub_mul, sum_sub_distrib]
    exact sub_eq_zero.mpr hEq

end MaxwellHeight
end

/- ## Elimination with a rectangular set of exponents -/

noncomputable section
namespace MaxwellHeight
open Finset Filter
open scoped Topology BigOperators

open MvPolynomial
variable {I J : Type} [Fintype I] [Fintype J] {D H K : ℕ}

def perK (d D : ℕ) := 2 * ((d+1)*D + 1)^d
def perT (d D H : ℕ) :=
  pigeT ((perK d D+1)*(perK d D+1)^d) ((H+1)^((d+1)*perK d D))

lemma perK_enough (d D K : ℕ) (hK : perK d D ≤ K) :
    2 * ((d+1)*(K*D)+1)^d ≤ (K+1)*(K+1)^d := by
  have h : (d+1)*(K*D)+1 ≤ ((d+1)*D+1)*(K+1) := by nlinarith
  calc
    _ ≤ 2 * (((d+1)*D+1)*(K+1))^d := by gcongr
    _ = perK d D * (K+1)^d := by rw [mul_pow, ← mul_assoc]; rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

def pcol (f : J → Poly I) (g : Poly I) (l : Fin (K+1) × Idx J K) : Poly I :=
  (∏ j, f j ^ (l.2 j).val) * g ^ l.1.val

lemma pcol_degree (f : J → Poly I) (g : Poly I)
    (hf : ∀ j, (f j).totalDegree ≤ D) (hg : g.totalDegree ≤ D)
    (l : Fin (K+1) × Idx J K) :
    (pcol f g l).totalDegree ≤ (Fintype.card J+1)*(K*D) := by
  unfold pcol
  refine (totalDegree_mul _ _).trans ?_
  rw [add_mul, one_mul]
  refine Nat.add_le_add ((td_prod _ _).trans ?_) ((totalDegree_pow _ _).trans
    (Nat.mul_le_mul (Nat.le_of_lt_succ l.1.isLt) hg))
  have h (j : J) (_ : j ∈ (univ : Finset J)) :
      ((f j) ^ (l.2 j).val).totalDegree ≤ K*D :=
    (totalDegree_pow _ _).trans (Nat.mul_le_mul (Nat.le_of_lt_succ (l.2 j).isLt) (hf j))
  simpa using Finset.sum_le_sum h

lemma pcol_weight (f : J → Poly I) (g : Poly I)
    (hf : ∀ j, wt (f j) ≤ H) (hg : wt g ≤ H)
    (l : Fin (K+1) × Idx J K) :
    wt (pcol f g l) ≤ (H+1)^((Fintype.card J+1)*K) := by
  unfold pcol
  refine (wt_mul _ _).trans ?_
  rw [add_mul, one_mul, pow_add, mul_comm (Fintype.card J) K, pow_mul]
  have h (p : Poly I) (hp : wt p ≤ H) (j : Fin (K+1)) : wt (p^j.val) ≤ (H+1)^K :=
    (wt_pow _ _).trans ((Nat.pow_le_pow_left (hp.trans (Nat.le_succ H)) _).trans
      (Nat.pow_le_pow_right (by omega) (Nat.le_of_lt_succ j.isLt)))
  refine Nat.mul_le_mul ((wt_prod _ _).trans ?_) (h g hg l.1)
  simpa using Finset.prod_le_prod (s := (univ : Finset J))
    (fun _ _ => Nat.zero_le _) (fun j _ => h _ (hf j) (l.2 j))

/-- Quantitative algebraic dependence, with one variable singled out.
The coefficients of the relation are indexed by a rectangular grid. -/
theorem perron [DecidableEq J] (f : J → Poly I) (g : Poly I) (d : ℕ)
    (hI : Fintype.card I = d) (hJ : Fintype.card J = d)
    (hf : ∀ j, (f j).totalDegree ≤ D) (hg : g.totalDegree ≤ D)
    (wf : ∀ j, wt (f j) ≤ H) (wg : wt g ≤ H) :
    ∃ c : Fin (perK d D+1) × Idx J (perK d D) → ℤ,
      (∃ l, c l ≠ 0) ∧ (∀ l, (c l).natAbs ≤ perT d D H) ∧
      ∑ l, C (c l) * pcol f g l = 0 := by
  classical
  subst d
  let K := perK (Fintype.card I) D
  let L := Fin (K+1) × Idx J K
  have cardL : Fintype.card L = (K+1)*(K+1)^Fintype.card I := by
    simp only [L, Idx, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, hJ]
  have cols : 2 * ((Fintype.card J+1)*(K*D)+1)^Fintype.card I ≤ Fintype.card L := by
    rw [cardL, hJ]
    exact perK_enough _ _ _ le_rfl
  obtain ⟨c, hc, hT, he⟩ := grid_depend (pcol f g) _ _
    (pcol_degree f g hf hg) (pcol_weight f g wf wg) cols
  refine ⟨c, hc, ?_, he⟩
  rw [show Fintype.card (Fin (K+1) × Idx J K) = _ from cardL, hJ] at hT
  exact hT

def sliceP [DecidableEq J] (c : Fin (K+1) × Idx J K → ℤ) (r : Fin (K+1)) : Poly J :=
  ∑ u : Idx J K, monomial (mIdx u) (c (r,u))

variable [DecidableEq J]

lemma slice_coeff (c : Fin (K+1) × Idx J K → ℤ) (r : Fin (K+1)) (u : Idx J K) :
    coeff (mIdx u) (sliceP c r) = c (r,u) := by
  simp [sliceP, coeff_sum, coeff_monomial, mIdx_inj.eq_iff]

lemma slice_deg (c : Fin (K+1) × Idx J K → ℤ) (r : Fin (K+1)) :
    (sliceP c r).totalDegree ≤ Fintype.card J * K := by
  refine td_sum fun u _ => (totalDegree_monomial_le _ _).trans ?_
  rw [Finsupp.sum_fintype _ _ (by simp)]
  simpa using Finset.sum_le_sum (s := (univ : Finset J))
    (fun j _ => Nat.le_of_lt_succ (u j).isLt)

lemma slice_wt (c : Fin (K+1) × Idx J K → ℤ) (r : Fin (K+1))
    (h : ∀ l, (c l).natAbs ≤ H) : wt (sliceP c r) ≤ (K+1)^Fintype.card J * H := by
  refine (wt_sum _ _).trans ?_
  simp only [wt_monomial]
  simpa only [Idx, sum_const, card_univ, smul_eq_mul, Fintype.card_fun, Fintype.card_fin]
    using sum_le_sum (s := (univ : Finset (Idx J K))) (fun u _ => h (r,u))

lemma slice_relation (c : Fin (K+1) × Idx J K → ℤ) (f : J → Poly I) (g : Poly I)
    (h : ∑ l, C (c l) * pcol f g l = 0) :
    ∑ r, eval₂Hom C f (sliceP c r) * g ^ r.val = 0 := by
  rw [Fintype.sum_prod_type] at h
  rw [← h]
  refine sum_congr rfl fun r _ => ?_
  rw [sliceP, map_sum, sum_mul]
  refine sum_congr rfl fun u _ => ?_
  rw [eval₂Hom_monomial, Finsupp.prod_fintype _ _ (by simp)]
  simp only [pcol, mIdx_app, mul_assoc]

end MaxwellHeight
end

/- ## Excluding zeros on polynomial fibers -/

noncomputable section
namespace MaxwellHeight
open Finset Filter
open scoped Topology BigOperators

open MvPolynomial
variable {I J : Type} {D H K d : ℕ}

abbrev ev (x : I → ℝ) : Poly I →+* ℝ := eval₂Hom (Int.castRingHom ℝ) x

@[simp] lemma ev_C (x : I → ℝ) (c : ℤ) : ev x (C c) = (c : ℝ) := by
  simp [ev]

@[simp] lemma ev_X (x : I → ℝ) (i : I) : ev x (X i) = x i := by simp [ev]

def vals (f : J → Poly I) (x : I → ℝ) : J → ℝ := fun i => ev x (f i)

lemma ev_comp (f : J → Poly I) (x : I → ℝ) (p : Poly J) :
    ev x (eval₂Hom C f p) = ev (vals f x) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, hp, map_mul (ev (vals f x)), ev_X]; simp [vals]

lemma ev_cont (p : Poly I) : Continuous (fun x => ev x p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [ev_C]; exact continuous_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, ev_X]; exact hp.mul (continuous_apply i)

lemma vals_cont (f : J → Poly I) : Continuous (vals f) :=
  continuous_pi fun j => ev_cont (f j)

variable [Fintype I] [Fintype J]

def degEl (d D : ℕ) := d * perK d D
def wtEl (d D H : ℕ) := (perK d D + 1)^d * perT d D H

lemma dependence (f : J → Poly I) (g : Poly I)
    (hI : Fintype.card I = d) (hJ : Fintype.card J = d)
    (hf : ∀ j, (f j).totalDegree ≤ D) (hg : g.totalDegree ≤ D)
    (wf : ∀ j, wt (f j) ≤ H) (wg : wt g ≤ H) :
    ∃ A : Fin (perK d D+1) → Poly J,
      (∃ j, A j ≠ 0) ∧ (∀ j, (A j).totalDegree ≤ degEl d D) ∧
      (∀ j, wt (A j) ≤ wtEl d D H) ∧
      ∑ j, eval₂Hom C f (A j) * g ^ j.val = 0 := by
  classical
  obtain ⟨c, ⟨⟨j,u⟩, hu⟩, hc, he⟩ := perron f g d hI hJ hf hg wf wg
  refine ⟨sliceP c, ⟨j, ?_⟩, fun r => ?_, fun r => ?_, slice_relation c f g he⟩
  · intro hj
    exact hu (by rw [← slice_coeff c j u, hj, coeff_zero])
  · simpa only [hJ, degEl] using slice_deg c r
  · simpa only [hJ, wtEl] using slice_wt c r hc

omit [Fintype I] [Fintype J] in
lemma drop_low (f : J → Poly I) (g : Poly I) (hg : g ≠ 0)
    (A : Fin (K+1) → Poly J) (r : Fin (K+1))
    (hr : ∀ i, A i ≠ 0 → r ≤ i)
    (he : ∑ j, eval₂Hom C f (A j) * g ^ j.val = 0) :
    ∑ j, eval₂Hom C f (A j) * g ^ (j.val - r.val) = 0 := by
  apply (mul_left_inj' (pow_ne_zero r.val hg)).mp
  rw [zero_mul, sum_mul, ← he]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : A j = 0
  · simp [h]
  · rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (hr j h)]

theorem avoid_zero (f : J → Poly I) (g : Poly I) (g0 : g ≠ 0)
    (hI : Fintype.card I = d) (hJ : Fintype.card J = d)
    (hf : ∀ j, (f j).totalDegree ≤ D) (hg : g.totalDegree ≤ D)
    (wf : ∀ j, wt (f j) ≤ H) (wg : wt g ≤ H) :
    ∃ P : Poly J, P ≠ 0 ∧ P.totalDegree ≤ degEl d D ∧ wt P ≤ wtEl d D H ∧
      ∀ x, ev (vals f x) P ≠ 0 → ev x g ≠ 0 := by
  classical
  obtain ⟨A, ⟨j,hj⟩, hD, hW, he⟩ := dependence f g hI hJ hf hg wf wg
  let s := univ.filter (fun i => A i ≠ 0)
  obtain ⟨r, hr, hmin⟩ := s.exists_min_image id ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
  have hlow (i) (hi : A i ≠ 0) : r ≤ i := hmin i (mem_filter.mpr ⟨mem_univ _, hi⟩)
  refine ⟨A r, (mem_filter.mp hr).2, hD r, hW r, fun x hx hxg => hx ?_⟩
  have he' := congrArg (ev x) (drop_low f g g0 A r hlow he)
  simp only [map_sum, map_mul, map_pow, map_zero, ev_comp, hxg] at he'
  rw [sum_eq_single r] at he'
  · simpa using he'
  · intro i _ hi
    by_cases h : A i = 0
    · simp [h]
    · have hi' : r.val < i.val := show r < i from lt_of_le_of_ne (hlow i h) (Ne.symm hi)
      rw [zero_pow (by omega : i.val - r.val ≠ 0), mul_zero]
  · simp

end MaxwellHeight
end

/- ## Bounding the fibers locally -/

noncomputable section
namespace MaxwellHeight
open Finset Filter
open scoped Topology BigOperators

open MvPolynomial
variable {I J : Type} {D H K d : ℕ}

def revEval (A : Fin (K+1) → Poly J) (r : Fin (K+1)) (p : (J → ℝ) × ℝ) :=
  ∑ i, ev p.1 (A i) * p.2 ^ (r.val - i.val)

lemma revEval_cont (A : Fin (K+1) → Poly J) (r : Fin (K+1)) :
    Continuous (revEval A r) := by
  exact continuous_finsetSum _ fun i _ =>
    ((ev_cont (A i)).comp continuous_fst).mul (continuous_snd.pow _)

lemma revEval_zero (A : Fin (K+1) → Poly J) (r : Fin (K+1))
    (hr : ∀ i, A i ≠ 0 → i ≤ r) (y : J → ℝ) :
    revEval A r (y,0) = ev y (A r) := by
  unfold revEval
  rw [sum_eq_single r]
  · simp
  · intro i _ hi
    by_cases h : A i = 0
    · simp [h]
    · have hi' : i < r := lt_of_le_of_ne (hr i h) hi
      simp only [zero_pow (by omega : r.val - i.val ≠ 0), mul_zero]
  · simp

lemma revEval_inv (A : Fin (K+1) → Poly J) (r : Fin (K+1))
    (hr : ∀ i, A i ≠ 0 → i ≤ r) (y : J → ℝ) (t : ℝ) (ht : t ≠ 0)
    (he : ∑ i, ev y (A i) * t ^ i.val = 0) : revEval A r (y,t⁻¹) = 0 := by
  apply (mul_left_inj' (pow_ne_zero r.val ht)).mp
  unfold revEval
  rw [zero_mul, sum_mul, ← he]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : A i = 0
  · simp [h]
  · rw [mul_assoc, inv_pow, inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ ht) |>.mpr
      (show t^r.val = t^(r.val-i.val) * t^i.val by
        rw [← pow_add, Nat.sub_add_cancel (hr i h)])]

lemma top_bound (A : Fin (K+1) → Poly J) (r : Fin (K+1))
    (hr : ∀ i, A i ≠ 0 → i ≤ r) (y : J → ℝ) (hy : ev y (A r) ≠ 0) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ z in 𝓝 y, ∀ t : ℝ,
      (∑ i, ev z (A i) * t ^ i.val) = 0 → |t| ≤ B := by
  have h : {p | revEval A r p ≠ 0} ∈ 𝓝 (y,(0:ℝ)) :=
    ((revEval_cont A r).continuousAt.eventually_ne (by rwa [revEval_zero _ _ hr]))
  obtain ⟨s, hs, u, hu, hsu⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hu
  refine ⟨ε⁻¹, inv_pos.mpr hε, ?_⟩
  filter_upwards [hs] with z hz t ht
  by_contra! hlarge
  have hpos : 0 < |t| := lt_trans (inv_pos.mpr hε) hlarge
  have hmem : t⁻¹ ∈ u := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_inv]
    simpa using (one_div_lt_one_div_of_lt (inv_pos.mpr hε) hlarge)
  exact hsu (show (z,t⁻¹) ∈ s ×ˢ u from ⟨hz, hmem⟩)
    (revEval_inv A r hr z t (abs_pos.mp hpos) ht)

variable [Fintype I] [Fintype J]

theorem avoid_escape (f : J → Poly I) (g : Poly I)
    (hI : Fintype.card I = d) (hJ : Fintype.card J = d)
    (hf : ∀ j, (f j).totalDegree ≤ D) (hg : g.totalDegree ≤ D)
    (wf : ∀ j, wt (f j) ≤ H) (wg : wt g ≤ H) :
    ∃ P : Poly J, P ≠ 0 ∧ P.totalDegree ≤ degEl d D ∧ wt P ≤ wtEl d D H ∧
      ∀ y, ev y P ≠ 0 → ∃ B : ℝ, 0 < B ∧ ∀ᶠ z in 𝓝 y, ∀ x, vals f x = z → |ev x g| ≤ B := by
  classical
  obtain ⟨A, ⟨j,hj⟩, hD, hW, he⟩ := dependence f g hI hJ hf hg wf wg
  let s := univ.filter (fun i => A i ≠ 0)
  obtain ⟨r, hr, hmax⟩ := s.exists_max_image id ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
  have htop (i) (hi : A i ≠ 0) : i ≤ r := hmax i (mem_filter.mpr ⟨mem_univ _, hi⟩)
  refine ⟨A r, (mem_filter.mp hr).2, hD r, hW r, fun y hy => ?_⟩
  obtain ⟨B, hB, hb⟩ := top_bound A r htop y hy
  refine ⟨B,hB,?_⟩
  filter_upwards [hb] with z hz x hx
  subst z
  apply hz
  simpa only [map_sum, map_mul, map_pow, map_zero, ev_comp] using congrArg (ev x) he

end MaxwellHeight
end

/- ## Separating weights and a lower bound for positive roots -/

noncomputable section
namespace MaxwellHeight
open Finset Filter
open scoped Topology BigOperators

open MvPolynomial
variable {I : Type} {K : ℕ}

/-- Positive integer weights separating exponents in a finite box.
Only existence matters, since the weights will go into the perturbation,
never into the height estimate. -/
lemma weights_aux (s : Finset I) (K : ℕ) :
    ∃ w : I → ℕ, (∀ i, 0 < w i) ∧ ∀ u v : Idx I K,
      (∑ i ∈ s, w i * (u i).val) = (∑ i ∈ s, w i * (v i).val) → ∀ i ∈ s, u i = v i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 1, by simp, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨w, hw, hi⟩ := ih
    let B := ∑ i ∈ s, w i * K
    let z := Function.update w a (B+1)
    have hz (i) (hi : i ∈ s) : z i = w i :=
      Function.update_of_ne (show i ≠ a by rintro rfl; contradiction) _ _
    have hsum (u : Idx I K) : (∑ i ∈ insert a s, z i * (u i).val) =
        (B+1) * (u a).val + ∑ i ∈ s, w i * (u i).val := by
      rw [sum_insert ha, show z a = B+1 from Function.update_self ..]
      exact congrArg _ (sum_congr rfl fun i h => by rw [hz i h])
    have hbound (u : Idx I K) : (∑ i ∈ s, w i * (u i).val) ≤ B :=
      sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (u i).isLt)
    refine ⟨z, ?_, fun u v he => ?_⟩
    · intro i
      by_cases h : i = a
      · simp [h, z]
      · simpa [z, h] using hw i
    rw [hsum, hsum] at he
    have hlt (u v : Idx I K) (h : (u a).val < (v a).val) :
        (B+1) * (u a).val + (∑ i ∈ s, w i * (u i).val) <
        (B+1) * (v a).val + ∑ i ∈ s, w i * (v i).val := by
      have hstep := Nat.mul_le_mul_left (B+1) (show (u a).val+1 ≤ (v a).val from h)
      rw [mul_add, mul_one] at hstep
      have := hbound u
      omega
    have heq : u a = v a := by
      apply Fin.ext
      exact le_antisymm (le_of_not_gt (fun h => (hlt v u h).ne he.symm))
        (le_of_not_gt (fun h => (hlt u v h).ne he))
    rw [heq] at he
    intro i h
    rcases mem_insert.mp h with rfl|h
    · exact heq
    · exact hi u v (Nat.add_left_cancel he) i h

variable [Fintype I]

def wtExp (w : I → ℕ) (u : Idx I K) := ∑ i, w i * (u i).val

theorem weights (I : Type) [Fintype I] (K : ℕ) :
    ∃ w : I → ℕ, (∀ i, 0 < w i) ∧ Function.Injective (wtExp (K := K) w) := by
  obtain ⟨w, hw, hi⟩ := weights_aux (univ : Finset I) K
  exact ⟨w, hw, fun u v h => funext fun i => hi u v h i (mem_univ i)⟩

omit [Fintype I] in
lemma small_root (a : Fin (K+1) → ℤ) (H : ℕ) (ha : ∃ i, a i ≠ 0)
    (hb : ∀ i, (a i).natAbs ≤ H) (m : ℝ) (hm : 0 < m)
    (he : ∑ i, (a i : ℝ) * m ^ i.val = 0) :
    1 ≤ (((K+1)*H + 1 : ℕ) : ℝ) * m := by
  classical
  by_cases hbig : 1 ≤ m
  · exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.le_add_left 1 _) hbig
  obtain ⟨j, hj⟩ := ha
  let s := univ.filter (fun i => a i ≠ 0)
  obtain ⟨r, hr, hmin⟩ := s.exists_min_image id ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
  have hw : (1 : ℝ) ≤ |(a r : ℝ)| := by
    have h : 1 ≤ (a r).natAbs := Int.natAbs_pos.mpr (mem_filter.mp hr).2
    exact_mod_cast (show (1:ℤ) ≤ |a r| by rw [← Int.natCast_natAbs]; exact_mod_cast h)
  have hbound (i : Fin (K+1)) (hi : i ∈ univ.erase r) :
      |(a i : ℝ) * m ^ i.val| ≤ (H:ℝ) * (m ^ r.val * m) := by
    by_cases h : a i = 0
    · rw [h]; push_cast; simp only [zero_mul, abs_zero]; positivity
    have hri : r < i := lt_of_le_of_ne (hmin i (mem_filter.mpr ⟨mem_univ _, h⟩))
      (Ne.symm (mem_erase.mp hi).1)
    rw [abs_mul, abs_pow, abs_of_pos hm, ← pow_succ]
    have hbi : |(a i : ℝ)| ≤ (H : ℝ) := by
      exact_mod_cast (show |a i| ≤ (H:ℤ) by rw [← Int.natCast_natAbs]; exact_mod_cast hb i)
    exact mul_le_mul hbi
      (pow_le_pow_of_le_one hm.le (le_of_not_ge hbig) (show r.val+1 ≤ i.val from hri))
      (by positivity) (by positivity)
  rw [← add_sum_erase _ _ (mem_univ r)] at he
  have hsize : (↑(univ.erase r).card : ℝ) ≤ (K:ℝ)+1 := by
    exact_mod_cast (show (univ.erase r).card ≤ K+1 from
      (card_le_univ _).trans (by simp))
  apply le_of_mul_le_mul_right _ (pow_pos hm r.val)
  calc
    _ ≤ |(a r : ℝ) * m ^ r.val| := by rw [abs_mul, abs_pow, abs_of_pos hm]; gcongr
    _ = |∑ i ∈ univ.erase r, (a i : ℝ) * m ^ i.val| := by
      rw [eq_neg_of_add_eq_zero_left he, abs_neg]
    _ ≤ ∑ i ∈ univ.erase r, |(a i : ℝ) * m ^ i.val| := abs_sum_le_sum_abs ..
    _ ≤ ∑ _i ∈ univ.erase r, (H:ℝ) * (m ^ r.val * m) := sum_le_sum hbound
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      push_cast
      have h := mul_le_mul_of_nonneg_right hsize
        (show 0 ≤ (H:ℝ) * (m ^ r.val * m) by positivity)
      nlinarith [show 0 ≤ m^r.val * m by positivity]

end MaxwellHeight
end

/- ## Specialization at the lowest power of the perturbation -/

noncomputable section
namespace MaxwellHeight
open Finset Filter
open scoped Topology BigOperators

open MvPolynomial
variable {I : Type} [Fintype I] [DecidableEq I] {K H : ℕ}

abbrev Terms (I : Type) (K : ℕ) := Fin (K+1) × Idx I K

/-- Remove the lowest perturbation weight, then specialize at zero.
The surviving terms have the same exponent vector in the first d variables. -/
theorem initial_root (c : Terms I K → ℤ) (hc : ∃ l, c l ≠ 0)
    (hT : ∀ l, (c l).natAbs ≤ H) (w : I → ℕ) (hw : Function.Injective (wtExp (K := K) w))
    (v : ℝ → ℝ) (m : ℝ) (hm : 0 < m) (hv : Tendsto v (𝓝[>] 0) (𝓝 m))
    (he : ∀ᶠ t in 𝓝[>] (0:ℝ),
      ∑ l, (c l : ℝ) * (t ^ wtExp w l.2 * v t ^ l.1.val) = 0) :
    1 ≤ (((K+1)*H + 1 : ℕ) : ℝ) * m := by
  classical
  obtain ⟨j, hj⟩ := hc
  let s := univ.filter fun l => c l ≠ 0
  obtain ⟨r, hr, hmin⟩ := s.exists_min_image (fun l => wtExp w l.2)
    ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
  let W := wtExp w r.2
  have hW (l) (hl : c l ≠ 0) : W ≤ wtExp w l.2 := hmin l (mem_filter.mpr ⟨mem_univ _,hl⟩)
  let G : ℝ × ℝ → ℝ := fun p =>
    ∑ l, (c l : ℝ) * (p.1 ^ (wtExp w l.2 - W) * p.2 ^ l.1.val)
  have hG : Continuous G := by unfold G; fun_prop
  have hzero : ∀ᶠ t in 𝓝[>] (0:ℝ), G (t, v t) = 0 := by
    filter_upwards [he, self_mem_nhdsWithin] with t ht ht0
    have hpos : 0 < t := ht0
    apply (mul_left_inj' (pow_ne_zero W hpos.ne')).mp
    unfold G
    rw [zero_mul, sum_mul, ← ht]
    refine sum_congr rfl fun l _ => ?_
    by_cases hl : c l = 0
    · simp [hl]
    · dsimp only
      rw [mul_assoc, mul_right_comm (t ^ _) (v t ^ _), ← pow_add,
        Nat.sub_add_cancel (hW l hl)]
  have hcont : Tendsto (fun t => G (t, v t)) (𝓝[>] (0:ℝ)) (𝓝 (G (0,m))) :=
    hG.continuousAt.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id |>.prodMk_nhds hv)
  have hgm : G (0,m) = 0 := tendsto_nhds_unique hcont
    (tendsto_const_nhds.congr' (EventuallyEq.symm hzero))
  apply small_root (fun i => c (i,r.2)) H ⟨r.1, (mem_filter.mp hr).2⟩
    (fun i => hT _) m hm
  unfold G at hgm
  rw [Fintype.sum_prod_type] at hgm
  rw [← hgm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single r.2]
  · simp [W]
  · intro u _ hu
    by_cases hl : c (i,u) = 0
    · simp [hl]
    · have hne : W ≠ wtExp w u := fun heq => hu (hw heq.symm)
      have hlt : W < wtExp w u := lt_of_le_of_ne (hW _ hl) hne
      simp only [zero_pow (show wtExp w u - W ≠ 0 by omega), zero_mul, mul_zero]
  · simp

def gapFactor (d D H : ℕ) := (perK d D + 1) * perT d D H + 1

theorem perturb_bound {d D : ℕ} (f : I → Poly I) (g : Poly I) (hd : Fintype.card I = d)
    (hf : ∀ j, (f j).totalDegree ≤ D) (hg : g.totalDegree ≤ D)
    (wf : ∀ j, wt (f j) ≤ H) (wg : wt g ≤ H)
    (m : ℝ) (hm : 0 < m)
    (h : ∀ w : I → ℕ, (∀ i, 0 < w i) →
      ∃ x : ℝ → (I → ℝ), Tendsto (fun t => ev (x t) g) (𝓝[>] 0) (𝓝 m) ∧
        ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i, ev (x t) (f i) = t ^ (w i)) :
    1 ≤ (gapFactor d D H : ℝ) * m := by
  obtain ⟨c,hc,hT,he⟩ := perron f g d hd hd hf hg wf wg
  obtain ⟨w, hw, hinj⟩ := weights I (perK d D)
  obtain ⟨x, hx, heq⟩ := h w hw
  refine initial_root c hc hT w hinj _ m hm hx ?_
  filter_upwards [heq] with t ht
  have e := congrArg (ev (x t)) he
  simp only [pcol, map_sum, ev_C, map_mul, map_prod, map_zero, map_pow, ht,
    ← pow_mul, Finset.prod_pow_eq_pow_sum] at e
  exact e

end MaxwellHeight
end

/- ## Lower bound on a positive maximum -/

noncomputable section
namespace MaxwellHeight
open Finset Filter
open scoped Topology BigOperators

open MvPolynomial
variable {I : Type} [DecidableEq I]

def axis (x : I → ℝ) (i : I) (s : ℝ) : I → ℝ :=
  fun j => x j + s * (if i = j then 1 else 0)

@[simp] lemma axis_zero (x : I → ℝ) (i : I) : axis x i 0 = x := by
  ext j
  simp [axis]

lemma axis_deriv (x : I → ℝ) (i j : I) : HasDerivAt (fun s => axis x i s j)
    (if i = j then (1:ℝ) else 0) 0 := by
  simpa [axis] using (((hasDerivAt_id' (0:ℝ)).mul_const
    (if i = j then (1:ℝ) else 0)).const_add (x j))

lemma pd_ev (x : I → ℝ) (i : I) (P : Poly I) :
    HasDerivAt (fun s => ev (axis x i s) P) (ev x (pderiv i P)) 0 := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [ev_C, pderiv_C, map_zero]
    exact hasDerivAt_const ..
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p j hp =>
    have hd := hp.mul (axis_deriv x i j)
    simp only [axis_zero] at hd
    simp only [map_mul, ev_X, Derivation.leibniz, smul_eq_mul, map_add, pderiv_X]
    convert hd using 1 <;> try rfl
    by_cases he : i = j
    · subst j
      simp [add_comm, mul_comm]
    · simp [he, Pi.single_eq_of_ne (Ne.symm he), mul_comm]

variable [Fintype I]

def tilt (b x : I → ℝ) := ∑ i, b i * x i

lemma tilt_deriv (b x : I → ℝ) (i : I) :
    HasDerivAt (fun s => tilt b (axis x i s)) (b i) 0 := by
  have h (j : I) (_ : j ∈ (univ : Finset I)) :=
    (axis_deriv x i j).const_mul (b j)
  simpa [tilt] using HasDerivAt.fun_sum h

lemma tilt_abs (b x : I → ℝ) (hx : ∀ i, |x i| ≤ 1) : |tilt b x| ≤ ∑ i, |b i| := by
  refine (abs_sum_le_sum_abs ..).trans <| sum_le_sum fun i _ => ?_
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hx i)

lemma tilt_max (s : Set (I → ℝ)) (P : Poly I) (b x : I → ℝ)
    (hs : s ∈ 𝓝 x) (hx : IsMaxOn (fun y => ev y P - tilt b y) s x) (i : I) :
    ev x (pderiv i P) = b i := by
  have ha : Continuous (axis x i) := by unfold axis; fun_prop
  have ht : Tendsto (axis x i) (𝓝 0) (𝓝 x) := by simpa only [axis_zero] using
    (ha.continuousAt (x := 0)).tendsto
  have hloc : IsLocalMax (fun t => ev (axis x i t) P - tilt b (axis x i t)) 0 := by
    filter_upwards [ht hs] with t h
    simp only [axis_zero]
    exact hx h
  exact sub_eq_zero.mp (hloc.hasDerivAt_eq_zero ((pd_ev x i P).sub (tilt_deriv b x i)))

/-- Perturb the objective linearly. Only the maximum values have to converge,
so no choice of a continuous path of optimizers is required. -/
theorem perturb_max (s : Set (I → ℝ)) (hs : IsCompact s)
    (hbox : ∀ x ∈ s, ∀ i, |x i| ≤ 1) (P : Poly I)
    (hint : ∀ x ∈ s, 0 < ev x P → s ∈ 𝓝 x)
    (p : I → ℝ) (hp : p ∈ s) (hp0 : 0 < ev p P) (hmax : IsMaxOn (fun x => ev x P) s p)
    (w : I → ℕ) (hw : ∀ i, 0 < w i) :
    ∃ x : ℝ → (I → ℝ), Tendsto (fun t => ev (x t) P) (𝓝[>] 0) (𝓝 (ev p P)) ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i, ev (x t) (pderiv i P) = t ^ (w i) := by
  let b := fun (t : ℝ) i => t ^ w i
  have hc (t : ℝ) : Continuous (fun x => ev x P - tilt (b t) x) :=
    (ev_cont P).sub (by unfold tilt; fun_prop)
  have hex (t : ℝ) := hs.exists_isMaxOn ⟨p,hp⟩ (hc t).continuousOn
  choose x hx hmx using hex
  let U := fun t : ℝ => ∑ i, |b t i|
  have hU : Continuous U := by unfold U b; fun_prop
  have hU0 : U 0 = 0 := by simp [U, b, zero_pow (hw _).ne']
  have hlim : Tendsto U (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [hU0] using (hU.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hlo (t : ℝ) : ev p P - 2 * U t ≤ ev (x t) P := by
    have h : ev p P - tilt (b t) p ≤ ev (x t) P - tilt (b t) (x t) := hmx t hp
    have hp' : |tilt (b t) p| ≤ U t := tilt_abs _ _ (hbox p hp)
    have hx' : |tilt (b t) (x t)| ≤ U t := tilt_abs _ _ (hbox _ (hx t))
    linarith [(abs_le.mp hp').2, (abs_le.mp hx').1]
  have htop (t : ℝ) : ev (x t) P ≤ ev p P := hmax (hx t)
  have ht : Tendsto (fun t => ev (x t) P) (𝓝[>] 0) (𝓝 (ev p P)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa only [mul_zero, sub_zero] using (tendsto_const_nhds (x := ev p P)).sub (hlim.const_mul 2))
      tendsto_const_nhds hlo htop
  refine ⟨x, ht, ?_⟩
  filter_upwards [ht.eventually (lt_mem_nhds hp0)] with t ht
  exact tilt_max s P (b t) _ (hint _ (hx t) ht) (hmx t)

def gap (d D H : ℕ) := gapFactor d ((d+1)*D) (H*(D+1))

theorem max_bound {d D H : ℕ} (hd : Fintype.card I = d)
    (s : Set (I → ℝ)) (hs : IsCompact s)
    (hbox : ∀ x ∈ s, ∀ i, |x i| ≤ 1) (P : Poly I)
    (hP : P.totalDegree ≤ D) (hW : wt P ≤ H)
    (hint : ∀ x ∈ s, 0 < ev x P → s ∈ 𝓝 x)
    (p : I → ℝ) (hp : p ∈ s) (hp0 : 0 < ev p P) (hmax : IsMaxOn (fun x => ev x P) s p) :
    1 ≤ (gap d D H : ℝ) * ev p P := by
  apply perturb_bound (fun i => pderiv i P) P hd _ _ _ _ _ hp0
    (perturb_max s hs hbox P hint p hp hp0 hmax)
  · intro j
    exact (td_pd _ _).trans (Nat.mul_le_mul (by omega) hP)
  · exact hP.trans (Nat.le_mul_of_pos_left _ (by omega))
  · intro j
    exact (wt_pd _ _).trans (Nat.mul_le_mul hW (by omega))
  · exact hW.trans (Nat.le_mul_of_pos_right _ (by omega))

end MaxwellHeight
end

/- ## Lipschitz estimates in the cube -/

noncomputable section
namespace MaxwellHeight
open Finset Filter
open scoped Topology BigOperators

open MvPolynomial
variable {I : Type}

lemma mul_delta {a b c d : ℝ} (ha : |a| ≤ 1) (hd : |d| ≤ 1) :
    |a*b-c*d| ≤ |a-c| + |b-d| := by
  calc
    _ = |(a-c)*d + a*(b-d)| := by congr 1; ring
    _ ≤ |(a-c)*d| + |a*(b-d)| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hd)
        (mul_le_of_le_one_left (abs_nonneg _) ha)

lemma pow_delta {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (n : ℕ) :
    |a^n - b^n| ≤ n * |a-b| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, Nat.cast_succ, add_mul, one_mul]
    refine (mul_delta ?_ hb).trans (add_le_add ih le_rfl)
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) ha

lemma prod_delta (s : Finset I) {x y : I → ℝ} (hx : ∀ i, |x i| ≤ 1)
    (hy : ∀ i, |y i| ≤ 1) :
    |(∏ i ∈ s, x i) - ∏ i ∈ s, y i| ≤ ∑ i ∈ s, |x i - y i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha, sum_insert ha]
    refine (mul_delta (hx a) ?_).trans (add_le_add le_rfl ih)
    rw [abs_prod]
    exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun i _ => hy i)

variable [Fintype I]

lemma mono_delta {p : Poly I} {m : I →₀ ℕ} (hm : m ∈ p.support)
    {x y : I → ℝ} (hx : ∀ i, |x i| ≤ 1) (hy : ∀ i, |y i| ≤ 1)
    {δ : ℝ} (hδ : 0 ≤ δ) (hxy : ∀ i, |x i - y i| ≤ δ) :
    |ev x (monomial m (coeff m p)) - ev y (monomial m (coeff m p))| ≤
      ((coeff m p).natAbs : ℝ) * (Fintype.card I * (p.totalDegree : ℝ) * δ) := by
  rw [ev, ev, eval₂Hom_monomial, eval₂Hom_monomial, Finsupp.prod_fintype _ _ (by simp),
    Finsupp.prod_fintype _ _ (by simp), ← mul_sub, abs_mul]
  have hc : |(Int.castRingHom ℝ) (coeff m p)| = ((coeff m p).natAbs : ℝ) := by
    simp
  rw [hc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hx' (i : I) : |x i ^ m i| ≤ 1 := by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hx i)
  have hy' (i : I) : |y i ^ m i| ≤ 1 := by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hy i)
  refine (prod_delta univ hx' hy').trans ?_
  have h (i : I) (_ : i ∈ (univ : Finset I)) :
      |x i ^ m i - y i ^ m i| ≤ (p.totalDegree : ℝ) * δ :=
    (pow_delta (hx i) (hy i) _).trans (mul_le_mul (by exact_mod_cast expt_le hm i)
      (hxy i) (abs_nonneg _) (by positivity))
  simpa [mul_assoc] using sum_le_sum h

theorem ev_lip (p : Poly I) {x y : I → ℝ}
    (hx : ∀ i, |x i| ≤ 1) (hy : ∀ i, |y i| ≤ 1)
    {δ : ℝ} (hδ : 0 ≤ δ) (hxy : ∀ i, |x i - y i| ≤ δ) :
    |ev x p - ev y p| ≤ (wt p : ℝ) * (Fintype.card I * (p.totalDegree : ℝ) * δ) := by
  conv_lhs => rw [p.as_sum, map_sum, map_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  rw [wt, Nat.cast_sum, sum_mul]
  exact sum_le_sum fun _ hm => mono_delta hm hx hy hδ hxy

def meshN (d D H : ℕ) := gap d D H * (H * (d * D)) + 1

lemma meshN_pos (d D H : ℕ) : 0 < meshN d D H := Nat.succ_pos _

lemma mesh_pos {d D H : ℕ} (hd : Fintype.card I = d)
    (p : Poly I) (hP : p.totalDegree ≤ D) (hW : wt p ≤ H)
    {x y : I → ℝ} (hx : ∀ i, |x i| ≤ 1) (hy : ∀ i, |y i| ≤ 1)
    (hxy : ∀ i, |x i - y i| ≤ (meshN d D H : ℝ)⁻¹)
    (hgap : 1 ≤ (gap d D H : ℝ) * ev x p) : 0 < ev y p := by
  have hN : 0 < (meshN d D H : ℝ) := by exact_mod_cast meshN_pos d D H
  have hdim : (Fintype.card I : ℝ) = d := by exact_mod_cast hd
  have h := ev_lip p hx hy (inv_pos.mpr hN).le hxy
  have h1 : ev x p - ev y p ≤ (H:ℝ) * (d * (D:ℝ) * (meshN d D H : ℝ)⁻¹) := by
    rw [hdim] at h
    exact (le_abs_self _).trans <| h.trans (by gcongr)
  have h2 : (gap d D H : ℝ) * (ev x p - ev y p) < 1 := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left h1 (by positivity)) ?_
    simp only [← mul_assoc]
    rw [← div_eq_mul_inv]
    rw [div_lt_iff₀ hN, one_mul]
    unfold meshN
    push_cast
    nlinarith
  by_contra! hy'
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) (gap d D H)) hy']

end MaxwellHeight
end

/- ## Rounding along a segment -/

noncomputable section
namespace MaxwellHeight
open Finset Filter
open scoped Topology BigOperators

open MvPolynomial
variable {I : Type} {N d D H : ℕ}

lemma floor_unit (x : ℝ) (hx : |x| ≤ 1) (hN : 0 < N) :
    ∃ z : ℤ, z.natAbs ≤ N ∧ |(z:ℝ) / N| ≤ 1 ∧ |x - (z:ℝ) / N| ≤ (N:ℝ)⁻¹ := by
  let z := ⌊x*N⌋
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  have h1 : (z:ℝ) ≤ x * N := Int.floor_le _
  have h2 : x * N < (z:ℝ) + 1 := Int.lt_floor_add_one _
  have h3 : -(N : ℤ) ≤ z := by
    apply Int.le_floor.mpr
    push_cast
    nlinarith [(abs_le.mp hx).1]
  have h4 : (z:ℝ) ≤ N := by nlinarith [(abs_le.mp hx).2]
  have h5 : |(z:ℝ)| ≤ N := abs_le.mpr ⟨by exact_mod_cast h3, h4⟩
  refine ⟨z, ?_, ?_, ?_⟩
  · have hz : |z| ≤ (N:ℤ) := by exact_mod_cast h5
    rw [← Int.natCast_natAbs] at hz
    exact_mod_cast hz
  · rw [abs_div, abs_of_pos hNr, div_le_iff₀ hNr, one_mul]
    exact h5
  · rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hNr).mpr h1)), ← one_div,
      le_div_iff₀ hNr, sub_mul, div_mul_cancel₀ _ hNr.ne']
    linarith

lemma seg_unit {x y z : I → ℝ} (hx : ∀ i, |x i| ≤ 1) (hy : ∀ i, |y i| ≤ 1)
    {δ : ℝ} (hxy : ∀ i, |x i - y i| ≤ δ) (hz : z ∈ segment ℝ x y) :
    (∀ i, |z i| ≤ 1) ∧ (∀ i, |x i - z i| ≤ δ) := by
  obtain ⟨a,b,ha,hb,hab,rfl⟩ := hz
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  constructor
  · intro i
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    nlinarith [hx i, hy i]
  · intro i
    rw [show x i - (a * x i + b * y i) = b * (x i - y i) by
      linear_combination -x i * hab, abs_mul, abs_of_nonneg hb]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith : b ≤ 1)).trans (hxy i)

def unitBox (I : Type) := {x : I → ℝ | ∀ i, |x i| < 1}

lemma closure_unit {U : Set (I → ℝ)} (hu : U ⊆ unitBox I) :
    IsCompact (closure U) ∧ ∀ x ∈ closure U, ∀ i, |x i| ≤ 1 := by
  let S := Set.pi Set.univ (fun _ : I => Set.Icc (-1:ℝ) 1)
  have hc : IsCompact S := isCompact_univ_pi fun _ => isCompact_Icc
  have hm : closure U ⊆ S := closure_minimal
    (fun x hx i _ => abs_le.mp (hu hx i).le) hc.isClosed
  exact ⟨hc.of_isClosed_subset isClosed_closure hm, fun x hx i =>
    abs_le.mpr (hm hx i (Set.mem_univ i))⟩

variable [Fintype I]

lemma unit_open (I : Type) [Fintype I] : IsOpen (unitBox I) := by
  rw [show unitBox I = ⋂ i : I, {x : I → ℝ | |x i| < 1} by ext x; simp [unitBox]]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt (continuous_apply i).abs continuous_const

/-- A common denominator for every relatively clopen region cut out by a
single integral polynomial in the unit box. -/
theorem grid_point (hd : Fintype.card I = d)
    (U : Set (I → ℝ)) (hu : IsOpen U) (hu' : U ⊆ unitBox I)
    (P : Poly I) (hP : P.totalDegree ≤ D) (hW : wt P ≤ H)
    (hstart : ∃ x ∈ U, 0 < ev x P)
    (hclose : ∀ x ∈ closure U, 0 < ev x P → x ∈ U) :
    ∃ z : I → ℤ, (∀ i, (z i).natAbs ≤ meshN d D H) ∧
      (fun i => (z i : ℝ) / meshN d D H) ∈ U := by
  classical
  obtain ⟨p,hp,hpos⟩ := hstart
  obtain ⟨hc,hbox⟩ := closure_unit hu'
  obtain ⟨x,hx,hmax⟩ := hc.exists_isMaxOn ⟨p,subset_closure hp⟩ (ev_cont P).continuousOn
  have hx0 : 0 < ev x P := hpos.trans_le (hmax (subset_closure hp))
  have hint (z) (hz : z ∈ closure U) (h : 0 < ev z P) : closure U ∈ 𝓝 z :=
    mem_of_superset (hu.mem_nhds (hclose _ hz h)) subset_closure
  have hgap := max_bound hd _ hc hbox P hP hW hint x hx hx0 hmax
  choose z hz hy hxy using fun i => floor_unit (x i) (hbox x hx i) (meshN_pos d D H)
  let y := fun i => (z i : ℝ) / meshN d D H
  refine ⟨z,hz,?_⟩
  have hseg : IsPreconnected (segment ℝ x y) := (convex_segment x y).isPreconnected
  refine hseg.subset_of_closure_inter_subset hu ⟨x, left_mem_segment ℝ x y,
    hclose _ hx hx0⟩ ?_ (right_mem_segment ℝ x y)
  intro v hv
  obtain ⟨hv',hv''⟩ := seg_unit (hbox _ hx) hy hxy hv.2
  exact hclose _ hv.1 (mesh_pos hd P hP hW (hbox _ hx) hv' hv'' hgap)

end MaxwellHeight
end

/- ## An effective rational point in an open set with algebraic boundary -/

noncomputable section
namespace MaxwellHeight
open Finset Filter
open scoped Topology BigOperators

open MvPolynomial
variable {I : Type} {d D H : ℕ}

lemma box_unique (P : Poly I) (s : I → Set ℝ) (h : ∀ i, (s i).Infinite)
    (hz : ∀ x ∈ Set.pi Set.univ s, ev x P = 0) : P = 0 := by
  apply MvPolynomial.map_injective (Int.castRingHom ℝ) (by exact Int.cast_injective)
  apply MvPolynomial.funext_set s h
  intro x hx
  rw [eval_map, map_zero, map_zero]
  exact hz x hx

variable [Fintype I]

lemma dense_good (P : Poly I) (hP : P ≠ 0) (U : Set (I → ℝ)) (hu : IsOpen U)
    (hne : U.Nonempty) : ∃ x ∈ U, ev x P ≠ 0 := by
  classical
  obtain ⟨x, hx⟩ := hne
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp (hu.mem_nhds hx)
  by_contra! h
  apply hP
  refine box_unique P (fun i => Set.Ioo (x i - ε) (x i + ε))
    (fun i => Set.Ioo_infinite (by linarith)) ?_
  intro y hy
  apply h y
  apply hb
  rw [Metric.mem_ball, dist_pi_lt_iff hε]
  intro i
  obtain ⟨hi,hi'⟩ := hy i (Set.mem_univ _)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

def wall (I : Type) [Fintype I] : Poly I := ∏ i : I, (1 - X i ^ 2)

lemma wall_nz (I : Type) [Fintype I] : wall I ≠ 0 := by
  intro h
  have he := congrArg (ev (fun _ => 0)) h
  simp only [wall, map_prod, map_sub, map_one, map_pow, ev_X, map_zero] at he
  simp at he

lemma wall_deg (I : Type) [Fintype I] : (wall I).totalDegree ≤ Fintype.card I * 2 := by
  refine (td_prod _ _).trans ?_
  have h (i : I) (_ : i ∈ (univ : Finset I)) : (1 - X i ^ 2 : Poly I).totalDegree ≤ 2 := by
    refine (totalDegree_sub _ _).trans (max_le (by simp) ((totalDegree_pow _ _).trans ?_))
    simp
  simpa using sum_le_sum h

lemma wall_wt (I : Type) [Fintype I] : wt (wall I) ≤ 2 ^ Fintype.card I := by
  refine (wt_prod _ _).trans ?_
  have h (i : I) (_ : i ∈ (univ : Finset I)) : wt (1 - X i ^ 2) ≤ 2 := by
    refine (wt_sub _ _).trans ?_
    have := wt_pow (X i) 2
    simp only [wt_X, one_pow] at this
    rw [wt_one]
    omega
  simpa using prod_le_prod (fun _ _ => Nat.zero_le _) h

lemma wall_in {x : I → ℝ} (hx : ∀ i, |x i| ≤ 1) (hw : ev x (wall I) ≠ 0) : x ∈ unitBox I := by
  intro i
  apply lt_of_le_of_ne (hx i)
  intro hi
  apply hw
  rw [wall, map_prod]
  refine prod_eq_zero (mem_univ i) ?_
  have h := congrArg (fun t : ℝ => t^2) hi
  simp only [sq_abs, one_pow] at h
  rw [map_sub, map_one, map_pow, ev_X, h, sub_self]

def denom (d D H : ℕ) := meshN d (2 * (D + d*2)) ((H * 2^d)^2)

lemma denom_pos (d D H : ℕ) : 0 < denom d D H := meshN_pos ..

/-- Effective selection from an open set with algebraic boundary.
No dependence on the number of connected components or on a description
of the open set itself enters the estimate. -/
theorem select_grid (hd : Fintype.card I = d) (V : Set (I → ℝ))
    (hV : IsOpen V) (hv : (V ∩ unitBox I).Nonempty) (P : Poly I)
    (hP : P ≠ 0) (hD : P.totalDegree ≤ D) (hH : wt P ≤ H)
    (hclose : ∀ x ∈ closure V, ev x P ≠ 0 → x ∈ V) :
    ∃ z : I → ℤ, (∀ i, (z i).natAbs ≤ denom d D H) ∧
      (fun i => (z i : ℝ) / denom d D H) ∈ V ∧
      ev (fun i => (z i : ℝ) / denom d D H) P ≠ 0 := by
  classical
  let Q := P * wall I
  have hQ : Q ≠ 0 := mul_ne_zero hP (wall_nz _)
  have hdQ : (Q^2).totalDegree ≤ 2 * (D + d*2) := by
    refine (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ ((totalDegree_mul _ _).trans
      (Nat.add_le_add hD ?_)))
    simpa only [hd] using wall_deg I
  have hwQ : wt (Q^2) ≤ (H * 2^d)^2 := by
    refine (wt_pow _ _).trans (Nat.pow_le_pow_left
      ((wt_mul _ _).trans (Nat.mul_le_mul hH ?_)) _)
    simpa only [hd] using wall_wt I
  let U := (V ∩ unitBox I) ∩ {x | ev x Q ≠ 0}
  have hu : IsOpen U := (hV.inter (unit_open _)).inter (isOpen_ne_fun (ev_cont Q) continuous_const)
  have us : U ⊆ unitBox I := fun _ hx => hx.1.2
  obtain ⟨x,hx,hxQ⟩ := dense_good Q hQ _ (hV.inter (unit_open _)) hv
  have he : ∃ x ∈ U, 0 < ev x (Q^2) :=
    ⟨x, ⟨hx,hxQ⟩, by rw [map_pow]; exact sq_pos_of_ne_zero hxQ⟩
  have hc (y) (hy : y ∈ closure U) (hpos : 0 < ev y (Q^2)) : y ∈ U := by
    rw [map_pow] at hpos
    have hn : ev y Q ≠ 0 := fun he => by rw [he] at hpos; norm_num at hpos
    have hmul : ev y P * ev y (wall I) ≠ 0 := by rw [← map_mul]; exact hn
    refine ⟨⟨hclose y (closure_mono (show U ⊆ V from fun _ h => h.1.1) hy)
      (left_ne_zero_of_mul hmul), wall_in ((closure_unit us).2 _ hy) (right_ne_zero_of_mul hmul)⟩, hn⟩
  obtain ⟨z, hz, hzu⟩ := grid_point hd U hu us (Q^2) hdQ hwQ he hc
  refine ⟨z,hz,hzu.1.1,?_⟩
  have hn : ev (fun i => (z i : ℝ) / denom d D H) (P * wall I) ≠ 0 := hzu.2
  rw [map_mul] at hn
  exact left_ne_zero_of_mul hn

end MaxwellHeight
end

/- ## Uniform estimates for the size of the grid -/

noncomputable section
namespace MaxwellHeight
open Finset Filter
open scoped Topology BigOperators

/-- Bookkeeping for two levels of exponentials, uniform in the number of sites. -/
def Modest (f : ℕ → ℕ) : Prop := ∃ B e : ℕ, ∀ n : ℕ, 0 < n → f n ≤ B * n ^ e

def ExpOf (P : (ℕ → ℕ) → Prop) (f : ℕ → ℕ) : Prop :=
  ∃ g, P g ∧ ∀ n : ℕ, 0 < n → f n ≤ 2 ^ g n

abbrev Single := ExpOf Modest
abbrev Double := ExpOf Single

variable {f g : ℕ → ℕ}

lemma modest_c (a : ℕ) : Modest (fun _ => a) := ⟨a, 0, by simp⟩
lemma modest_n : Modest (fun n => n) := ⟨1,1,by simp⟩

lemma Modest.add (hf : Modest f) (hg : Modest g) : Modest (fun n => f n + g n) := by
  obtain ⟨a,b,hf⟩ := hf
  obtain ⟨c,d,hg⟩ := hg
  refine ⟨a+c, b+d, fun n hn => ?_⟩
  rw [add_mul]
  exact Nat.add_le_add ((hf n hn).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (by omega))))
    ((hg n hn).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (by omega))))

lemma Modest.mul (hf : Modest f) (hg : Modest g) : Modest (fun n => f n * g n) := by
  obtain ⟨a,b,hf⟩ := hf
  obtain ⟨c,d,hg⟩ := hg
  refine ⟨a*c, b+d, fun n hn => ?_⟩
  rw [pow_add, mul_mul_mul_comm]
  exact Nat.mul_le_mul (hf n hn) (hg n hn)

structure GrowthRules (P : (ℕ → ℕ) → Prop) : Prop where
  const : ∀ a : ℕ, P (fun _ => a)
  add : ∀ {f g}, P f → P g → P (fun n => f n + g n)
  mul : ∀ {f g}, P f → P g → P (fun n => f n * g n)

lemma modestRules : GrowthRules Modest := ⟨modest_c, Modest.add, Modest.mul⟩

variable {P : (ℕ → ℕ) → Prop}

lemma promote (hf : P f) : ExpOf P f :=
  ⟨f,hf,fun n _ => (Nat.lt_two_pow_self (n := f n)).le⟩

lemma GrowthRules.exp (R : GrowthRules P) : GrowthRules (ExpOf P) := by
  refine ⟨fun a => promote (R.const a), ?_, ?_⟩
  · intro f g hf hg
    obtain ⟨u,hu,hfu⟩ := hf
    obtain ⟨v,hv,hgv⟩ := hg
    refine ⟨_,R.add (R.add hu hv) (R.const 1),fun n hn => ?_⟩
    have hf' := (hfu n hn).trans (Nat.pow_le_pow_right (by norm_num : 0 < 2)
      (Nat.le_add_right (u n) (v n)))
    have hg' := (hgv n hn).trans (Nat.pow_le_pow_right (by norm_num : 0 < 2)
      (Nat.le_add_left (v n) (u n)))
    dsimp
    rw [pow_succ]
    omega
  · intro f g hf hg
    obtain ⟨u,hu,hfu⟩ := hf
    obtain ⟨v,hv,hgv⟩ := hg
    refine ⟨_,R.add hu hv,fun n hn => ?_⟩
    rw [pow_add]
    exact Nat.mul_le_mul (hfu n hn) (hgv n hn)

lemma GrowthRules.pow (R : GrowthRules P) (hf : ExpOf P f) (hg : P g) :
    ExpOf P (fun n => f n ^ g n) := by
  obtain ⟨u,hu,hfu⟩ := hf
  refine ⟨_,R.mul hu hg,fun n hn => ?_⟩
  rw [pow_mul]
  exact Nat.pow_le_pow_left (hfu n hn) _

lemma srules : GrowthRules Single := modestRules.exp
lemma drules : GrowthRules Double := srules.exp

lemma single_perK (hf : Modest f) (hg : Single g) :
    Single (fun n => perK (f n) (g n)) :=
  srules.mul (srules.const 2)
    (modestRules.pow (srules.add (srules.mul (promote (hf.add (modest_c 1))) hg)
      (srules.const 1)) hf)

variable {h : ℕ → ℕ}

lemma double_perT (hf : Modest f) (hg : Single g) (hh : Double h) :
    Double (fun n => perT (f n) (g n) (h n)) := by
  have hK := single_perK hf hg
  have hL := srules.add hK (srules.const 1)
  have hN := srules.mul hL (modestRules.pow hL hf)
  have hM := srules.mul (promote (hf.add (modest_c 1))) hK
  exact drules.add (drules.mul (drules.mul (drules.const 2) (promote hN))
    (srules.pow (drules.add hh (drules.const 1)) hM)) (drules.const 1)

lemma single_degEl (hf : Modest f) (hg : Single g) :
    Single (fun n => degEl (f n) (g n)) :=
  srules.mul (promote hf) (single_perK hf hg)

lemma double_wtEl (hf : Modest f) (hg : Single g) (hh : Double h) :
    Double (fun n => wtEl (f n) (g n) (h n)) :=
  drules.mul (promote (modestRules.pow
    (srules.add (single_perK hf hg) (srules.const 1)) hf)) (double_perT hf hg hh)

lemma double_gapFactor (hf : Modest f) (hg : Single g) (hh : Double h) :
    Double (fun n => gapFactor (f n) (g n) (h n)) :=
  drules.add (drules.mul (promote (srules.add (single_perK hf hg) (srules.const 1)))
    (double_perT hf hg hh)) (drules.const 1)

lemma double_meshN (hf : Modest f) (hg : Single g) (hh : Double h) :
    Double (fun n => meshN (f n) (g n) (h n)) := by
  have hgap := double_gapFactor hf (srules.mul (promote (hf.add (modest_c 1))) hg)
    (drules.mul hh (promote (srules.add hg (srules.const 1))))
  exact drules.add (drules.mul hgap (drules.mul hh (promote (srules.mul (promote hf) hg))))
    (drules.const 1)

lemma double_denom (hf : Modest f) (hg : Single g) (hh : Double h) :
    Double (fun n => denom (f n) (g n) (h n)) :=
  double_meshN hf
    (srules.mul (srules.const 2) (srules.add hg (promote (hf.mul (modest_c 2)))))
    (srules.pow (drules.mul hh (promote (modestRules.pow (srules.const 2) hf))) (srules.const 2))

lemma Double.bound (hf : Double f) :
    ∃ B e : ℕ, ∀ n : ℕ, 0 < n → f n ≤ 2 ^ (2 ^ (B * n ^ e)) := by
  obtain ⟨g, ⟨h, ⟨B,e,hm⟩, hh⟩, hg⟩ := hf
  exact ⟨B,e,fun n hn => (hg n hn).trans (Nat.pow_le_pow_right (by norm_num)
    ((hh n hn).trans (Nat.pow_le_pow_right (by norm_num) (hm n hn))))⟩

end MaxwellHeight
end

/- ## Field identities, persistence and scaling -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Arxiv.2607.27197.maxwell_conjecture.variants.polynomial_bound.R3.H1.lean (via LTS Wiki)
-- The following field, persistence, and scaling lemmas are excerpts from R3.H1.
-- The field and Hessian calculations there adapt the project's Morse counterexample proof (PR #1756).
-- Two auxiliary lemmas have been made public for use in the converse compactness argument.
namespace OMA.MaxwellTransfer

open Arxiv.«2607.27197» Filter InnerProductSpace MeasureTheory
open scoped Topology Gradient RealInnerProductSpace

abbrev E := EuclideanSpace ℝ (Fin 3)

abbrev Dual := E →L[ℝ] ℝ

lemma grad_zero {V : E → ℝ} {x} :
    ∇ V x = 0 ↔ fderiv ℝ V x = 0 := by
  rw [← toDual_gradient]
  exact (toDual ℝ _).map_eq_zero_iff.symm

lemma hessian_iff (V : E → ℝ) (x : E) :
    HasNondegenerateHessianAt V x ↔ (fderiv ℝ (fderiv ℝ V) x).IsInvertible := by
  let L := fderiv ℝ (fderiv ℝ V) x
  change (∀ v : E, v ≠ 0 → ∃ w, iteratedFDeriv ℝ 2 V x ![v,w] ≠ 0) ↔ L.IsInvertible
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  change (∀ v : E, v ≠ 0 → ∃ w, L v w ≠ 0) ↔ L.IsInvertible
  constructor
  · intro h
    have hk : L.ker = ⊥ := by
      apply LinearMap.ker_eq_bot'.mpr
      intro v hv
      by_contra hn
      obtain ⟨w, hw⟩ := h v hn
      change L v = 0 at hv
      exact hw (by rw [hv]; rfl)
    have hdim : Module.finrank ℝ E = Module.finrank ℝ Dual :=
      (toDual ℝ E).toLinearEquiv.finrank_eq
    have hr : L.range = ⊤ := LinearMap.range_eq_top.mpr
      ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp (LinearMap.ker_eq_bot.mp hk))
    exact ⟨ContinuousLinearEquiv.ofBijective L hk hr, rfl⟩
  · rintro ⟨A,hA⟩ v hv
    by_contra! h
    apply hv
    apply A.injective
    rw [map_zero]
    change (A : E →L[ℝ] Dual) v = 0
    rw [hA]
    ext w
    exact h w
lemma dist_derivative (a x : E) (h : x ≠ a) :
    HasFDerivAt (fun y => dist y a) ((dist x a)⁻¹ • innerSL ℝ (x-a)) x := by
  have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  have hs : HasFDerivAt (fun y : E => ‖y-a‖^2) (2 • innerSL ℝ (x-a)) x := by
    simpa using ((hasFDerivAt_id x).sub_const a).norm_sq
  convert! hs.sqrt (pow_ne_zero 2 hn) using 1
  · funext y
    simp [dist_eq_norm, Real.sqrt_sq (norm_nonneg _)]
  · simp only [dist_eq_norm, Real.sqrt_sq (norm_nonneg _), ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1
    field_simp
    norm_num

noncomputable def dCharge (q : ℝ) (a x : E) : E →L[ℝ] ℝ :=
  (-q / dist x a ^ 3) • innerSL ℝ (x-a)

lemma charge_derivative (q : ℝ) (a x : E) (h : x ≠ a) :
    HasFDerivAt (fun y => q / dist y a) (dCharge q a x) x := by
  have hn : dist x a ≠ 0 := dist_ne_zero.mpr h
  have hd := dist_derivative a x h
  convert! ((hasDerivAt_inv hn).comp_hasFDerivAt x hd).const_mul q using 1
  dsimp [dCharge]
  rw [smul_smul, smul_smul]
  congr 1
  field_simp
lemma potential_derivative {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (x : E)
    (hx : ∀ j, x ≠ a j) :
    fderiv ℝ (potential q a) x = ∑ j, dCharge (q j) (a j) x := by
  exact (HasFDerivAt.fun_sum (u := Finset.univ)
    (fun j _ => charge_derivative (q j) (a j) x (hx j))).fderiv

noncomputable def coulomb (v : E) : E := (‖v‖ ^ 3)⁻¹ • v
lemma coulomb_smooth {v : E} (h : v ≠ 0) : ContDiffAt ℝ 1 coulomb v := by
  have hn : ContDiffAt ℝ 1 (fun z : E => ‖z‖) v := contDiffAt_id.norm ℝ h
  exact ((hn.pow 3).inv (pow_ne_zero 3 (norm_ne_zero_iff.mpr h))).smul contDiffAt_id

noncomputable def force {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (x : E) :=
  ∑ j, q j • coulomb (x - a j)

lemma force_smooth {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) {x : E}
    (hx : ∀ j, x ≠ a j) : ContDiffAt ℝ 1 (force q a) x := by
  unfold force
  apply ContDiffAt.sum
  intro j _
  have hs : ContDiffAt ℝ 1 (fun y : E => y - a j) x := contDiffAt_id.sub contDiffAt_const
  have hk := (coulomb_smooth (sub_ne_zero.mpr (hx j))).comp x hs
  exact (contDiffAt_const (c := q j)).smul hk

lemma deriv_force {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) {x : E}
    (hx : ∀ j, x ≠ a j) :
    fderiv ℝ (potential q a) x = (innerSL ℝ) (-force q a x) := by
  rw [potential_derivative _ _ _ hx, force, map_neg, map_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp [dCharge, coulomb, map_smul, smul_smul, dist_eq_norm, div_eq_mul_inv]

lemma mem_eq {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (x : E) :
    x ∈ equilibria q a ↔ (∀ j, x ≠ a j) ∧ force q a x = 0 := by
  change (x ∉ Set.range a ∧ _) ↔ _
  have haway : x ∉ Set.range a ↔ ∀ j, x ≠ a j := by simp [eq_comm]
  rw [haway]
  apply and_congr_right
  intro hx
  rw [grad_zero, deriv_force q a hx]
  change (toDual ℝ E) (-force q a x) = 0 ↔ _
  simp

lemma hessian_iff_inj {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) {x : E}
    (hx : ∀ j, x ≠ a j) :
    HasNondegenerateHessianAt (potential q a) x ↔ Function.Injective (fderiv ℝ (force q a) x) := by
  have hh : fderiv ℝ (potential q a) =ᶠ[𝓝 x] fun y => innerSL ℝ (-force q a y) := by
    filter_upwards [eventually_all.mpr (fun j => isOpen_compl_singleton.mem_nhds (hx j))] with y hy
    exact deriv_force q a hy
  have hd := (innerSL ℝ (E := E)).hasFDerivAt.comp x
    ((force_smooth q a hx).differentiableAt one_ne_zero).hasFDerivAt.neg
  rw [hessian_iff, hh.fderiv_eq]
  change (fderiv ℝ (innerSL ℝ (E := E) ∘ (-force q a)) x).IsInvertible ↔ _
  rw [hd.fderiv]
  let L := fderiv ℝ (force q a) x
  constructor
  · rintro ⟨A, hA⟩ v w h
    apply A.injective
    change (A : E →L[ℝ] (E →L[ℝ] ℝ)) v = (A : E →L[ℝ] (E →L[ℝ] ℝ)) w
    rw [hA]
    simp only [ContinuousLinearMap.comp_apply, neg_apply, h]
  · intro h
    have hsur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := L.toLinearMap) rfl).mp h
    let B := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr h)
      (LinearMap.range_eq_top.mpr hsur)
    refine ⟨(B.trans (ContinuousLinearEquiv.neg ℝ)).trans (toDual ℝ E).toContinuousLinearEquiv, ?_⟩
    rfl

end OMA.MaxwellTransfer

/- Persistence of a finite sample under joint perturbation of the inserted charge strength and position. -/

open Filter
open scoped Topology BigOperators

noncomputable section

namespace MaxwellMovingInsertion

open Arxiv.«2607.27197» OMA.MaxwellTransfer

abbrev E := EuclideanSpace ℝ (Fin 3)

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The derivative of a parametrized field in the spatial variable. -/
lemma spatialDeriv {F : P × E → E} {p : P × E} (h : DifferentiableAt ℝ F p) :
    fderiv ℝ (fun x => F (p.1, x)) p.2 = (fderiv ℝ F p).comp (.inr ℝ P E) := by
  rcases p with ⟨t, x⟩
  exact (h.hasFDerivAt.comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x)).fderiv

variable [CompleteSpace P]

/-- The implicit branch preserves both the field equation and spatial invertibility. -/
theorem fieldBranch {F : P × E → E} {p₀ : P} {x : E}
    (hs : ContDiffAt ℝ 1 F (p₀,x)) (hzero : F (p₀,x) = 0)
    (hinv : (fderiv ℝ (fun y => F (p₀,y)) x).IsInvertible) :
    ∃ g : P → E, Tendsto g (𝓝 p₀) (𝓝 x) ∧
      ∀ᶠ t in 𝓝 p₀, F (t, g t) = 0 ∧ (fderiv ℝ (fun y => F (t,y)) (g t)).IsInvertible := by
  let p : P × E := (p₀,x)
  change (fderiv ℝ (fun y => F (p.1, y)) p.2).IsInvertible at hinv
  rw [spatialDeriv (hs.differentiableAt one_ne_zero)] at hinv
  let g := hs.implicitFunction one_ne_zero hinv
  have hg : Tendsto g (𝓝 p₀) (𝓝 x) :=
    (hs.hasStrictFDerivAt one_ne_zero).tendsto_implicitFunctionOfProdDomain hinv
  refine ⟨g, hg, ?_⟩
  have hc : ContinuousAt (fun q : P × E =>
      (fderiv ℝ F q).comp (.inr ℝ P E)) p := by
    have hf := (hs.fderiv_right (m := 0) (by simp)).continuousAt
    exact hf.clm_comp continuousAt_const
  have hopen : IsOpen {L : E →L[ℝ] E | L.IsInvertible} := ContinuousLinearEquiv.isOpen
  have hinv' := hc.tendsto (hopen.mem_nhds hinv)
  have hd : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ F q :=
    (hs.eventually (by norm_num)).mono fun q hq => hq.differentiableAt one_ne_zero
  have hp : Tendsto (fun t => (t,g t)) (𝓝 p₀) (𝓝 p) := tendsto_id.prodMk_nhds hg
  filter_upwards [hs.eventually_apply_implicitFunction one_ne_zero hinv, hp hinv', hp hd]
    with t he hi hed
  exact ⟨he.trans hzero, spatialDeriv hed ▸ hi⟩

end MaxwellMovingInsertion

/- A finite sample of Morse equilibria persists when strengths and sites vary together. -/

open Filter
open scoped Topology BigOperators

noncomputable section

namespace MaxwellRationalPersistence

open Arxiv.«2607.27197» OMA.MaxwellTransfer

abbrev Params (n : ℕ) := (Fin n → ℝ) × (Fin n → E)

theorem force_smooth_joint {n : ℕ} (p : Params n) {x : E}
    (ha : ∀ i, x ≠ p.2 i) :
    ContDiffAt ℝ 1 (fun z : Params n × E => force z.1.1 z.1.2 z.2) (p,x) := by
  apply ContDiffAt.sum
  intro j _
  have hq : ContDiffAt ℝ 1 (fun z : Params n × E => z.1.1 j) (p,x) :=
    (contDiffAt_apply ℝ ℝ j p.1).comp (p,x)
      (contDiffAt_fst.comp (p,x) contDiffAt_fst)
  have hs : ContDiffAt ℝ 1 (fun z : Params n × E => z.1.2 j) (p,x) :=
    (contDiffAt_apply ℝ E j p.2).comp (p,x)
      (contDiffAt_snd.comp (p,x) contDiffAt_fst)
  have hc : ContDiffAt ℝ 1 (fun z : Params n × E => coulomb (z.2 - z.1.2 j)) (p,x) :=
    (coulomb_smooth (sub_ne_zero.mpr (ha j))).comp (g := coulomb)
      (f := fun z : Params n × E => z.2 - z.1.2 j) (p,x) (contDiffAt_snd.sub hs)
  exact hq.smul hc

private theorem pointBranch {n : ℕ} (p : Params n) {x : E}
    (hx : x ∈ nondegenerateEquilibria p.1 p.2) :
    ∃ g : Params n → E, Tendsto g (𝓝 p) (𝓝 x) ∧
      ∀ᶠ z in 𝓝 p, g z ∈ nondegenerateEquilibria z.1 z.2 := by
  obtain ⟨ha, hz⟩ := (mem_eq p.1 p.2 x).mp hx.1
  let F : Params n × E → E := fun z => force z.1.1 z.1.2 z.2
  let L := fderiv ℝ (force p.1 p.2) x
  have hi := (hessian_iff_inj p.1 p.2 ha).mp hx.2
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := L.toLinearMap) rfl).mp hi
  have hinv : (fderiv ℝ (fun y => F (p,y)) x).IsInvertible :=
    ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hi)
      (LinearMap.range_eq_top.mpr hs), rfl⟩
  obtain ⟨g, hg, he⟩ := MaxwellMovingInsertion.fieldBranch (force_smooth_joint p ha) hz hinv
  refine ⟨g, hg, ?_⟩
  have haway : ∀ᶠ z in 𝓝 p, ∀ j, g z ≠ z.2 j := by
    apply eventually_all.mpr
    intro j
    have hv : Continuous (fun z : Params n => z.2 j) :=
      (continuous_apply j).comp continuous_snd
    have ht : Tendsto (fun z => (g z, z.2 j)) (𝓝 p) (𝓝 (x,p.2 j)) :=
      hg.prodMk_nhds hv.continuousAt
    exact ht (isClosed_diagonal.isOpen_compl.mem_nhds (ha j))
  filter_upwards [he, haway] with z hz hza
  have heq := (mem_eq z.1 z.2 (g z)).mpr ⟨hza, hz.1⟩
  refine ⟨heq, (hessian_iff_inj z.1 z.2 hza).mpr ?_⟩
  obtain ⟨D, hD⟩ := hz.2
  change (D : E →L[ℝ] E) = fderiv ℝ (force z.1 z.2) (g z) at hD
  rw [← hD]
  exact D.injective

theorem sampleEventually {n : ℕ} (p : Params n) (S : Set E) (hS : S.Finite)
    (hs : S ⊆ nondegenerateEquilibria p.1 p.2) :
    ∀ᶠ z in 𝓝 p, Nonempty (S ↪ nondegenerateEquilibria z.1 z.2) := by
  classical
  let := hS.fintype
  choose g hg hm using fun i : S => pointBranch p (hs i.2)
  have hinj : ∀ᶠ z in 𝓝 p, Function.Injective (fun i : S => g i z) := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ _ => hij
    · have hn : (i.val,j.val) ∈ (Set.diagonal E)ᶜ := fun he => hij (Subtype.ext he)
      filter_upwards [(hg i).prodMk_nhds (hg j) (isClosed_diagonal.isOpen_compl.mem_nhds hn)]
        with z hz
      exact fun he => (hz he).elim
  filter_upwards [hinj, eventually_all.mpr hm] with z hinj hmem
  exact ⟨⟨fun i => ⟨g i z, hmem i⟩, fun _ _ h => hinj (congrArg Subtype.val h)⟩⟩

theorem sampleOpenNeighborhood {n : ℕ} (p : Params n) (S : Set E) (hS : S.Finite)
    (hs : S ⊆ nondegenerateEquilibria p.1 p.2) :
    ∃ U : Set (Params n), IsOpen U ∧ p ∈ U ∧ U ∈ 𝓝 p ∧
      ∀ z ∈ U, S.encard ≤ (nondegenerateEquilibria z.1 z.2).encard := by
  have h : ∀ᶠ z in 𝓝 p, S.encard ≤ (nondegenerateEquilibria z.1 z.2).encard :=
    (sampleEventually p S hS hs).mono fun _ ⟨e⟩ => e.encard_le
  obtain ⟨U, hU, hUopen, hpU⟩ := mem_nhds_iff.mp h
  exact ⟨U, hUopen, hpU, hUopen.mem_nhds hpU, fun _ hz => hU hz⟩

end MaxwellRationalPersistence

namespace OMA.MaxwellRational

open Filter
open scoped Topology

abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev P (n : ℕ) := (Fin n → ℝ) × (Fin n → E)
end OMA.MaxwellRational

/- Scaling all charge strengths preserves nondegenerate equilibria. -/

namespace OMA.MaxwellTransfer

open Arxiv.«2607.27197»

lemma force_scale {n : ℕ} (r : ℝ) (q : Fin n → ℝ) (a : Fin n → E) (x : E) :
    force (fun j => r * q j) a x = r • force q a x := by
  simp only [force, Finset.smul_sum, mul_smul]

lemma equilibria_scale {n : ℕ} (r : ℝ) (hr : r ≠ 0) (q : Fin n → ℝ) (a : Fin n → E) :
    equilibria (fun j => r * q j) a = equilibria q a := by
  ext x
  rw [mem_eq, mem_eq, force_scale]
  simp [hr]

lemma hessian_scale_iff {n : ℕ} (r : ℝ) (hr : r ≠ 0) (q : Fin n → ℝ)
    (a : Fin n → E) {x : E} (hx : ∀ j, x ≠ a j) :
    HasNondegenerateHessianAt (potential (fun j => r * q j) a) x ↔
      HasNondegenerateHessianAt (potential q a) x := by
  rw [hessian_iff_inj _ _ hx, hessian_iff_inj _ _ hx]
  have hfun : force (fun j => r * q j) a = r • force q a :=
    funext (force_scale r q a)
  rw [hfun, (((force_smooth q a hx).differentiableAt one_ne_zero).hasFDerivAt.const_smul r).fderiv]
  constructor
  · intro h y z he
    apply h
    change r • (fderiv ℝ (force q a) x) y = r • (fderiv ℝ (force q a) x) z
    rw [he]
  · intro h y z he
    apply h
    change r • (fderiv ℝ (force q a) x) y = r • (fderiv ℝ (force q a) x) z at he
    exact (smul_right_injective E hr) he

lemma nondegenerateEquilibria_scale {n : ℕ} (r : ℝ) (hr : r ≠ 0)
    (q : Fin n → ℝ) (a : Fin n → E) :
    nondegenerateEquilibria (fun j => r * q j) a = nondegenerateEquilibria q a := by
  ext x
  change (_ ∧ _) ↔ (_ ∧ _)
  rw [equilibria_scale r hr]
  exact and_congr_right fun hx => hessian_scale_iff r hr q a ((mem_eq q a x).mp hx).1

end OMA.MaxwellTransfer

/- Scaling arguments for rational Maxwell configurations. -/
namespace OMA.MaxwellRational
open OMA.MaxwellTransfer Arxiv.«2607.27197»
open scoped BigOperators RealInnerProductSpace

lemma coulomb_positive_smul (r : ℝ) (hr : 0 < r) (x : E) :
    coulomb (r • x) = (r ^ 2)⁻¹ • coulomb x := by
  simp only [coulomb, norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_pow, mul_inv_rev, smul_smul]
  congr 1
  field_simp

lemma force_dilate {n : ℕ} (r : ℝ) (hr : 0 < r) (q : Fin n → ℝ) (a : Fin n → E) (x : E) :
    force q (fun j => r • a j) (r • x) = (r ^ 2)⁻¹ • force q a x := by
  simp only [force, ← smul_sub, coulomb_positive_smul r hr, Finset.smul_sum, smul_smul]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  ring

lemma equilibrium_dilate {n : ℕ} (r : ℝ) (hr : 0 < r) (q : Fin n → ℝ) (a : Fin n → E) (x : E) :
    r • x ∈ equilibria q (fun j => r • a j) ↔ x ∈ equilibria q a := by
  rw [mem_eq, mem_eq, force_dilate r hr]
  have hs : Function.Injective (fun y : E => r • y) := smul_right_injective E (ne_of_gt hr)
  simp [hs.eq_iff, pow_ne_zero 2 (ne_of_gt hr)]

lemma hessian_dilate_iff {n : ℕ} (r : ℝ) (hr : 0 < r) (q : Fin n → ℝ)
    (a : Fin n → E) (x : E) (hx : ∀ j, x ≠ a j) :
    HasNondegenerateHessianAt (potential q (fun j => r • a j)) (r • x) ↔
    HasNondegenerateHessianAt (potential q a) x := by
  have hr0 : r ≠ 0 := ne_of_gt hr
  have hr2 : (r ^ 2)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero 2 hr0)
  have hs : Function.Injective (fun y : E => r • y) := smul_right_injective E hr0
  have hx' : ∀ j, r • x ≠ r • a j := fun j h => hx j (hs h)
  have hd1 := (((force_smooth q (fun j => r • a j) hx').differentiableAt one_ne_zero).hasFDerivAt).comp x ((hasFDerivAt_id x).const_smul r)
  have hd2 := (((force_smooth q a hx).differentiableAt one_ne_zero).hasFDerivAt).const_smul ((r ^ 2)⁻¹)
  have hfun : (fun y : E => force q (fun j => r • a j) (r • y)) = fun y => (r ^ 2)⁻¹ • force q a y := funext (force_dilate r hr q a)
  change HasFDerivAt (fun y : E => force q (fun j => r • a j) (r • y)) _ x at hd1
  rw [hfun] at hd1
  have he := hd1.unique hd2
  have hder (v : E) : fderiv ℝ (force q (fun j => r • a j)) (r • x) (r • v) =
      (r ^ 2)⁻¹ • fderiv ℝ (force q a) x v := by
    have hv := congrArg (fun L : E →L[ℝ] E => L v) he
    simpa using hv
  rw [hessian_iff_inj q (fun j => r • a j) hx', hessian_iff_inj q a hx]
  constructor
  · intro h v w hvw
    apply hs
    apply h
    rw [hder v, hder w, hvw]
  · intro h v w hvw
    have hv : r • (r⁻¹ • v) = v := by simp [smul_smul, hr0]
    have hw : r • (r⁻¹ • w) = w := by simp [smul_smul, hr0]
    have h' : fderiv ℝ (force q a) x (r⁻¹ • v) = fderiv ℝ (force q a) x (r⁻¹ • w) := by
      apply (smul_right_injective E hr2)
      change (r ^ 2)⁻¹ • fderiv ℝ (force q a) x (r⁻¹ • v) = (r ^ 2)⁻¹ • fderiv ℝ (force q a) x (r⁻¹ • w)
      rw [← hder, ← hder, hv, hw, hvw]
    have heq := h h'
    have := congrArg (fun y : E => r • y) heq
    simpa [hv, hw] using this

/-- Positive spatial and charge scaling injects the old nondegenerate equilibria into the new ones. -/
lemma nondegenerate_count_scaled {n : ℕ} (r c : ℝ) (hr : 0 < r) (hc : c ≠ 0)
    (q : Fin n → ℝ) (a : Fin n → E) :
    (nondegenerateEquilibria q a).encard ≤
      (nondegenerateEquilibria (fun j => c * q j) (fun j => r • a j)).encard := by
  have hs : Function.Injective (fun x : E => r • x) := smul_right_injective E (ne_of_gt hr)
  refine Set.encard_le_encard_of_injOn ?_ hs.injOn
  intro x hx
  rw [OMA.MaxwellTransfer.nondegenerateEquilibria_scale c hc]
  change (r • x ∈ equilibria q (fun j => r • a j)) ∧ _
  have heq := hx.1
  refine ⟨(equilibrium_dilate r hr q a x).mpr heq, ?_⟩
  exact (hessian_dilate_iff r hr q a x ((mem_eq q a x).mp heq).1).mpr hx.2

end OMA.MaxwellRational
end
end

/- ## The open set of configurations with at least k nondegenerate equilibria -/

noncomputable section
namespace MaxwellHeight
open Finset Filter
open scoped Topology BigOperators

open OMA.MaxwellTransfer Arxiv.«2607.27197» MaxwellRationalPersistence

abbrev Slot (n : ℕ) := Fin n ⊕ (Fin n × Fin 3)
abbrev DataPt (n : ℕ) := Slot n → ℝ

lemma slot_count (n : ℕ) : Fintype.card (Slot n) = 4*n := by
  simp only [Slot, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

variable {n k : ℕ}

def chg (p : DataPt n) (j : Fin n) := p (.inl j)
def site (p : DataPt n) (j : Fin n) : E := WithLp.toLp 2 fun i => p (.inr (j,i))
def unpack (p : DataPt n) : Params n := (chg p, site p)
def pack (q : Fin n → ℝ) (a : Fin n → E) : DataPt n :=
  Sum.elim q (fun p => a p.1 p.2)

@[simp] lemma site_coord (p : DataPt n) (j : Fin n) (i : Fin 3) :
    site p j i = p (.inr (j,i)) := rfl

@[simp] lemma chg_pack (q : Fin n → ℝ) (a : Fin n → E) : chg (pack q a) = q := rfl

@[simp] lemma site_pack (q : Fin n → ℝ) (a : Fin n → E) :
    site (pack q a) = a := by ext; rfl

lemma unpack_cont (n : ℕ) : Continuous (unpack (n := n)) := by
  apply Continuous.prodMk
  · exact continuous_pi fun j => continuous_apply _
  · apply continuous_pi
    intro j
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => continuous_apply _)

def region (n k : ℕ) : Set (DataPt n) :=
  {p | (k : ℕ∞) ≤ (nondegenerateEquilibria (chg p) (site p)).encard}

lemma region_open (n k : ℕ) : IsOpen (region n k) := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  obtain ⟨S, hS, hSk⟩ := Set.exists_subset_encard_eq hp
  have hs : S.Finite := Set.encard_ne_top_iff.mp (by rw [hSk]; simp)
  obtain ⟨U, _, _, hU, hu⟩ := sampleOpenNeighborhood (unpack p) S hs hS
  filter_upwards [(unpack_cont n).continuousAt (x := p) hU] with z hz
  exact hSk.ge.trans (hu (unpack z) hz)

lemma region_nonempty (q : Fin n → ℝ) (a : Fin n → E)
    (hk : (k : ℕ∞) ≤ (nondegenerateEquilibria q a).encard) :
    (region n k ∩ unitBox (Slot n)).Nonempty := by
  let p := pack q a
  have hc : Continuous (fun r : ℝ => r • p) := continuous_id.smul continuous_const
  have h0 : (0:ℝ) • p ∈ unitBox (Slot n) := by intro i; simp
  have he : ∀ᶠ r : ℝ in 𝓝[>] 0, r • p ∈ unitBox (Slot n) :=
    (hc.continuousAt (x := 0)).continuousWithinAt ((unit_open _).mem_nhds h0)
  have he0 : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hr, hbox⟩ := (he0.and he).exists
  have hpos : 0 < r := hr
  refine ⟨r • p, ?_, hbox⟩
  have hq : chg (r • p) = fun j => r * q j := rfl
  have ha : site (r • p) = fun j => r • a j := by ext; rfl
  unfold region
  simp only [Set.mem_setOf_eq, hq, ha]
  exact hk.trans (OMA.MaxwellRational.nondegenerate_count_scaled r r hpos hpos.ne' q a)

/-- The local implicit function is single-valued jointly in the data and position.
In particular two distinct solutions cannot coalesce at a Morse equilibrium. -/
lemma local_unique (p : Params n) {x : E} (hx : x ∈ nondegenerateEquilibria p.1 p.2) :
    ∃ g : Params n → E, ∀ᶠ z : Params n × E in 𝓝 (p,x),
      z.2 ∈ equilibria z.1.1 z.1.2 → g z.1 = z.2 := by
  obtain ⟨ha, hz⟩ := (mem_eq p.1 p.2 x).mp hx.1
  let F : Params n × E → E := fun z => force z.1.1 z.1.2 z.2
  have hs : ContDiffAt ℝ 1 F (p,x) := force_smooth_joint p ha
  let L := fderiv ℝ (force p.1 p.2) x
  have hi := (hessian_iff_inj p.1 p.2 ha).mp hx.2
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := L.toLinearMap) rfl).mp hi
  have hinv : (fderiv ℝ (fun y => F (p,y)) x).IsInvertible :=
    ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hi)
      (LinearMap.range_eq_top.mpr hsurj), rfl⟩
  rw [MaxwellMovingInsertion.spatialDeriv (hs.differentiableAt one_ne_zero)] at hinv
  have hder := hs.hasStrictFDerivAt one_ne_zero
  refine ⟨hder.implicitFunctionOfProdDomain hinv, ?_⟩
  filter_upwards [hder.eventually_apply_eq_iff_implicitFunctionOfProdDomain hinv] with z he hz'
  exact he.mp (((mem_eq _ _ _).mp hz').2.trans hz.symm)

end MaxwellHeight
end

/- ## A square polynomial parametrization using individual forces -/

noncomputable section
namespace MaxwellHeight
open Finset Filter
open scoped Topology BigOperators

open MvPolynomial OMA.MaxwellTransfer Arxiv.«2607.27197» MaxwellRationalPersistence
variable {m n : ℕ}

/-- Coordinates are the equilibrium, one signed scalar for each charge,
and all force contributions except the first (determined by balance). -/
abbrev Aux (m : ℕ) := Fin 3 ⊕ (Fin (m+1) ⊕ (Fin m × Fin 3))

lemma aux_count (m : ℕ) : Fintype.card (Aux m) = 4 * (m+1) := by
  simp only [Aux, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

def tVar (i : Fin (m+1)) : Poly (Aux m) := X (.inr (.inl i))
def vVar (i : Fin (m+1)) (j : Fin 3) : Poly (Aux m) :=
  Fin.cases (motive := fun _ => Poly (Aux m))
    (-(∑ k : Fin m, X (.inr (.inr (k,j)))))
    (fun k => X (.inr (.inr (k,j)))) i

def vSq (i : Fin (m+1)) : Poly (Aux m) := ∑ j, vVar i j ^ 2

def out (m : ℕ) : Slot (m+1) → Poly (Aux m) :=
  Sum.elim (fun i => tVar i ^ 4 * vSq i ^ 3)
    (fun z => X (.inl z.2) - tVar z.1 * vVar z.1 z.2)

def twist (n : ℕ) : Slot n → Poly (Slot n) :=
  Sum.elim (fun i => X (.inl i) ^ 2) (fun z => X (.inr z))

def posOf (u : Aux m → ℝ) : E := WithLp.toLp 2 (fun j => u (.inl j))

lemma pos_cont (m : ℕ) : Continuous (posOf (m := m)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => continuous_apply _)

def contrib (p : DataPt n) (x : E) (i : Fin n) : E :=
  chg p i • coulomb (x - site p i)

def liftPt (p : DataPt (m+1)) (x : E) : Aux m → ℝ :=
  Sum.elim (fun j => x j) (Sum.elim (fun i => dist x (site p i) ^ 3 / chg p i)
    (fun z => contrib p x z.1.succ z.2))

@[simp] lemma pos_lift (p : DataPt (m+1)) (x : E) : posOf (liftPt p x) = x := by
  ext
  rfl

lemma sum_coord {I : Type} (s : Finset I) (v : I → E) (j : Fin 3) :
    (∑ i ∈ s, v i) j = ∑ i ∈ s, v i j :=
  map_sum (EuclideanSpace.proj j : E →L[ℝ] ℝ) v s

variable {p : DataPt (m+1)} {x : E}

lemma ev_t (p : DataPt (m+1)) (x : E) (i : Fin (m+1)) :
    ev (liftPt p x) (tVar i) = dist x (site p i) ^ 3 / chg p i := by
  rw [tVar, ev_X]
  rfl

lemma ev_v (hx : x ∈ equilibria (chg p) (site p)) (i : Fin (m+1)) (j : Fin 3) :
    ev (liftPt p x) (vVar i j) = contrib p x i j := by
  cases i using Fin.cases with
  | zero =>
    have hh : ∑ i, contrib p x i = 0 := ((mem_eq _ _ _).mp hx).2
    rw [Fin.sum_univ_succ, add_eq_zero_iff_eq_neg] at hh
    rw [vVar, Fin.cases_zero, map_neg, map_sum, hh, PiLp.neg_apply, sum_coord]
    simp only [ev_X]
    rfl
  | succ k =>
    rw [vVar, Fin.cases_succ, ev_X]
    rfl

lemma ev_vSq (hx : x ∈ equilibria (chg p) (site p)) (i : Fin (m+1)) :
    ev (liftPt p x) (vSq i) =
      (chg p i / dist x (site p i) ^ 3) ^ 2 * dist x (site p i) ^ 2 := by
  have hv : ev (liftPt p x) (vSq i) = ‖contrib p x i‖ ^ 2 := by
    simp only [vSq, map_sum, map_pow, ev_v hx, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs,
      sq_abs]
  rw [hv, contrib, coulomb, smul_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    div_eq_mul_inv, dist_eq_norm]

lemma lift_eq (hq : ∀ i, chg p i ≠ 0) (hx : x ∈ equilibria (chg p) (site p)) :
    vals (out m) (liftPt p x) = vals (twist (m+1)) p := by
  have ha := ((mem_eq _ _ _).mp hx).1
  funext z
  rcases z with i | ⟨i,j⟩
  · have hr := dist_ne_zero.mpr (ha i)
    have hc := hq i
    simp only [vals, out, twist, Sum.elim_inl]
    rw [map_mul, map_pow, map_pow, ev_t, ev_vSq hx, map_pow, ev_X]
    change _ = chg p i ^ 2
    field_simp
  · have hr := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (ha i))
    have hc := hq i
    simp only [vals, out, twist, Sum.elim_inr]
    rw [map_sub, map_mul, ev_t, ev_v hx, ev_X, ev_X]
    change x j - _ * contrib p x i j = site p i j
    simp only [contrib, coulomb, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply, dist_eq_norm]
    field_simp
    ring

lemma no_collision {u : Aux m → ℝ} (hq : ∀ i, chg p i ≠ 0)
    (hu : vals (out m) u = vals (twist (m+1)) p) :
    ∀ i, posOf u ≠ site p i := by
  intro i hi
  have he := congrFun hu (.inl i)
  simp only [vals, out, twist, Sum.elim_inl] at he
  rw [map_mul, map_pow, map_pow, map_pow, ev_X] at he
  have hn : ev u (tVar i) ^ 4 * ev u (vSq i) ^ 3 ≠ 0 := by
    rw [he]
    exact pow_ne_zero 2 (hq i)
  have ht : ev u (tVar i) ≠ 0 := by intro ht; simp [ht] at hn
  have hv : ∀ j, ev u (vVar i j) = 0 := by
    intro j
    have hf := congrFun hu (.inr (i,j))
    simp only [vals, out, twist, Sum.elim_inr] at hf
    rw [map_sub, map_mul, ev_X, ev_X] at hf
    change posOf u j - _ = site p i j at hf
    rw [hi, sub_eq_self] at hf
    exact (mul_eq_zero.mp hf).resolve_left ht
  apply hn
  simp only [vSq, map_sum, map_pow, hv, zero_pow (by decide : 2 ≠ 0), sum_const_zero,
    zero_pow (by decide : 3 ≠ 0), mul_zero]

end MaxwellHeight
end

/- ## A nonzero polynomial determinant -/

noncomputable section
namespace MaxwellHeight
open Finset Filter
open scoped Topology BigOperators

open MvPolynomial OMA.MaxwellTransfer Arxiv.«2607.27197» MaxwellRationalPersistence
variable {m n : ℕ}

def factor (i : Fin (m+1)) : Poly (Aux m) := tVar i * vSq i
def block (i : Fin (m+1)) (a b : Fin 3) : Poly (Aux m) :=
  (if a = b then vSq i else 0) - C 3 * vVar i a * vVar i b

def jacM (m : ℕ) : Matrix (Fin 3) (Fin 3) (Poly (Aux m)) :=
  Matrix.of fun a b => ∑ i : Fin (m+1), (∏ k ∈ univ.erase i, factor k) * block i a b

def jac (m : ℕ) : Poly (Aux m) := (jacM m).det

lemma ev_jacM (u : Aux m → ℝ) (a b : Fin 3) :
    (ev u).mapMatrix (jacM m) a b =
      ∑ i : Fin (m+1), (∏ k ∈ univ.erase i, ev u (factor k)) * ev u (block i a b) := by
  change ev u (∑ i : Fin (m+1), (∏ k ∈ univ.erase i, factor k) * block i a b) = _
  simp only [map_sum, map_prod, map_mul]

/-- A collinear test value, with all t = 1, gives an invertible diagonal matrix. -/
lemma jac_ne (hm : 0 < m) : jac m ≠ 0 := by
  let u : Aux m → ℝ := Sum.elim (fun _ => 0)
    (Sum.elim (fun _ => 1) (fun z => if z.2 = 0 then 1 else 0))
  let s : Fin (m+1) → ℝ := Fin.cases (-(m:ℝ)) fun _ => 1
  have hs : ∀ i, s i ≠ 0 := by
    intro i
    cases i using Fin.cases <;> simp [s, hm.ne']
  have hv (i : Fin (m+1)) (j : Fin 3) :
      ev u (vVar i j) = if j = 0 then s i else 0 := by
    cases i using Fin.cases <;>
      simp only [vVar, Fin.cases_zero, Fin.cases_succ, map_neg, map_sum, ev_X] <;>
      by_cases hj : j = 0 <;> simp [u, s, hj]
  have hw (i : Fin (m+1)) : ev u (vSq i) = s i ^ 2 := by
    simp only [vSq, map_sum, map_pow, hv]
    simp
  have hf (i : Fin (m+1)) : ev u (factor i) = s i ^ 2 := by
    rw [factor, map_mul, hw, tVar, ev_X]
    exact one_mul _
  let d (a b : Fin 3) : ℝ := if a = b then (if a = 0 then -2 else 1) else 0
  have hb (i : Fin (m+1)) (a b : Fin 3) : ev u (block i a b) = s i ^ 2 * d a b := by
    simp only [block, map_sub, apply_ite (ev u), map_zero, hw, map_mul, ev_C, hv, d]
    by_cases h : a = b
    · subst b
      by_cases ha : a = 0 <;> simp [ha] <;> ring
    · by_cases ha : a = 0
      · have hn : b ≠ 0 := by exact fun he => h (ha.trans he.symm)
        simp [h, hn]
      · simp [h, ha]
  let c : ℝ := (m+1 : ℕ) * (∏ i, s i ^ 2 : ℝ)
  have hc : c ≠ 0 := mul_ne_zero (by positivity)
    (prod_ne_zero_iff.mpr fun i _ => pow_ne_zero 2 (hs i))
  have he (a b : Fin 3) : (ev u).mapMatrix (jacM m) a b = c * d a b := by
    rw [ev_jacM]
    simp only [hf, hb, ← mul_assoc, prod_erase_mul _ _ (mem_univ _),
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, c]
  intro h
  have hz := congrArg (ev u) h
  rw [jac, RingHom.map_det, Matrix.det_fin_three, map_zero] at hz
  simp only [he, d] at hz
  have h20 : (2 : Fin 3) ≠ 0 := by intro h'; have e := congrArg Fin.val h'; norm_num at e
  have h21 : (2 : Fin 3) ≠ 1 := by intro h'; have e := congrArg Fin.val h'; norm_num at e
  simp [hc, h20, h20.symm, h21, h21.symm] at hz

end MaxwellHeight
end

/- ## Differentiating a Coulomb term -/

noncomputable section
namespace MaxwellHeight
open Finset Filter
open scoped Topology BigOperators

open MvPolynomial OMA.MaxwellTransfer Arxiv.«2607.27197» MaxwellRationalPersistence
variable {m n : ℕ}

open InnerProductSpace
open scoped RealInnerProductSpace

def dSingle (q : ℝ) (a x : E) : E →L[ℝ] E :=
  (q * (dist x a ^ 3)⁻¹) • ContinuousLinearMap.id ℝ E +
    ((-(3:ℝ) * q / dist x a ^ 5) • innerSL ℝ (x - a)).smulRight (x-a)

lemma single_deriv (q : ℝ) {a x : E} (hx : x ≠ a) :
    HasFDerivAt (fun y => q • coulomb (y-a)) (dSingle q a x) x := by
  have hr := dist_ne_zero.mpr hx
  have hd := (dist_derivative a x hx).pow 3
  have he := ((hasDerivAt_inv (pow_ne_zero 3 hr)).comp_hasFDerivAt x hd).const_mul q
  have hf : HasFDerivAt (fun y => q * (dist y a ^ 3)⁻¹)
      ((-(3:ℝ) * q / dist x a ^ 5) • innerSL ℝ (x - a)) x := by
    convert! he using 1
    simp only [smul_smul, nsmul_eq_mul, Nat.cast_ofNat]
    congr 1
    norm_num
    field_simp
    <;> ring
  convert! hf.smul ((hasFDerivAt_id x).sub_const a) using 1
  funext y
  simp [coulomb, smul_smul, dist_eq_norm]

lemma force_coord (p : DataPt n) {x : E} (hx : ∀ i, x ≠ site p i)
    (h : E) (a : Fin 3) :
    fderiv ℝ (force (chg p) (site p)) x h a =
      ∑ i, dSingle (chg p i) (site p i) x h a := by
  have he : fderiv ℝ (force (chg p) (site p)) x =
      ∑ i, dSingle (chg p i) (site p i) x :=
    (HasFDerivAt.fun_sum (u := univ) (fun i _ => single_deriv (chg p i) (hx i))).fderiv
  rw [he, ContinuousLinearMap.sum_apply, sum_coord]

lemma dSingle_coord (q : ℝ) (s x h : E) (a : Fin 3) :
    dSingle q s x h a = (q * (dist x s ^ 3)⁻¹) * h a +
      (-3 * q / dist x s ^ 5) * (∑ b, (x-s) b * h b) * (x-s) a := by
  have hm : ⟪x-s, h⟫ = ∑ b, (x-s) b * h b := by
    simp [PiLp.inner_apply, Real.inner_apply, mul_comm]
  simp only [dSingle, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hm]

end MaxwellHeight
end

/- ## From the determinant to a nondegenerate Hessian -/

noncomputable section
namespace MaxwellHeight
open Finset Filter
open scoped Topology BigOperators

open MvPolynomial OMA.MaxwellTransfer Arxiv.«2607.27197» MaxwellRationalPersistence
variable {m n : ℕ}

variable {p : DataPt (m+1)} {x : E}

lemma block_eval (u : Aux m → ℝ) (i : Fin (m+1)) (h : E) (a : Fin 3) :
    (∑ b, ev u (block i a b) * h b) =
      ev u (vSq i) * h a - 3 * ev u (vVar i a) * (∑ b, ev u (vVar i b) * h b) := by
  simp only [block, map_sub, apply_ite (ev u), map_zero, map_mul, ev_C, sub_mul,
    ite_mul, zero_mul, sum_sub_distrib, sum_ite_eq, mem_univ, if_true, mul_assoc,
    ← Finset.mul_sum]
  norm_num

lemma single_eval (hq : ∀ i, chg p i ≠ 0) (hx : x ∈ equilibria (chg p) (site p))
    (i : Fin (m+1)) (h : E) (a : Fin 3) :
    (∑ b, ev (liftPt p x) (block i a b) * h b) =
      ev (liftPt p x) (factor i) * dSingle (chg p i) (site p i) x h a := by
  have he (b : Fin 3) : ev (liftPt p x) (vVar i b) =
      (chg p i / dist x (site p i)^3) * (x - site p i) b := by
    rw [ev_v hx, contrib, coulomb, smul_smul, PiLp.smul_apply, smul_eq_mul,
      div_eq_mul_inv, dist_eq_norm]
  have hr := dist_ne_zero.mpr (((mem_eq _ _ _).mp hx).1 i)
  have hc := hq i
  rw [block_eval, factor, map_mul, ev_t, ev_vSq hx, dSingle_coord]
  simp only [he, mul_assoc, ← Finset.mul_sum]
  field_simp
  <;> ring

lemma matrix_eval (hq : ∀ i, chg p i ≠ 0) (hx : x ∈ equilibria (chg p) (site p))
    (h : E) (a : Fin 3) :
    ((ev (liftPt p x)).mapMatrix (jacM m)).mulVec h.ofLp a =
      (∏ i, ev (liftPt p x) (factor i)) * fderiv ℝ (force (chg p) (site p)) x h a := by
  rw [Matrix.mulVec, dotProduct, force_coord p (((mem_eq _ _ _).mp hx).1), Finset.mul_sum]
  simp only [ev_jacM, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mul_assoc, ← Finset.mul_sum, single_eval hq hx]
  rw [← mul_assoc, prod_erase_mul _ _ (mem_univ _)]

lemma jac_morse (hq : ∀ i, chg p i ≠ 0) (hx : x ∈ equilibria (chg p) (site p))
    (hj : ev (liftPt p x) (jac m) ≠ 0) :
    HasNondegenerateHessianAt (potential (chg p) (site p)) x := by
  rw [jac, RingHom.map_det] at hj
  have hi := Matrix.mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hj))
  apply (hessian_iff_inj _ _ ((mem_eq _ _ _).mp hx).1).mpr
  intro u v he
  have huv : u.ofLp = v.ofLp := by
    apply hi
    funext a
    rw [matrix_eval hq hx, matrix_eval hq hx, he]
  exact congrArg (WithLp.toLp 2) huv

end MaxwellHeight
end

/- ## Bookkeeping for polynomial size -/

noncomputable section
namespace MaxwellHeight
open Finset Filter
open scoped Topology BigOperators

open MvPolynomial OMA.MaxwellTransfer Arxiv.«2607.27197» MaxwellRationalPersistence
variable {m n : ℕ}

variable {I J : Type} {D H d h : ℕ} {P Q : Poly I}

def Size (P : Poly I) (D H : ℕ) : Prop := P.totalDegree ≤ D ∧ wt P ≤ H

lemma Size.mono (hp : Size P D H) (hd : D ≤ d) (hh : H ≤ h) : Size P d h :=
  ⟨hp.1.trans hd, hp.2.trans hh⟩

lemma sz_X (i : I) : Size (X i) 1 1 := by simp [Size]
lemma sz_C (c : ℤ) : Size (C c : Poly I) 0 c.natAbs :=
  ⟨(totalDegree_C _).le, (wt_C _).le⟩
lemma sz_zero : Size (0 : Poly I) D H := by simp [Size]
lemma Size.neg (hp : Size P D H) : Size (-P) D H := by simpa [Size] using hp

lemma Size.add (hp : Size P D H) (hq : Size Q D h) : Size (P + Q) D (H+h) :=
  ⟨(totalDegree_add _ _).trans (max_le hp.1 hq.1), (wt_add _ _).trans (Nat.add_le_add hp.2 hq.2)⟩

lemma Size.sub (hp : Size P D H) (hq : Size Q D h) : Size (P - Q) D (H+h) := by
  rw [sub_eq_add_neg]
  exact hp.add hq.neg

lemma Size.mul (hp : Size P D H) (hq : Size Q d h) : Size (P*Q) (D+d) (H*h) :=
  ⟨(totalDegree_mul _ _).trans (Nat.add_le_add hp.1 hq.1),
    (wt_mul _ _).trans (Nat.mul_le_mul hp.2 hq.2)⟩

lemma Size.pow (hp : Size P D H) (k : ℕ) : Size (P^k) (k*D) (H^k) := by
  induction k with
  | zero => simp [Size]
  | succ k ih =>
    rw [pow_succ, pow_succ, Nat.succ_mul]
    exact ih.mul hp

lemma sz_sum {s : Finset J} {p : J → Poly I} (hs : s.card = n)
    (hp : ∀ i ∈ s, Size (p i) D H) : Size (∑ i ∈ s, p i) D (n * H) := by
  refine ⟨td_sum fun i hi => (hp i hi).1, (wt_sum s p).trans ?_⟩
  simpa [hs] using Finset.sum_le_sum (s := s) fun i hi => (hp i hi).2

lemma sz_prod {s : Finset J} {p : J → Poly I} (hs : s.card = n)
    (hp : ∀ i ∈ s, Size (p i) D H) : Size (∏ i ∈ s, p i) (n * D) (H ^ n) := by
  refine ⟨(td_prod s p).trans ?_, (wt_prod s p).trans ?_⟩
  · simpa [hs] using Finset.sum_le_sum (s := s) fun i hi => (hp i hi).1
  · simpa [hs] using Finset.prod_le_prod' (s := s) fun i hi => (hp i hi).2

lemma sz_det (M : Matrix (Fin 3) (Fin 3) (Poly I)) (hb : ∀ a b, Size (M a b) D H) :
    Size M.det (3 * D) (6 * H^3) := by
  have ht (a b c : Fin 3) : Size (M 0 a * M 1 b * M 2 c) (3*D) (H^3) :=
    (((hb 0 a).mul (hb 1 b)).mul (hb 2 c)).mono (by omega) (by apply le_of_eq; ring)
  rw [Matrix.det_fin_three]
  exact ((((((ht 0 1 2).sub (ht 0 2 1)).sub (ht 1 0 2)).add
    (ht 1 2 0)).add (ht 2 0 1)).sub (ht 2 1 0)).mono le_rfl (by omega)

lemma sz_comp [Fintype I] (f : I → Poly J) (hf : ∀ i, Size (f i) 2 1)
    (hp : Size P D H) : Size (eval₂Hom C f P) (Fintype.card I * (D*2)) H := by
  classical
  have hm (w : I →₀ ℕ) (hw : w ∈ P.support) :
      Size (eval₂Hom C f (monomial w (coeff w P))) (Fintype.card I * (D*2))
        (coeff w P).natAbs := by
    rw [eval₂Hom_monomial, Finsupp.prod_fintype _ _ (by simp)]
    have hi (i : I) : Size (f i ^ w i) (D * 2) 1 :=
      ((hf i).pow _).mono (Nat.mul_le_mul_right 2 ((expt_le hw i).trans hp.1)) (by simp)
    have hpr : Size (∏ i, f i ^ w i) (Fintype.card I * (D * 2)) (1 ^ Fintype.card I) :=
      sz_prod card_univ fun i _ => hi i
    exact ((sz_C _).mul hpr).mono (by simp) (by simp)
  rw [show eval₂Hom C f P = ∑ w ∈ P.support, eval₂Hom C f (monomial w (coeff w P)) by
    conv_lhs => rw [P.as_sum, map_sum]]
  exact ⟨td_sum fun w hw => (hm w hw).1,
    (wt_sum _ _).trans ((sum_le_sum fun w hw => (hm w hw).2).trans hp.2)⟩

end MaxwellHeight
end

/- ## Degree and coefficient bounds for the parametrization -/

noncomputable section
namespace MaxwellHeight
open Finset Filter
open scoped Topology BigOperators

open MvPolynomial OMA.MaxwellTransfer Arxiv.«2607.27197» MaxwellRationalPersistence
variable {m n : ℕ}

def rad (m : ℕ) : Poly (Aux m) := ∑ i, X i ^ 2

def rawD (n : ℕ) : ℕ := 3 * (n * 3 + 2) + 10
def rawW (n : ℕ) : ℕ :=
  6 * (n * ((3*n^2)^n * (6*n^2))) ^ 3 + (3*n^2)^3 + (1+n) + 4*n

lemma sz_v (i : Fin (m+1)) (a : Fin 3) : Size (vVar i a) 1 (m+1) := by
  cases i using Fin.cases with
  | zero =>
    rw [vVar, Fin.cases_zero]
    apply Size.neg
    refine Size.mono (D := 1) (H := m*1) ?_ le_rfl (by omega)
    exact sz_sum (by simp) fun _ _ => sz_X _
  | succ i =>
    rw [vVar, Fin.cases_succ]
    exact (sz_X _).mono le_rfl (by omega)

lemma sz_t (i : Fin (m+1)) : Size (tVar i) 1 1 := sz_X _

lemma sz_r (i : Fin (m+1)) : Size (vSq i) 2 (3 * (m+1)^2) :=
  sz_sum (by simp) fun j _ => (sz_v i j).pow 2

lemma sz_fac (i : Fin (m+1)) : Size (factor i) 3 (3 * (m+1)^2) :=
  ((sz_t i).mul (sz_r i)).mono le_rfl (by simp)

lemma sz_blk (i : Fin (m+1)) (a b : Fin 3) : Size (block i a b) 2 (6 * (m+1)^2) := by
  have hh : Size (if a = b then vSq i else 0) 2 (3 * (m+1)^2) := by
    split
    · exact sz_r i
    · exact sz_zero
  have hc : Size (C 3 : Poly (Aux m)) 0 3 := sz_C _
  exact (hh.sub ((hc.mul (sz_v i a)).mul (sz_v i b))).mono le_rfl (by apply le_of_eq; ring)

lemma sz_shortProd {I : Type} {s : Finset (Fin n)} {p : Fin n → Poly I} {D H : ℕ}
    (hh : 0 < H) (hp : ∀ i, Size (p i) D H) : Size (∏ i ∈ s, p i) (n*D) (H^n) := by
  have hs : s.card ≤ n := by simpa using Finset.card_le_univ s
  exact (sz_prod (s := s) rfl fun i _ => hp i).mono (Nat.mul_le_mul_right _ hs)
    (Nat.pow_le_pow_right hh hs)

lemma sz_jac (m : ℕ) : Size (jac m) (rawD (m+1)) (rawW (m+1)) := by
  have he (a b : Fin 3) : Size (jacM m a b) ((m+1)*3+2)
      ((m+1) * ((3*(m+1)^2)^(m+1) * (6*(m+1)^2))) := by
    rw [jacM, Matrix.of_apply]
    refine sz_sum (by simp) fun i _ => Size.mul ?_ (sz_blk i a b)
    exact sz_shortProd (by positivity) sz_fac
  refine (sz_det _ he).mono (by unfold rawD; omega) ?_
  unfold rawW
  omega

lemma sz_out (j : Slot (m+1)) : Size (out m j) (rawD (m+1)) (rawW (m+1)) := by
  rcases j with i | ⟨i,a⟩
  · simp only [out, Sum.elim_inl]
    refine (((sz_t i).pow 4).mul ((sz_r i).pow 3)).mono (by unfold rawD; omega) ?_
    simp only [one_pow, one_mul, rawW]
    omega
  · simp only [out, Sum.elim_inr]
    have he : Size (X (.inl a) : Poly (Aux m)) 2 1 := (sz_X _).mono (by decide) le_rfl
    refine (he.sub ((sz_t i).mul (sz_v i a))).mono (by unfold rawD; omega) ?_
    simp only [one_mul, rawW]
    omega

lemma sz_rad (m : ℕ) : Size (rad m) (rawD (m+1)) (rawW (m+1)) := by
  have h : Size (rad m) 2 (4 * (m+1) * 1) := by
    exact sz_sum (card_univ.trans (aux_count _)) fun i _ => (sz_X i).pow 2
  exact h.mono (by unfold rawD; omega) (by unfold rawW; omega)

lemma sz_twist (i : Slot n) : Size (twist n i) 2 1 := by
  rcases i with i | i
  · simp only [twist, Sum.elim_inl]
    exact (sz_X _).pow 2
  · simp only [twist, Sum.elim_inr]
    exact (sz_X _).mono (by decide) le_rfl

end MaxwellHeight
end

/- ## Excluding coincident sites, zero charges and zero total charge -/

noncomputable section
namespace MaxwellHeight
open Finset Filter
open scoped Topology BigOperators

open MvPolynomial OMA.MaxwellTransfer Arxiv.«2607.27197» MaxwellRationalPersistence
variable {m n : ℕ}

def guardPoly (n : ℕ) : Poly (Slot n) :=
  ((∏ i : Fin n, X (.inl i)) * (∑ i : Fin n, X (.inl i))) *
    (∏ i : Fin n, ∏ j ∈ univ.erase i, (X (.inr (i,0)) - X (.inr (j,0))))

lemma sz_guard (n : ℕ) : Size (guardPoly n) (n + 1 + n*n) (n * (2^n)^n) := by
  have hp : Size (∏ i : Fin n, X (.inl i) : Poly (Slot n)) (n*1) (1^n) :=
    sz_prod (by simp) fun i _ => sz_X _
  have hs : Size (∑ i : Fin n, X (.inl i) : Poly (Slot n)) 1 (n*1) :=
    sz_sum (by simp) fun i _ => sz_X _
  have ht : Size (∏ i : Fin n, ∏ j ∈ univ.erase i,
      (X (.inr (i,0)) - X (.inr (j,0))) : Poly (Slot n)) (n*(n*1)) ((2^n)^n) := by
    refine sz_prod (by simp) fun i _ => sz_shortProd (by decide) fun j => ?_
    exact (sz_X _).sub (sz_X _)
  unfold guardPoly
  exact ((hp.mul hs).mul ht).mono (by simp) (by simp)

def Valid (p : DataPt n) : Prop :=
  (∀ i, chg p i ≠ 0) ∧ (∑ i, chg p i) ≠ 0 ∧ Function.Injective (fun i => site p i 0)

lemma guard_iff (p : DataPt n) : ev p (guardPoly n) ≠ 0 ↔ Valid p := by
  simp only [guardPoly, map_mul, map_prod, map_sum, map_sub, ev_X,
    mul_ne_zero_iff, prod_ne_zero_iff, mem_univ, forall_true_left, mem_erase,
    and_true, sub_ne_zero]
  change ((_ ∧ _) ∧ _) ↔ _
  constructor
  · rintro ⟨⟨hq, hs⟩, ha⟩
    exact ⟨hq, hs, fun i j hij => by
      by_contra h
      exact ha i j (Ne.symm h) hij⟩
  · rintro ⟨hq, hs, ha⟩
    exact ⟨⟨hq,hs⟩, fun i j h he => h (ha he).symm⟩

lemma guard_ne (hn : 0 < n) : guardPoly n ≠ 0 := by
  let p : DataPt n := Sum.elim (fun _ => 1) (fun z => (z.1.val:ℝ))
  have hp : Valid p := by
    refine ⟨fun i => one_ne_zero, ?_, ?_⟩
    · change (∑ _i : Fin n, (1:ℝ)) ≠ 0
      simp [hn.ne']
    · intro i j he
      change (i.val:ℝ) = j.val at he
      exact Fin.ext (Nat.cast_injective he)
  intro h
  exact (guard_iff p).mpr hp (by rw [h, map_zero])

lemma Valid.inj {p : DataPt n} (hp : Valid p) : Function.Injective (site p) :=
  fun _ _ he => hp.2.2 (congrArg (fun x : E => x 0) he)

lemma twist_ne {P : Poly (Slot n)} (hp : P ≠ 0) : eval₂Hom C (twist n) P ≠ 0 := by
  intro he
  refine hp (box_unique P (fun _ => Set.Ioi 0) (fun _ => Set.Ioi_infinite _) ?_)
  intro y hy
  let x : DataPt n := Sum.elim (fun i => Real.sqrt (y (.inl i))) (fun z => y (.inr z))
  have hxy : vals (twist n) x = y := by
    funext z
    rcases z with i | i
    · simp only [vals, twist, Sum.elim_inl, map_pow, ev_X, x]
      exact Real.sq_sqrt (le_of_lt (hy _ (Set.mem_univ _)))
    · simp only [vals, twist, Sum.elim_inr, ev_X, x]
  rw [← hxy, ← ev_comp, he, map_zero]

end MaxwellHeight
end

/- ## One exceptional hypersurface for all sample sizes -/

noncomputable section
namespace MaxwellHeight
open Finset Filter
open scoped Topology BigOperators

open MvPolynomial OMA.MaxwellTransfer Arxiv.«2607.27197» MaxwellRationalPersistence
variable {m n : ℕ}

def outD (n : ℕ) := degEl (4*n) (rawD n)
def outW (n : ℕ) := wtEl (4*n) (rawD n) (rawW n)
def wallD (n : ℕ) := n+1+n*n + 4*n * ((outD n + outD n)*2)
def wallW (n : ℕ) := n * (2^n)^n * (outW n * outW n)

def MorseData (p : DataPt n) : Prop :=
  ∀ x ∈ equilibria (chg p) (site p), HasNondegenerateHessianAt (potential (chg p) (site p)) x

def RegularData (p : DataPt (m+1)) : Prop :=
  Valid p ∧ MorseData p ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ z in 𝓝 p,
    (∀ i, chg z i ≠ 0) ∧ ∀ x ∈ equilibria (chg z) (site z), ‖liftPt z x‖ ≤ C

lemma rad_bound {u : Aux m → ℝ} {B : ℝ} (hb : |ev u (rad m)| ≤ B) :
    ‖u‖ ≤ Real.sqrt B := by
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
  intro i
  apply Real.le_sqrt_of_sq_le
  rw [Real.norm_eq_abs, sq_abs]
  refine le_trans ?_ ((le_abs_self _).trans hb)
  simp only [rad, map_sum, map_pow, ev_X]
  exact single_le_sum (f := fun j => u j ^ 2) (fun j _ => sq_nonneg _) (mem_univ i)

/-- One exceptional polynomial for every sample size k.
Its factors exclude invalid data, degenerate roots and escaping lifted roots. -/
theorem exceptional (hm : 0 < m) :
    ∃ P : Poly (Slot (m+1)), P ≠ 0 ∧ Size P (wallD (m+1)) (wallW (m+1)) ∧
      ∀ p, ev p P ≠ 0 → RegularData p := by
  obtain ⟨A, hA, dA, wA, h1⟩ :=
    avoid_zero (out m) (jac m) (jac_ne hm) (aux_count m) (slot_count _)
      (fun j => (sz_out j).1) (sz_jac m).1 (fun j => (sz_out j).2) (sz_jac m).2
  obtain ⟨B, hB, dB, wB, h2⟩ :=
    avoid_escape (out m) (rad m) (aux_count m) (slot_count _)
      (fun j => (sz_out j).1) (sz_rad m).1 (fun j => (sz_out j).2) (sz_rad m).2
  refine ⟨guardPoly _ * eval₂Hom C (twist _) (A*B),
    mul_ne_zero (guard_ne (Nat.succ_pos _)) (twist_ne (mul_ne_zero hA hB)), ?_, ?_⟩
  · have sA : Size A (outD (m+1)) (outW (m+1)) := ⟨dA,wA⟩
    have sB : Size B (outD (m+1)) (outW (m+1)) := ⟨dB,wB⟩
    have ht := sz_comp (twist _) sz_twist (sA.mul sB)
    rw [slot_count] at ht
    exact (sz_guard _).mul ht
  intro p hp
  rw [map_mul, mul_ne_zero_iff, ev_comp, map_mul, mul_ne_zero_iff] at hp
  have hv := (guard_iff p).mp hp.1
  refine ⟨hv, ?_, ?_⟩
  · intro x hx
    apply jac_morse hv.1 hx
    apply h1
    rw [lift_eq hv.1 hx]
    exact hp.2.1
  obtain ⟨b, _, hb⟩ := h2 _ hp.2.2
  refine ⟨Real.sqrt b, Real.sqrt_nonneg _, ?_⟩
  have ht := (vals_cont (twist (m+1))).continuousAt (x := p)
  have hg : ∀ᶠ z in 𝓝 p, ev z (guardPoly (m+1)) ≠ 0 :=
    (ev_cont _).continuousAt.eventually_ne hp.1
  filter_upwards [hg, ht.tendsto.eventually hb] with z hz hz'
  have hq := ((guard_iff z).mp hz).1
  exact ⟨hq, fun x hx => rad_bound (hz' _ (lift_eq hq hx))⟩

end MaxwellHeight
end

/- ## Compactness of lifted samples and distinctness of limits -/

noncomputable section
namespace MaxwellHeight
open Finset Filter
open scoped Topology BigOperators

open MvPolynomial OMA.MaxwellTransfer Arxiv.«2607.27197» MaxwellRationalPersistence
variable {m n : ℕ}

variable {k : ℕ}

lemma pick_sample {p : DataPt n} (hp : p ∈ region n k) :
    ∃ v : Fin k → E, Function.Injective v ∧
      ∀ i, v i ∈ equilibria (chg p) (site p) := by
  obtain ⟨S, hS, hSk⟩ := Set.exists_subset_encard_eq hp
  have hs : S.Finite := Set.encard_ne_top_iff.mp (by rw [hSk]; simp)
  let := hs.fintype
  have hk : Fintype.card S = k := by
    simpa [Set.ncard] using congrArg ENat.toNat hSk
  let e := (Fintype.equivFinOfCardEq hk).symm
  exact ⟨fun i => (e i).val, Subtype.val_injective.comp e.injective,
    fun i => (hS (e i).property).1⟩

lemma sample_gives_region {p : DataPt n} (v : Fin k → E) (hv : Function.Injective v)
    (he : ∀ i, v i ∈ nondegenerateEquilibria (chg p) (site p)) : p ∈ region n k := by
  have h : (Set.univ : Set (Fin k)).encard ≤
      (nondegenerateEquilibria (chg p) (site p)).encard :=
    Set.encard_le_encard_of_injOn (fun i _ => he i) hv.injOn
  change (k : ℕ∞) ≤ _
  simpa [Set.encard_univ] using h

lemma lift_limit {p : DataPt (m+1)} (hp : RegularData p)
    {u : ℕ → DataPt (m+1)} (hu : Tendsto u atTop (𝓝 p))
    (hq : ∀ᶠ j in atTop, ∀ i, chg (u j) i ≠ 0)
    {v : ℕ → E} (hv : ∀ j, v j ∈ equilibria (chg (u j)) (site (u j)))
    {w : Aux m → ℝ} (hw : Tendsto (fun j => liftPt (u j) (v j)) atTop (𝓝 w)) :
    Tendsto v atTop (𝓝 (posOf w)) ∧
      posOf w ∈ nondegenerateEquilibria (chg p) (site p) := by
  have hout : vals (out m) w = vals (twist (m+1)) p := by
    refine tendsto_nhds_unique_of_eventuallyEq (((vals_cont _).tendsto _).comp hw)
      (((vals_cont _).tendsto _).comp hu) ?_
    filter_upwards [hq] with j hj
    exact lift_eq hj (hv j)
  have ha := no_collision hp.1.1 hout
  have hx : Tendsto v atTop (𝓝 (posOf w)) := by
    simpa only [Function.comp_def, pos_lift] using ((pos_cont m).tendsto w).comp hw
  have hd := (((unpack_cont _).tendsto _).comp hu).prodMk_nhds hx
  have he : posOf w ∈ equilibria (chg p) (site p) := by
    refine (mem_eq _ _ _).mpr ⟨ha, ?_⟩
    have hc := (force_smooth_joint (unpack p) (x := posOf w) ha).continuousAt
    refine tendsto_nhds_unique_of_eventuallyEq (hc.tendsto.comp hd) tendsto_const_nhds ?_
    exact Eventually.of_forall fun j => ((mem_eq _ _ _).mp (hv j)).2
  exact ⟨hx, he, hp.2.1 _ he⟩

lemma limit_injective {p : DataPt n} {u : ℕ → DataPt n} (hu : Tendsto u atTop (𝓝 p))
    {v : ℕ → Fin k → E} (hi : ∀ j, Function.Injective (v j))
    (hv : ∀ j i, v j i ∈ equilibria (chg (u j)) (site (u j)))
    {w : Fin k → E} (hl : ∀ i, Tendsto (fun j => v j i) atTop (𝓝 (w i)) ∧
      w i ∈ nondegenerateEquilibria (chg p) (site p)) : Function.Injective w := by
  intro a b he
  obtain ⟨g, hg⟩ := local_unique (unpack p) (hl b).2
  have ha := (hl a).1
  rw [he] at ha
  have hd := ((unpack_cont _).tendsto _).comp hu
  obtain ⟨j, hja, hjb⟩ := (((hd.prodMk_nhds ha).eventually hg).and
    ((hd.prodMk_nhds (hl b).1).eventually hg)).exists
  exact hi j ((hja (hv j a)).symm.trans (hjb (hv j b)))

theorem regular_closed {p : DataPt (m+1)} (hp : RegularData p)
    (hc : p ∈ closure (region (m+1) k)) : p ∈ region (m+1) k := by
  obtain ⟨u, hu, hut⟩ := mem_closure_iff_seq_limit.mp hc
  choose v hi hv using fun j => pick_sample (hu j)
  obtain ⟨C, hC, hbound⟩ := hp.2.2
  let V (j : ℕ) (i : Fin k) := liftPt (u j) (v j i)
  have hB : ∀ᶠ j in atTop, V j ∈ Metric.closedBall 0 C := by
    filter_upwards [hut.eventually hbound] with j hj
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hC]
    exact fun i => hj.2 _ (hv j i)
  obtain ⟨w, _, φ, hφ, hw⟩ := (isCompact_closedBall _ _).tendsto_subseq' hB.frequently
  have hs := hut.comp hφ.tendsto_atTop
  have hq := (hs.eventually hbound).mono fun _ h => h.1
  let y : Fin k → E := fun i => posOf (w i)
  have hl (i) : Tendsto (fun j => v (φ j) i) atTop (𝓝 (y i)) ∧
      y i ∈ nondegenerateEquilibria (chg p) (site p) :=
    lift_limit hp hs hq (fun j => hv (φ j) i) (tendsto_pi_nhds.mp hw i)
  exact sample_gives_region y (limit_injective hs (fun j => hi (φ j))
    (fun j => hv (φ j)) hl) (fun i => (hl i).2)

end MaxwellHeight
end

/- ## A grid of doubly exponential denominator -/

noncomputable section
namespace MaxwellHeight
open Finset Filter
open scoped Topology BigOperators

open MvPolynomial OMA.MaxwellTransfer Arxiv.«2607.27197» MaxwellRationalPersistence
variable {m n : ℕ}

def boundN (n : ℕ) := denom (4*n) (wallD n) (wallW n)

lemma double_boundN : Double boundN := by
  have hn := promote modest_n
  have hd := (modest_c 4).mul modest_n
  have hD : Single rawD := promote
    (((modest_c 3).mul ((modest_n.mul (modest_c 3)).add (modest_c 2))).add (modest_c 10))
  have h2 := modestRules.pow hn (modest_c 2)
  have h3 := srules.mul (srules.const 3) h2
  have h6 := srules.mul (srules.const 6) h2
  have hW : Single rawW := srules.add (srules.add (srules.add
    (srules.mul (srules.const 6) (modestRules.pow (srules.mul hn (srules.mul
      (modestRules.pow h3 modest_n) h6)) (modest_c 3)))
    (modestRules.pow h3 (modest_c 3))) (srules.add (srules.const 1) hn)) (promote hd)
  have hO : Single outD := single_degEl hd hD
  have hU : Double outW := double_wtEl hd hD (promote hW)
  have hP : Single wallD := srules.add (promote
    ((modest_n.add (modest_c 1)).add (modest_n.mul modest_n))) (srules.mul
      (promote hd) (srules.mul (srules.add hO hO) (srules.const 2)))
  have hQ : Double wallW := drules.mul (promote (srules.mul hn
    (modestRules.pow (modestRules.pow (srules.const 2) modest_n) modest_n)))
    (drules.mul hU hU)
  exact double_denom hd hP hQ

variable {k : ℕ}

lemma pick_data (hm : 0 < m) (q : Fin (m+1) → ℝ) (a : Fin (m+1) → E)
    (hk : (k : ℕ∞) ≤ (nondegenerateEquilibria q a).encard) :
    ∃ z : Slot (m+1) → ℤ, (∀ i, (z i).natAbs ≤ boundN (m+1)) ∧
      (fun i => (z i : ℝ) / boundN (m+1)) ∈ region (m+1) k ∧
      RegularData (m := m) (fun i => (z i : ℝ) / boundN (m+1)) := by
  obtain ⟨P,hP,hS,hg⟩ := exceptional hm
  obtain ⟨z,hz,hv,he⟩ := select_grid (slot_count (m+1)) _ (region_open (m+1) k)
    (region_nonempty q a hk) P hP hS.1 hS.2
    (fun p hc hp => regular_closed (hg p hp) hc)
  exact ⟨z,hz,hv,hg _ he⟩

end MaxwellHeight
end

/- ## Clearing the denominator and treating the one-site case -/

noncomputable section
namespace MaxwellHeight
open Finset Filter
open scoped Topology BigOperators

open MvPolynomial OMA.MaxwellTransfer Arxiv.«2607.27197» MaxwellRationalPersistence
variable {m n : ℕ}

variable {k : ℕ}
open OMA.MaxwellRational (equilibrium_dilate hessian_dilate_iff nondegenerate_count_scaled)

lemma morse_scaled {p : DataPt n} (hp : MorseData p) {r : ℝ} (hr : 0 < r) :
    ∀ y ∈ equilibria (fun j => r * chg p j) (fun j => r • site p j),
      HasNondegenerateHessianAt
        (potential (fun j => r * chg p j) (fun j => r • site p j)) y := by
  intro y hy
  rw [equilibria_scale r hr.ne'] at hy
  apply (hessian_scale_iff r hr.ne' _ _ ((mem_eq _ _ _).mp hy).1).mpr
  let x := r⁻¹ • y
  have h : r • x = y := smul_inv_smul₀ hr.ne' _
  rw [← h] at hy ⊢
  have hx := (equilibrium_dilate r hr _ _ x).mp hy
  exact (hessian_dilate_iff r hr _ _ x ((mem_eq _ _ _).mp hx).1).mpr (hp _ hx)

def Witness (n k M : ℕ) : Prop :=
  ∃ (q : Fin n → ℤ) (a : Fin n → Fin 3 → ℤ),
    Function.Injective a ∧ (∀ j, q j ≠ 0) ∧ (∑ j, q j) ≠ 0 ∧
    (∀ x ∈ equilibria (fun j => (q j : ℝ))
      (fun j => WithLp.toLp 2 (fun i => (a j i : ℝ))),
      HasNondegenerateHessianAt (potential (fun j => (q j : ℝ))
        (fun j => WithLp.toLp 2 (fun i => (a j i : ℝ)))) x) ∧
    (∀ j, (q j).natAbs ≤ M) ∧ (∀ j i, (a j i).natAbs ≤ M) ∧
    (k : ℕ∞) ≤ (nondegenerateEquilibria (fun j => (q j : ℝ))
      (fun j => WithLp.toLp 2 (fun i => (a j i : ℝ)))).encard

lemma clear_grid {N M : ℕ} (hN : 0 < N) (hNM : N ≤ M)
    (z : Slot n → ℤ) (hz : ∀ i, (z i).natAbs ≤ N)
    (hk : (fun i => (z i : ℝ) / N) ∈ region n k)
    (hv : Valid (n := n) (fun i => (z i : ℝ) / N))
    (hm : MorseData (n := n) (fun i => (z i : ℝ) / N)) :
    Witness n k M := by
  let r := (N : ℝ)
  have hr : 0 < r := Nat.cast_pos.mpr hN
  let p : DataPt n := fun i => (z i : ℝ) / N
  let q (j : Fin n) := z (.inl j)
  let a (j : Fin n) (i : Fin 3) := z (.inr (j,i))
  have he (i) : (z i : ℝ) = r * p i := (mul_div_cancel₀ _ hr.ne').symm
  have hq : (fun j => (q j : ℝ)) = (fun j => r * chg p j) := funext fun j => he (.inl j)
  have ha : (fun j => WithLp.toLp 2 (fun i => (a j i : ℝ))) =
      (fun j => r • site p j) := by
    ext j i
    exact he (.inr (j,i))
  refine ⟨q,a,?_,?_,?_,?_,fun j => (hz _).trans hNM,
    fun j i => (hz _).trans hNM,?_⟩
  · intro i j hij
    apply hv.2.2
    change (a i 0 : ℝ) / N = (a j 0 : ℝ) / N
    rw [hij]
  · intro j
    have h : (q j : ℝ) ≠ 0 := (congrFun hq j).symm ▸ mul_ne_zero hr.ne' (hv.1 j)
    exact_mod_cast h
  · have h : (∑ j, (q j : ℝ)) ≠ 0 := by
      simp_rw [show ∀ j, (q j : ℝ) = r * chg p j from congrFun hq, ← Finset.mul_sum]
      exact mul_ne_zero hr.ne' hv.2.1
    exact_mod_cast h
  · rw [hq,ha]
    exact morse_scaled hm hr
  · rw [hq,ha]
    exact le_trans hk (nondegenerate_count_scaled r r hr hr.ne' (chg p) (site p))

lemma single_empty (q : Fin 1 → ℝ) (a : Fin 1 → E) (hq : q 0 ≠ 0) (x : E) :
    x ∉ equilibria q a := by
  intro h
  obtain ⟨ha,hf⟩ := (mem_eq _ _ _).mp h
  have hx := sub_ne_zero.mpr (ha 0)
  have ht : (‖x - a 0‖ ^ 3)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.mpr hx))
  simp only [force, Fin.sum_univ_one, coulomb] at hf
  exact smul_ne_zero hq (smul_ne_zero ht hx) hf

lemma single_witness {M : ℕ} (hM : 0 < M) (q : Fin 1 → ℝ) (a : Fin 1 → E)
    (hq : q 0 ≠ 0) (hk : (k : ℕ∞) ≤ (nondegenerateEquilibria q a).encard) :
    Witness 1 k M := by
  have h : nondegenerateEquilibria q a = ∅ :=
    Set.eq_empty_of_forall_notMem fun x hx => single_empty q a hq x hx.1
  rw [h, Set.encard_empty] at hk
  refine ⟨fun _ => 1, fun _ _ => 0, Function.injective_of_subsingleton _, by simp,
    by simp, ?_, by simpa using (show 1 ≤ M from hM), by simp, hk.trans bot_le⟩
  intro x hx
  exact (single_empty _ _ (by norm_num) x hx).elim

theorem effective_height : OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R3_H2_R2.H1 := by
  obtain ⟨B,e,hB⟩ := Double.bound double_boundN
  refine ⟨B,e,?_⟩
  intro n hn p b _ hb k hk
  change Witness n k (2 ^ (2 ^ (B * n ^ e)))
  match n with
  | 0 => omega
  | 1 => exact single_witness (by positivity) _ _ (by exact_mod_cast hb 0) hk
  | m+2 =>
    obtain ⟨z,hz,hk',hr⟩ := pick_data (m := m+1) (Nat.succ_pos m) _ _ hk
    exact clear_grid (denom_pos ..) (hB _ hn) z hz hk' hr.1 hr.2.1

end MaxwellHeight
end

theorem OMA.solution : OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R3_H2_R2.H1 := by
  exact MaxwellHeight.effective_height
