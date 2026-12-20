import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R4
import Mathlib

/-!
# Counting nondegenerate equilibria on a complete intersection

Write D = (deg P + 1)(deg Q + 1). We prove the bound 181872 n³ D².
There is no smoothness assumption on P = Q = 0. The proof works with
minimal primes and does not require P or Q to have nonvanishing gradient.

* Use the dimension of the filtered quotient by (P,Q) to bound the sum
  of the maximum sizes of polynomial sections of individual components.
* Construct a polynomial derivation tangent to each component. Away
  from an exceptional polynomial section, rescale this field to get
  bounded injective trajectories, with a polynomial section meeting each.
* Count zeros which have nonzeros arbitrarily close on the right. Cramer's
  rule and Rolle's theorem bound these using Wronskians of subfamilies.
  The zero-counting argument needs no analytic continuation.
* On the trajectories, the Wronskians of individual Coulomb terms admit
  polynomial numerators of degree at most 210 n² D. The derivative of the
  field detects each regular zero in at least one coordinate.

The force and Hessian identities in MaxwellProbability are extracted
from the credited R2.H2.R2.H2 proof. The curve argument is in MaxwellCurve.
-/

/- ## Filtered dimension bound -/

noncomputable section
namespace MaxwellCurve
open MvPolynomial Finset Module Set
open scoped BigOperators
abbrev Pt := Fin 3 → ℝ
abbrev Pol := MvPolynomial (Fin 3) ℝ
abbrev E := EuclideanSpace ℝ (Fin 3)

def FreeMod {α : Type} [Fintype α] (I : Ideal Pol) (f : α → Pol) : Prop :=
  ∀ c : α → ℝ, (∑ i, C (c i) * f i) ∈ I → ∀ i, c i = 0

theorem power_step {α : Type} [Fintype α] (I J : Ideal Pol) (P : Pol)
    (hi : I ≤ J) (hp : P ∈ J) (hc : ∀ f, P * f ∈ I → f ∈ I)
    {f : α → Pol} (hf : FreeMod J f) (m : ℕ) :
    FreeMod I (fun i : Fin m × α => P ^ i.1.val * f i.2) := by
  induction m with
  | zero =>
    intro c h i
    exact Fin.elim0 i.1
  | succ m ih =>
    intro c h
    rw [Fintype.sum_prod_type, Fin.sum_univ_succ] at h
    let b (i : Fin m × α) := c (i.1.succ, i.2)
    let S := ∑ i : Fin m × α, C (b i) * (P ^ i.1.val * f i.2)
    have h' : (∑ a, C (c (0, a)) * f a) + P * S ∈ I := by
      dsimp only [S, b]
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      simpa only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ',
        Finset.mul_sum, mul_assoc, mul_left_comm P] using h
    have ha := hf (fun a => c (0,a)) (J.add_mem_iff_left (J.mul_mem_right S hp) |>.mp (hi h'))
    have hS : S ∈ I := by
      apply hc
      simpa only [ha, map_zero, zero_mul, Finset.sum_const_zero, zero_add] using h'
    rintro ⟨i,a⟩
    cases i using Fin.cases with
    | zero => exact ha a
    | succ i => exact ih b hS (i,a)

theorem base_card {α : Type} [Fintype α] {f : α → Pol} (hf : FreeMod ⊥ f)
    (d : ℕ) (hd : ∀ i, (f i).totalDegree ≤ d) :
    Fintype.card α ≤ (d+1)^3 := by
  classical
  let β := Fin 3 → Fin (d+1)
  let e (i : β) : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun j => (i j).val)
  let A : (α → ℝ) →ₗ[ℝ] (β → ℝ) :=
    { toFun := fun c i => ∑ j, c j * coeff (e i) (f j)
      map_add' := by intros; ext; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by intros; ext; simp [mul_assoc, Finset.mul_sum] }
  have hi : Function.Injective A := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    apply _root_.funext
    apply hf c
    rw [Ideal.mem_bot]
    let F := ∑ j, C (c j) * f j
    have hd' : F.totalDegree ≤ d := by
      apply totalDegree_finsetSum_le
      intro i _
      exact (totalDegree_mul _ _).trans (by simpa using hd i)
    change F = 0
    apply MvPolynomial.ext
    intro m
    rw [coeff_zero]
    by_cases hm : m ∈ F.support
    · let i : β := fun j => ⟨m j, Nat.lt_succ_of_le
        ((le_degreeOf_of_mem_support j hm).trans ((degreeOf_le_totalDegree F j).trans hd'))⟩
      have he : e i = m := by ext j; rfl
      have hz : (∑ j, c j * coeff (e i) (f j)) = 0 := congrFun hc i
      rw [he] at hz
      simpa only [F, coeff_sum, coeff_C_mul] using hz
    · exact not_ne_iff.mp (mt mem_support_iff.mpr hm)
  simpa [β, Module.finrank_pi_fintype, Fintype.card_fun] using
    (LinearMap.finrank_le_finrank_of_injective hi)

def dimCost (P Q : Pol) : ℕ := (P.totalDegree+1)*(Q.totalDegree+1)

theorem dimCost_pos (P Q : Pol) : 0 < dimCost P Q := by
  unfold dimCost
  positivity

theorem free_card {P Q : Pol} (hp : P ≠ 0) (hc : IsRelPrime P Q)
    {α : Type} [Fintype α] {f : α → Pol} (hf : FreeMod (Ideal.span {P,Q}) f)
    (d : ℕ) (hd : ∀ i, (f i).totalDegree ≤ d) :
    Fintype.card α ≤ 27 * dimCost P Q * (d+1) := by
  classical
  let p := P.totalDegree + 1
  let q := Q.totalDegree + 1
  let r := d+1
  let b := r
  have hPQ : Ideal.span ({P} : Set Pol) ≤ Ideal.span {P,Q} :=
    Ideal.span_mono (by simp)
  have h1 := power_step (Ideal.span {P}) (Ideal.span {P,Q}) Q hPQ
    (Ideal.subset_span (by simp)) (fun _ h => Ideal.mem_span_singleton.mpr
      (hc.dvd_of_dvd_mul_left (Ideal.mem_span_singleton.mp h))) hf (r/q+1)
  have h2 := power_step ⊥ (Ideal.span {P}) P bot_le
    (Ideal.subset_span (by simp)) (fun a h => by simpa [hp] using h) h1 (r/p+1)
  have hp' : 0 < p := Nat.succ_pos _
  have hq' : 0 < q := Nat.succ_pos _
  have hr' : 0 < r := Nat.succ_pos _
  have h3 := base_card h2 (3*b-1) (by
    rintro ⟨i,j,k⟩
    refine (totalDegree_mul _ _).trans ((Nat.add_le_add (totalDegree_pow P _)
      ((totalDegree_mul _ _).trans (Nat.add_le_add (totalDegree_pow Q _) (hd k)))).trans ?_)
    have h4 : i.val * P.totalDegree ≤ b :=
      (Nat.mul_le_mul (Nat.le_of_lt_succ i.isLt) (show P.totalDegree ≤ p by omega)).trans
        (Nat.div_mul_le_self _ _)
    have h5 : j.val * Q.totalDegree ≤ b :=
      (Nat.mul_le_mul (Nat.le_of_lt_succ j.isLt) (show Q.totalDegree ≤ q by omega)).trans
        (Nat.div_mul_le_self _ _)
    have h6 : d < b := Nat.lt_succ_self d
    dsimp only
    omega)
  have hb : 0 < b := hr'
  rw [show 3*b-1+1=3*b by omega, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin] at h3
  have h4 : r ≤ (r/p+1)*p := by
    rw [Nat.succ_mul]
    have hm := Nat.mod_add_div r p
    rw [Nat.mul_comm p] at hm
    have := Nat.mod_lt r hp'
    omega
  have h5 : r ≤ (r/q+1)*q := by
    rw [Nat.succ_mul]
    have hm := Nat.mod_add_div r q
    rw [Nat.mul_comm q] at hm
    have := Nat.mod_lt r hq'
    omega
  apply Nat.le_of_mul_le_mul_left (c := r*r) _ (Nat.mul_pos hr' hr')
  calc
    _ ≤ ((r/p+1)*p)*((r/q+1)*q)*Fintype.card α :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul h4 h5)
    _ = (p*q)*((r/p+1)*((r/q+1)*Fintype.card α)) := by ring
    _ ≤ (p*q)*(3*r)^3 := Nat.mul_le_mul_left _ h3
    _ = r*r*(27*dimCost P Q*(d+1)) := by unfold dimCost p q r; ring

end MaxwellCurve
end

/- ## Polynomial sections on distinct minimal primes -/

noncomputable section
namespace MaxwellCurve
open MvPolynomial Finset Module Set
open scoped BigOperators

def OnCurve (I : Ideal Pol) (x : Pt) : Prop := ∀ f ∈ I, eval x f = 0

def SectionAt (I : Ideal Pol) (d : ℕ) (T : Finset Pt) : Prop :=
  ∃ A : Pol, A ∉ I ∧ A.totalDegree ≤ d ∧ ∀ x ∈ T, OnCurve I x ∧ eval x A = 0

theorem separate_point (T : Finset Pt) (x : T) :
    ∃ F : Pol, eval x.val F ≠ 0 ∧ ∀ y : T, y ≠ x → eval y.val F = 0 := by
  classical
  have h : ∀ y : T, ∃ j : Fin 3, y ≠ x → x.val j ≠ y.val j := by
    intro y
    by_cases he : y = x
    · exact ⟨0, fun h => (h he).elim⟩
    obtain ⟨j,hj⟩ := Function.ne_iff.mp (show x.val ≠ y.val from fun h => he (Subtype.ext h.symm))
    exact ⟨j,fun _ => hj⟩
  choose j hj using h
  let g (y : T) : Pol := X (j y) - C (y.val (j y))
  refine ⟨∏ y ∈ univ.erase x, g y, ?_, ?_⟩
  · rw [map_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro y hy
    simpa [g, sub_eq_zero] using hj y (Finset.mem_erase.mp hy).1
  · intro y hy
    rw [map_prod]
    apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hy,mem_univ _⟩)
    simp [g]

theorem separate_factor {J : Ideal Pol} {S : Finset (Ideal Pol)}
    (hs : ∀ I ∈ S, I ∈ J.minimalPrimes) (i : S) :
    ∃ G : Pol, G ∉ i.val ∧ ∀ j : S, j ≠ i → G ∈ j.val := by
  classical
  have h : ∀ j : S, ∃ f : Pol, j ≠ i → f ∈ j.val ∧ f ∉ i.val := by
    intro j
    by_cases he : j = i
    · exact ⟨0,fun h => (h he).elim⟩
    have hj : ¬ j.val ≤ i.val := by
      intro hji
      exact he (Subtype.ext (le_antisymm hji ((hs _ i.property).2 (hs _ j.property).1 hji)))
    obtain ⟨f,h1,h2⟩ := Set.not_subset.mp (show ¬ (j.val : Set Pol) ⊆ i.val from hj)
    exact ⟨f,fun _ => ⟨h1,h2⟩⟩
  choose f hf using h
  have : i.val.IsPrime := (hs _ i.property).1.1
  refine ⟨∏ j ∈ univ.erase i, f j, ?_, ?_⟩
  · rw [Ideal.IsPrime.prod_mem_iff]
    rintro ⟨j,hj,hf'⟩
    exact (hf j (Finset.mem_erase.mp hj).1).2 hf'
  · intro j hj
    exact j.val.prod_mem (Finset.mem_erase.mpr ⟨hj,mem_univ _⟩) (hf j hj).1

theorem many_free {J : Ideal Pol} {S : Finset (Ideal Pol)}
    (hs : ∀ I ∈ S, I ∈ J.minimalPrimes) {α : S → Type} [∀ i, Fintype (α i)]
    {G : S → Pol} (hG : ∀ i, G i ∉ i.val ∧ ∀ j : S, j ≠ i → G i ∈ j.val)
    {F : (i : S) → α i → Pol} (hF : ∀ i, FreeMod i.val (F i)) :
    FreeMod J (fun z : Sigma α => G z.1 * F z.1 z.2) := by
  classical
  intro c hc
  rintro ⟨i,x⟩
  let B (i : S) := ∑ a : α i, C (c ⟨i,a⟩) * F i a
  have h : (∑ j, G j * B j) ∈ i.val := by
    apply (hs _ i.property).1.2
    rw [Fintype.sum_sigma] at hc
    simpa only [B, Finset.mul_sum, mul_left_comm (G _)] using hc
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h
  have h' : G i * B i ∈ i.val := by
    apply (i.val.add_mem_iff_left _).mp h
    apply i.val.sum_mem
    intro j hj
    exact i.val.mul_mem_right _ ((hG j).2 i (Finset.mem_erase.mp hj).1.symm)
  exact hF i (fun a => c ⟨i,a⟩) (((hs _ i.property).1.1.mem_or_mem h').resolve_left (hG i).1) x

theorem point_free (T : Finset Pt) (I : Ideal Pol) (A : Pol)
    (h : ∀ x ∈ T, OnCurve I x ∧ eval x A = 0) {F : T → Pol}
    (hF : ∀ x, eval x.val (F x) ≠ 0 ∧ ∀ y : T, y ≠ x → eval y.val (F x) = 0) :
    FreeMod (I ⊔ Ideal.span {A}) F := by
  classical
  intro c hc i
  have hi : I ⊔ Ideal.span {A} ≤ RingHom.ker (eval i.val) := by
    refine sup_le ?_ (Ideal.span_le.mpr ?_)
    · exact fun _ hg => (h _ i.property).1 _ hg
    · exact Set.singleton_subset_iff.mpr (RingHom.mem_ker.mpr (h _ i.property).2)
  have H := RingHom.mem_ker.mp (hi hc)
  rw [map_sum, Finset.sum_eq_single i] at H
  · rw [map_mul,eval_C] at H
    exact (mul_eq_zero.mp H).resolve_right (hF i).1
  · intro j _ hji
    rw [map_mul, (hF j).2 i hji.symm, mul_zero]
  · simp

theorem section_sum {P Q : Pol} (hp : P ≠ 0) (hPQ : IsRelPrime P Q)
    (d : ℕ) {S : Finset (Ideal Pol)}
    (hs : ∀ I ∈ S, I ∈ (Ideal.span {P,Q}).minimalPrimes)
    (T : S → Finset Pt) (hT : ∀ i, SectionAt i.val d (T i)) :
    (∑ i, (T i).card) ≤ 27 * dimCost P Q * (d+1) := by
  classical
  choose A ha hd hx using hT
  choose G hg using separate_factor hs
  choose F hf using fun i => separate_point (T i)
  obtain ⟨b,hb⟩ := (Set.finite_range fun z : (i : S) × (T i) =>
    (G z.1).totalDegree + (F z.1 z.2).totalDegree).bddAbove
  let m := b+1
  let f (i : S) (z : Fin m × (T i)) := A i ^ z.1.val * F i z.2
  have h : ∀ i : S, FreeMod i.val (f i) := by
    intro i
    exact power_step i.val (i.val ⊔ Ideal.span {A i}) (A i)
      le_sup_left ((show Ideal.span {A i} ≤ i.val ⊔ Ideal.span {A i} from le_sup_right)
        (Ideal.subset_span (by simp)))
      (fun _ h => ((hs _ i.property).1.1.mem_or_mem h).resolve_left (ha i))
      (point_free _ _ _ (hx i) (hf i)) m
  have hG : ∀ i : S, G i ∉ i.val ∧ ∀ j : S, j ≠ i → G i ∈ j.val := hg
  have hcard := free_card hp hPQ (many_free hs hG h) (m*d+b) (by
    rintro ⟨i,j,x⟩
    have hbx : (G i).totalDegree + (F i x).totalDegree ≤ b := hb ⟨⟨i,x⟩,rfl⟩
    unfold f
    dsimp only
    have he := (totalDegree_pow (A i) j.val).trans (Nat.mul_le_mul j.isLt.le (hd i))
    refine (totalDegree_mul _ _).trans ((Nat.add_le_add_left
      (totalDegree_mul _ _) _).trans ?_)
    omega)
  simp only [Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe,
    ← Finset.mul_sum] at hcard
  apply Nat.le_of_mul_le_mul_left (c := m) _ (Nat.succ_pos b)
  refine hcard.trans (le_of_eq ?_)
  unfold m
  ring

end MaxwellCurve
end

/- ## Summing the section bounds -/

noncomputable section
namespace MaxwellCurve
open MvPolynomial Finset Module Set
open scoped BigOperators

def CutsBound (I : Ideal Pol) (d b : ℕ) : Prop :=
  ∀ T : Finset Pt, SectionAt I d T → T.card ≤ b

theorem cut_along {I : Ideal Pol} {d b : ℕ} (h : CutsBound I d b)
    {A : Pol} (ha : A ∉ I) (hd : A.totalDegree ≤ d)
    {α : Type} {x : α → Pt} (hi : Function.Injective x)
    (S : Finset α) (hs : ∀ i ∈ S, OnCurve I (x i) ∧ eval (x i) A = 0) :
    S.card ≤ b := by
  classical
  rw [← Finset.card_image_of_injective S hi]
  apply h
  refine ⟨A,ha,hd,?_⟩
  intro y hy
  obtain ⟨i,hsi,rfl⟩ := Finset.mem_image.mp hy
  exact hs i hsi

theorem cut_budgets {P Q : Pol} (hp : P ≠ 0) (hPQ : IsRelPrime P Q)
    (d : ℕ) {S : Finset (Ideal Pol)}
    (hs : ∀ I ∈ S, I ∈ (Ideal.span {P,Q}).minimalPrimes) :
    ∃ b : S → ℕ, (∑ i, b i) ≤ 27 * dimCost P Q * (d+1) ∧
      ∀ i, CutsBound i.val d (b i) := by
  classical
  have h : ∀ i : S, ∃ T : Finset Pt, SectionAt i.val d T ∧ CutsBound i.val d T.card := by
    intro i
    let s : Set ℕ := {k | ∃ T : Finset Pt, SectionAt i.val d T ∧ T.card = k}
    have h0 : 0 ∈ s := by
      refine ⟨∅, ⟨1, ?_, by simp, by simp⟩, rfl⟩
      exact fun h => (hs _ i.property).1.1.ne_top ((Ideal.eq_top_iff_one _).mpr h)
    have hb : BddAbove s := by
      refine ⟨27 * dimCost P Q * (d+1), ?_⟩
      rintro k ⟨T,hT,rfl⟩
      let U := ({i.val} : Finset (Ideal Pol))
      have hu : ∀ I ∈ U, I ∈ (Ideal.span {P,Q}).minimalPrimes := by
        intro I hi
        rw [Finset.mem_singleton.mp hi]
        exact hs _ i.property
      have ht : ∀ j : U, SectionAt j.val d T := by
        intro j
        rw [Finset.mem_singleton.mp j.property]
        exact hT
      simpa [U] using section_sum hp hPQ d hu (fun _ => T) ht
    obtain ⟨T,hT,hcard⟩ := Nat.sSup_mem ⟨0,h0⟩ hb
    refine ⟨T,hT,?_⟩
    intro U hU
    rw [hcard]
    exact le_csSup hb (show U.card ∈ s from ⟨U,hU,rfl⟩)
  choose T ht hb using h
  exact ⟨fun i => (T i).card, section_sum hp hPQ d hs T ht, hb⟩

theorem has_factor {P Q : Pol} {x : Pt} (hp : eval x P = 0) (hq : eval x Q = 0) :
    ∃ I ∈ (Ideal.span {P,Q}).minimalPrimes, OnCurve I x := by
  have h : Ideal.span {P,Q} ≤ RingHom.ker (eval x) := by
    apply Ideal.span_le.mpr
    rintro f (rfl | hf)
    · exact RingHom.mem_ker.mpr hp
    · rw [Set.mem_singleton_iff.mp hf]
      exact RingHom.mem_ker.mpr hq
  have : (RingHom.ker (eval x)).IsPrime := RingHom.ker_isPrime _
  obtain ⟨I,hI,hi⟩ := Ideal.exists_minimalPrimes_le h
  exact ⟨I,hI,fun _ h => RingHom.mem_ker.mp (hi h)⟩

theorem curve_count {P Q : Pol} (hp : P ≠ 0) (hPQ : IsRelPrime P Q) (d K : ℕ)
    {T : Finset Pt} (hT : ∀ x ∈ T, eval x P = 0 ∧ eval x Q = 0)
    (h : ∀ I ∈ (Ideal.span {P,Q}).minimalPrimes, ∀ b, CutsBound I d b →
      ∀ U : Finset Pt, U ⊆ T → (∀ x ∈ U, OnCurve I x) → U.card ≤ K*b) :
    T.card ≤ K * (27 * dimCost P Q * (d+1)) := by
  classical
  let J : Ideal Pol := Ideal.span {P,Q}
  have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing Pol J
  let S := hfin.toFinset
  have hs : ∀ I ∈ S, I ∈ J.minimalPrimes := fun _ h => hfin.mem_toFinset.mp h
  obtain ⟨b,hb,hbc⟩ := cut_budgets hp hPQ d hs
  let U (i : S) := T.filter (OnCurve i.val)
  have hu : T ⊆ univ.biUnion U := by
    intro x hx
    obtain ⟨I,hi,hxI⟩ := has_factor (hT x hx).1 (hT x hx).2
    exact Finset.mem_biUnion.mpr ⟨⟨I,hfin.mem_toFinset.mpr hi⟩,mem_univ _,
      Finset.mem_filter.mpr ⟨hx,hxI⟩⟩
  calc
    _ ≤ (univ.biUnion U).card := Finset.card_le_card hu
    _ ≤ ∑ i, (U i).card := Finset.card_biUnion_le
    _ ≤ ∑ i, K * b i := by
      apply Finset.sum_le_sum
      intro i _
      exact h _ (hs _ i.property) _ (hbc i) _ (Finset.filter_subset _ _)
        (fun _ hx => (Finset.mem_filter.mp hx).2)
    _ ≤ _ := by rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left _ hb

end MaxwellCurve
end

/- ## Derivations of polynomial rings -/

noncomputable section
namespace MaxwellCurve
open MvPolynomial Finset Module Set
open scoped BigOperators

theorem smaller_deriv (i : Fin 3) (P : Pol) (hp : pderiv i P ≠ 0) :
    (pderiv i P).totalDegree < P.totalDegree := by
  have hs : (pderiv i P).support.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (by simpa using hp)
  obtain ⟨m,hm,he⟩ := Finset.exists_mem_eq_sup (s := (pderiv i P).support) hs
    (fun m => m.sum (fun _ e => e))
  change (pderiv i P).support.sup (fun m => m.sum fun _ e => e) < _
  rw [he]
  have h : m + Finsupp.single i 1 ∈ P.support := by
    rw [MvPolynomial.mem_support_iff,coeff_pderiv] at hm
    exact mem_support_iff.mpr (left_ne_zero_of_mul hm)
  have hh := MvPolynomial.le_totalDegree h
  rw [Finsupp.sum_add_index' (by simp) (by simp), Finsupp.sum_single_index (by simp)] at hh
  exact hh

theorem deriv_le (i : Fin 3) (P : Pol) : (pderiv i P).totalDegree ≤ P.totalDegree := by
  by_cases he : pderiv i P = 0
  · simp [he]
  exact (smaller_deriv i P he).le

theorem deriv_nonzero {P : Pol} {i : Fin 3} (hi : i ∈ P.vars) : pderiv i P ≠ 0 := by
  obtain ⟨m,hm,hmi⟩ := (mem_vars_iff_mem_support i).mp hi
  let a := Finsupp.single i (1:ℕ)
  have ha : a ≤ m := by
    intro j
    by_cases h : i = j
    · subst j
      simpa [a] using Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hmi)
    · simp [a, h]
  intro he
  have h := coeff_pderiv (i := i) P (m-a)
  rw [he, coeff_zero,show m - a + Finsupp.single i 1 = m from tsub_add_cancel_of_le ha] at h
  exact (mul_ne_zero (mem_support_iff.mp hm) (by positivity)) h.symm

theorem vars_deriv (P : Pol) (i : Fin 3) : (pderiv i P).vars ⊆ P.vars := by
  intro j hj
  obtain ⟨m,hm,hmj⟩ := (mem_vars_iff_mem_support j).mp hj
  rw [MvPolynomial.mem_support_iff, coeff_pderiv] at hm
  apply (mem_vars_iff_mem_support j).mpr
  refine ⟨m + Finsupp.single i 1, mem_support_iff.mpr (left_ne_zero_of_mul hm), ?_⟩
  rw [Finsupp.mem_support_iff, Finsupp.add_apply]
  exact Nat.ne_of_gt (Nat.add_pos_left (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmj)) _)

theorem descend {I : Ideal Pol} (hI : I.IsPrime) (P : Pol) (hp : P ∈ I) (hP : P ≠ 0) :
    ∃ A ∈ I, A.totalDegree ≤ P.totalDegree ∧ A.vars ⊆ P.vars ∧
      ∃ i : Fin 3, pderiv i A ∉ I := by
  classical
  have hne : P.vars.Nonempty := by
    by_contra h
    have he := vars_eq_empty_iff_eq_C.mp (Finset.not_nonempty_iff_eq_empty.mp h)
    have hc : coeff 0 P ≠ 0 := by
      intro hz
      rw [hz,map_zero] at he
      exact hP he
    have h1 : (1 : Pol) ∈ I := by
      have := I.mul_mem_left (C (coeff 0 P)⁻¹) hp
      rw [show C (coeff 0 P)⁻¹ * P = (1 : Pol) from by
        calc
          _ = C (coeff 0 P)⁻¹ * C (coeff 0 P) := congrArg _ he
          _ = _ := by rw [← map_mul, inv_mul_cancel₀ hc, map_one]] at this
      exact this
    exact hI.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
  obtain ⟨i,hi⟩ := hne
  by_cases h : pderiv i P ∈ I
  · obtain ⟨A,ha,hd,hv,he⟩ := descend hI (pderiv i P) h (deriv_nonzero hi)
    exact ⟨A,ha,hd.trans (deriv_le i P),hv.trans (vars_deriv P i),he⟩
  · exact ⟨P,hp,le_rfl,Finset.Subset.refl _,i,h⟩
termination_by P.totalDegree
decreasing_by exact smaller_deriv _ _ (deriv_nonzero hi)

theorem avoid_variable {P Q : Pol} (hp : P ≠ 0) (hc : IsRelPrime P Q) (i : Fin 3) :
    ∃ F ∈ Ideal.span {P,Q}, F ≠ 0 ∧ F.totalDegree ≤ 200 * dimCost P Q ∧ i ∉ F.vars := by
  classical
  let m := 100 * dimCost P Q
  let α := Fin 2 → Fin m
  let e (a : α) : Fin 3 →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (i.insertNth 0 (fun j => (a j).val))
  have hev (a : α) (j : Fin 3) :
      e a j = (i.insertNth 0 (fun k => (a k).val) : Fin 3 → ℕ) j := rfl
  have he : Function.Injective e := by
    intro a b hab
    have hh := Finsupp.equivFunOnFinite.symm.injective hab
    funext j
    apply Fin.ext
    simpa using congrFun hh (i.succAbove j)
  let f (a : α) : Pol := monomial (e a) 1
  have hd : ∀ a : α, (f a).totalDegree ≤ 2*m := by
    intro a
    apply (totalDegree_monomial_le _ _).trans
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_succAbove _ i]
    simp only [id_eq, hev, Fin.insertNth_apply_same,
      Fin.insertNth_apply_succAbove, zero_add]
    calc
      _ ≤ ∑ _ : Fin 2, m := Finset.sum_le_sum fun j _ => (a j).isLt.le
      _ = 2*m := by simp
  have h : ¬ FreeMod (Ideal.span {P,Q}) f := by
    intro hfree
    have H := free_card hp hc hfree (2*m) hd
    simp only [α, Fintype.card_fun, Fintype.card_fin] at H
    unfold m at H
    have hpos := dimCost_pos P Q
    nlinarith
  unfold FreeMod at h
  push Not at h
  obtain ⟨c,hc',a,ha⟩ := h
  refine ⟨_,hc',?_,?_,?_⟩
  · intro hz
    have h := congrArg (coeff (e a)) hz
    rw [coeff_sum, Finset.sum_eq_single a, coeff_C_mul, coeff_zero] at h
    · simp [f,ha] at h
    · intro b _ hba
      rw [coeff_C_mul,coeff_monomial,if_neg (fun h => hba (he h)),mul_zero]
    · simp
  · apply totalDegree_finsetSum_le
    intro j _
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C, zero_add]
    exact (hd j).trans (by unfold m; exact le_of_eq (by ring))
  · intro hi
    obtain ⟨b,hb,hbi⟩ := (mem_vars_iff_mem_support i).mp hi
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp (support_sum hb)
    rw [MvPolynomial.mem_support_iff, coeff_C_mul] at hj
    have hbj : b = e j := by
      by_contra h
      exact hj (by simp [f,coeff_monomial,Ne.symm h])
    rw [hbj,Finsupp.mem_support_iff] at hbi
    exact hbi (by rw [hev]; simp)

end MaxwellCurve
end

/- ## Low-degree tangent fields -/

noncomputable section
namespace MaxwellCurve
open MvPolynomial Finset Module Set
open scoped BigOperators

abbrev VecDer := Derivation ℝ Pol Pol

def jac (A B : Pol) (i j : Fin 3) : Pol := pderiv i A * pderiv j B - pderiv j A * pderiv i B

def crossD (A B : Pol) (i j k : Fin 3) : VecDer :=
  jac A B j k • pderiv i + jac A B k i • pderiv j + jac A B i j • pderiv k

theorem jac_le (A B : Pol) (i j : Fin 3) : (jac A B i j).totalDegree ≤
    A.totalDegree + B.totalDegree :=
  (totalDegree_sub _ _).trans (max_le
    ((totalDegree_mul _ _).trans (Nat.add_le_add (deriv_le _ _) (deriv_le _ _)))
    ((totalDegree_mul _ _).trans (Nat.add_le_add (deriv_le _ _) (deriv_le _ _))))

theorem cross_le (A B : Pol) (i j k : Fin 3) (U : Pol) :
    (crossD A B i j k U).totalDegree ≤ A.totalDegree + B.totalDegree + U.totalDegree := by
  simp only [crossD, Derivation.add_apply, Derivation.smul_apply, smul_eq_mul]
  apply (totalDegree_add _ _).trans
  apply max_le
  · apply (totalDegree_add _ _).trans
    apply max_le
    all_goals exact (totalDegree_mul _ _).trans (Nat.add_le_add (jac_le _ _ _ _) (deriv_le _ _))
  exact (totalDegree_mul _ _).trans (Nat.add_le_add (jac_le _ _ _ _) (deriv_le _ _))

theorem cross_preserves (A B : Pol) (i j k : Fin 3) (U : Pol)
    (hu : U ∈ Ideal.span {A,B}) : crossD A B i j k U ∈ Ideal.span {A,B} := by
  let Y := crossD A B i j k
  have ha : Y A = 0 := by
    simp only [Y, crossD, jac, Derivation.add_apply, Derivation.smul_apply, smul_eq_mul]
    ring
  have hb : Y B = 0 := by
    simp only [Y, crossD, jac, Derivation.add_apply, Derivation.smul_apply, smul_eq_mul]
    ring
  obtain ⟨a,b,rfl⟩ := Ideal.mem_span_pair.mp hu
  change Y (a*A+b*B) ∈ _
  rw [map_add, Y.leibniz, Y.leibniz, ha, hb]
  simp only [smul_eq_mul,mul_zero,zero_add]
  exact Ideal.mem_span_pair.mpr ⟨Y a,Y b,by ring⟩

theorem minimal_jac {P Q : Pol} {I : Ideal Pol}
    (h : I ∈ (Ideal.span {P,Q}).minimalPrimes) {A B : Pol} (ha : A ∈ I) (hb : B ∈ I)
    {i j : Fin 3} (hl : jac A B i j ∉ I) : I ∈ (Ideal.span {A,B}).minimalPrimes := by
  classical
  have : I.IsPrime := h.1.1
  have hh : I.height ≤ ((2 : ℕ) : ℕ∞) := by
    have hs : I ∈ (Ideal.span (↑({P,Q} : Finset Pol) : Set Pol)).minimalPrimes := by
      simpa using h
    apply (Ideal.height_le_card_of_mem_minimalPrimes_span_finset hs).trans
    exact_mod_cast (show ({P,Q} : Finset Pol).card ≤ 2 by
      simpa using Finset.card_insert_le P ({Q} : Finset Pol))
  have hsub : Ideal.span {A,B} ≤ I := by
    rw [Ideal.span_le]
    rintro x (rfl | hx)
    · exact ha
    · rw [Set.mem_singleton_iff.mp hx]
      exact hb
  refine ⟨⟨h.1.1,hsub⟩,?_⟩
  intro J hJ hle
  by_contra hn
  have hj : J.IsPrime := hJ.1
  have ha' : A ∈ J := hJ.2 (Ideal.subset_span (by simp))
  have hb' : B ∈ J := hJ.2 (Ideal.subset_span (by simp))
  have hlt := Ideal.height_le_iff.mp hh J hj (lt_of_le_not_ge hle hn)
  have hj1 : J.height ≤ 1 := by
    simpa using hlt
  have hj0 : J ≠ ⊥ := by
    intro he
    rw [he,Ideal.mem_bot] at ha'
    exact hl (by simp [jac,ha'])
  have hjh := (Order.le_one_iff.mp hj1).resolve_left
    (mt Ideal.height_eq_zero_iff_eq_bot.mp hj0)
  obtain ⟨r,hr,hp⟩ := hj.exists_mem_prime_of_ne_bot hj0
  have he := Ideal.eq_span_singleton_of_height_eq_one hjh hr hp
  rw [he,Ideal.mem_span_singleton] at ha' hb'
  obtain ⟨a,rfl⟩ := ha'
  obtain ⟨b,rfl⟩ := hb'
  apply hl
  apply hle
  rw [he,Ideal.mem_span_singleton,jac,pderiv_mul,pderiv_mul,pderiv_mul,pderiv_mul]
  refine ⟨pderiv i r * a * pderiv j b + pderiv i a * pderiv j r * b +
    r * pderiv i a * pderiv j b - pderiv j r * a * pderiv i b -
    pderiv j a * pderiv i r * b - r * pderiv j a * pderiv i b, by ring⟩

end MaxwellCurve
end

/- ## Choosing a derivation on each component -/

noncomputable section
namespace MaxwellCurve
open MvPolynomial Finset Module Set
open scoped BigOperators

theorem nat_notMem {I : Ideal Pol} (hp : I.IsPrime) (n : ℕ) : ((↑(n+1)) : Pol) ∉ I := by
  rw [← C_eq_coe_nat]
  intro h
  have h0 : (↑(n+1) : ℝ) ≠ 0 := by positivity
  have hu := I.mul_mem_left (C (↑(n+1) : ℝ)⁻¹) h
  rw [← map_mul, inv_mul_cancel₀ h0, map_one] at hu
  exact hp.ne_top ((Ideal.eq_top_iff_one _).mpr hu)

theorem power_preserve {J I : Ideal Pol} (hi : I.IsPrime) (hji : J ≤ I)
    (Y : VecDer) (hy : ∀ U ∈ J, Y U ∈ J) (A : Pol) (ha : A ∈ I) (n : ℕ)
    (s : Pol) (hs : s ∉ I) (h : s * A ^ n ∈ J) : Y A ∈ I := by
  induction n generalizing s with
  | zero =>
    exact (hs (hji (by simpa using h))).elim
  | succ n ih =>
    by_contra hna
    let t := (↑(n+1) : Pol) * s * Y A + A * Y s
    have ht : t ∉ I := by
      intro hh
      have hu := I.sub_mem hh (I.mul_mem_right (Y s) ha)
      dsimp [t] at hu
      rw [add_sub_cancel_right] at hu
      exact hi.mul_notMem (hi.mul_notMem (nat_notMem hi n) hs) hna hu
    apply hna (ih t ht ?_)
    have hh := hy _ h
    rw [show t * A ^ n = Y (s * A ^ (n+1)) from ?_]
    · exact hh
    rw [Y.leibniz,Y.leibniz_pow,Nat.add_sub_cancel]
    simp only [smul_eq_mul,nsmul_eq_mul,t,pow_succ]
    ring

theorem minimal_preserve {J I : Ideal Pol} (h : I ∈ J.minimalPrimes)
    (Y : VecDer) (hy : ∀ U ∈ J, Y U ∈ J) (H : Pol) (hh : H ∈ I) : Y H ∈ I := by
  classical
  have hf := Ideal.finite_minimalPrimes_of_isNoetherianRing Pol J
  let S := hf.toFinset
  have hs : ∀ K ∈ S, K ∈ J.minimalPrimes := fun _ hk => hf.mem_toFinset.mp hk
  let i : S := ⟨I,hf.mem_toFinset.mpr h⟩
  obtain ⟨s,hsi,hso⟩ := separate_factor hs i
  have hr : s * H ∈ J.radical := by
    rw [← Ideal.sInf_minimalPrimes,Ideal.mem_sInf]
    intro K hk
    by_cases he : K = I
    · subst K
      exact I.mul_mem_left _ hh
    have hm : s ∈ K := hso ⟨K,hf.mem_toFinset.mpr hk⟩ (fun he' =>
      he (congrArg Subtype.val he'))
    exact K.mul_mem_right _ hm
  obtain ⟨n,hn⟩ := hr
  rw [mul_pow] at hn
  exact power_preserve h.1.1 h.1.2 Y hy H hh n (s^n) (mt (h.1.1.mem_of_pow_mem n) hsi) hn

theorem has_tangent {P Q : Pol} (hp : P ≠ 0) (hc : IsRelPrime P Q)
    {I : Ideal Pol} (hi : I ∈ (Ideal.span {P,Q}).minimalPrimes) :
    ∃ (Y : VecDer) (k : Fin 3), Y (X k) ∉ I ∧
      (∀ U ∈ I, Y U ∈ I) ∧ ∀ U : Pol, (Y U).totalDegree ≤ 201 * dimCost P Q + U.totalDegree := by
  classical
  have hI := hi.1.1
  have hpi : P ∈ I := hi.1.2 (Ideal.subset_span (by simp))
  obtain ⟨A,ha,hda,_,i,hA⟩ := descend hI P hpi hp
  obtain ⟨F,hf,hF,hdf,hv⟩ := avoid_variable hp hc i
  obtain ⟨B,hb,hdb,hbv,j,hB⟩ := descend hI F (hi.1.2 hf) hF
  have he : pderiv i B = 0 := pderiv_eq_zero_of_notMem_vars (fun h => hv (hbv h))
  have hl : jac A B i j ∉ I := by
    rw [jac,he,mul_zero,sub_zero]
    exact hI.mul_notMem hA hB
  have hex : ∀ u v : Fin 3, ∃ k : Fin 3, k ≠ u ∧ k ≠ v := by decide
  obtain ⟨k,hki,hkj⟩ := hex i j
  refine ⟨crossD A B i j k,k,?_,minimal_preserve (minimal_jac hi ha hb hl) _
    (cross_preserves A B i j k),?_⟩
  · simpa [crossD, Derivation.add_apply,Derivation.smul_apply, pderiv_X_of_ne hki,
      pderiv_X_of_ne hkj] using hl
  intro U
  apply (cross_le _ _ _ _ _ _).trans
  have h0 : P.totalDegree ≤ dimCost P Q := by unfold dimCost; nlinarith
  omega

end MaxwellCurve
end

/- ## Integral curves -/

noncomputable section
namespace MaxwellCurve
open MvPolynomial Finset Module Set
open scoped BigOperators

open Metric Filter
open scoped NNReal Topology

def Runs (V : Pt → Pt) (x : ℝ → Pt) : Prop := ∀ t, HasDerivAt x (V (x t)) t

theorem runs_unique {V : Pt → Pt} {K : ℝ≥0} (hv : LipschitzWith K V)
    {x y : ℝ → Pt} (hx : Runs V x) (hy : Runs V y) {t : ℝ} (he : x t = y t) : x = y :=
  ODE_solution_unique_univ (v := fun _ => V) (s := fun _ => Set.univ)
    (fun _ => hv.lipschitzOnWith) (fun t => ⟨hx t,trivial⟩) (fun t => ⟨hy t,trivial⟩) he

theorem Runs.shift {V : Pt → Pt} {x : ℝ → Pt} (hx : Runs V x) (a : ℝ) :
    Runs V (fun t => x (t+a)) :=
  fun t => (hx (t+a)).comp_add_const t a

theorem runs_exists (V : Pt → Pt) {K : ℝ≥0} (hv : LipschitzWith K V)
    (hbd : ∃ C, ∀ x, ‖V x‖ ≤ C) (x : Pt) :
    ∃ y : ℝ → Pt, y 0 = x ∧ Runs V y := by
  obtain ⟨C,hC⟩ := hbd
  let L : ℝ≥0 := ⟨C,(norm_nonneg _).trans (hC x)⟩
  have hloc : ∀ a : ℝ, ∃ y : ℝ → Pt, y 0 = x ∧
      ∀ t ∈ Set.Ioo (-(|a|+1)) (|a|+1), HasDerivAt y (V (y t)) t := by
    intro a
    have h0 : 0 < |a|+1 := by positivity
    let t₀ : Set.Icc (-(|a|+1)) (|a|+1) := ⟨0,by constructor <;> linarith⟩
    let R : ℝ≥0 := ⟨|a|+1,h0.le⟩
    have hL : IsPicardLindelof (fun _ => V) t₀ x (L*R) 0 L K := by
      refine ⟨fun _ _ => hv.lipschitzOnWith,fun _ _ => continuousOn_const,
        fun _ _ y _ => hC y,?_⟩
      simp [t₀, R]
      exact le_rfl
    obtain ⟨y,h0,hy⟩ := hL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    exact ⟨y,h0,fun t ht => (hy t ⟨ht.1.le,ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩
  choose y h0 hy using hloc
  let f (t : ℝ) := y t t
  refine ⟨f,h0 0,?_⟩
  intro t
  have hm : ∀ a : ℝ, a ∈ Set.Ioo (-(|a|+1)) (|a|+1) :=
    fun a => ⟨by linarith [neg_le_abs a],by linarith [le_abs_self a]⟩
  apply (hy t t (hm t)).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds (hm t)] with u hu
  let r := min (|t|+1) (|u|+1)
  have hr : 0 < r := by unfold r; positivity
  have ht' : Set.Ioo (-r) r ⊆ Set.Ioo (-(|t|+1)) (|t|+1) :=
    Set.Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
  have hu' : Set.Ioo (-r) r ⊆ Set.Ioo (-(|u|+1)) (|u|+1) :=
    Set.Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _)
  have hur : u ∈ Set.Ioo (-r) r := by
    have h1 := hm u
    simp only [Set.mem_Ioo] at hu h1
    refine ⟨?_, lt_min hu.2 h1.2⟩
    exact neg_lt.mp (lt_min (neg_lt.mp hu.1) (neg_lt.mp h1.1))
  exact ODE_solution_unique_of_mem_Ioo (v := fun _ => V) (s := fun _ => Set.univ)
    (fun _ _ => hv.lipschitzOnWith) (show (0:ℝ) ∈ Set.Ioo (-r) r from ⟨neg_lt_zero.mpr hr,hr⟩)
    (fun a ha => ⟨hy u a (hu' ha),trivial⟩) (fun a ha => ⟨hy t a (ht' ha),trivial⟩)
    ((h0 u).trans (h0 t).symm) hur

theorem smooth_eval (H : Pol) : ContDiff ℝ 1 (fun x : Pt => eval x H) := by
  induction H using MvPolynomial.induction_on with
  | C c => simpa using (contDiff_const (c := c) : ContDiff ℝ 1 (fun _ : Pt => c))
  | add _ _ ih1 ih2 => simpa using ih1.add ih2
  | mul_X _ i ih =>
    simp only [map_mul,eval_X]
    exact ih.mul (by fun_prop)

theorem cut_extension {R : ℝ} (hr : 0 < R) {V : Pt → Pt} (hv : ContDiff ℝ 1 V) :
    ∃ (W : Pt → Pt) (K : ℝ≥0), LipschitzWith K W ∧ (∃ C, ∀ x, ‖W x‖ ≤ C) ∧
      ∀ x, ‖x‖ ≤ R → W x = V x := by
  let b : ContDiffBump (0 : Pt) := ⟨R,R+1,hr,by linarith⟩
  let W : Pt → Pt := ⇑b • V
  have hc : HasCompactSupport W := b.hasCompactSupport.smul_right
  have hd : ContDiff ℝ 1 W := (b.contDiff (n := 1)).smul hv
  obtain ⟨K,hk⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hd (by simp)
  refine ⟨W,K,hk,hc.exists_bound_of_continuous hd.continuous,?_⟩
  intro x hx
  have he : b x = 1 := b.one_of_mem_closedBall (by simpa [b] using hx)
  simp [W,he]

end MaxwellCurve
end

/- ## Invariance of a prime component -/

noncomputable section
namespace MaxwellCurve
open MvPolynomial Finset Module Set
open scoped BigOperators

open Metric
open scoped NNReal

def fieldOf (Y : VecDer) (x : Pt) : Pt := fun i => eval x (Y (X i))

theorem smooth_field (Y : VecDer) : ContDiff ℝ 1 (fieldOf Y) :=
  contDiff_pi.mpr (fun _ => smooth_eval _)

theorem Runs.along {Y : VecDer} {x : ℝ → Pt} (h : Runs (fieldOf Y) x)
    (H : Pol) (t : ℝ) : HasDerivAt (fun u => eval (x u) H) (eval (x t) (Y H)) t := by
  induction H using MvPolynomial.induction_on with
  | C c =>
    have he : Y (C c) = 0 := by simpa [algebraMap_eq] using Y.map_algebraMap c
    simpa [he] using hasDerivAt_const t c
  | add _ _ ih1 ih2 =>
    simp only [map_add]
    exact ih1.add ih2
  | mul_X P i ih =>
    have hx := hasDerivAt_pi.mp (h t) i
    simp only [Y.leibniz,smul_eq_mul,map_add,map_mul,eval_X]
    rw [add_comm,mul_comm (x t i)]
    exact ih.mul hx

theorem Runs.cont {V : Pt → Pt} {x : ℝ → Pt} (h : Runs V x) : Continuous x :=
  continuous_iff_continuousAt.mpr fun t => (h t).continuousAt

theorem system_unique {m : ℕ} (F : Pt × (Fin m → ℝ) → (Fin m → ℝ))
    (hF : ContDiff ℝ 1 F) (hz : ∀ y, F (y,0) = 0)
    {x : ℝ → Pt} {g : ℝ → (Fin m → ℝ)} (hg : ∀ t, HasDerivAt g (F (x t,g t)) t)
    (h0 : g 0 = 0) {R : ℝ} (hr : ∀ t, ‖(x t,g t)‖ ≤ R) : g = fun _ => 0 := by
  let S := closedBall (0 : Pt × (Fin m → ℝ)) R
  obtain ⟨K,hK⟩ := hF.contDiffOn.exists_lipschitzOnWith (by simp) (convex_closedBall _ _)
    (isCompact_closedBall (0 : Pt × (Fin m → ℝ)) R)
  let v (t : ℝ) (z : Fin m → ℝ) := F (x t,z)
  let s (t : ℝ) := {z | (x t,z) ∈ S}
  have hl (t : ℝ) : LipschitzOnWith K (v t) (s t) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro z h1 w h2
    have h' := hK.dist_le_mul (x t,z) h1 (x t,w) h2
    simpa [v,Prod.dist_eq] using h'
  apply ODE_solution_unique_univ hl _ _ h0
  · intro t
    exact ⟨hg t, by simpa [s,S] using hr t⟩
  · intro t
    refine ⟨by simpa [v,hz] using hasDerivAt_const t (0 : Fin m → ℝ),?_⟩
    have h' := hr t
    rw [Prod.norm_def] at h'
    simp only [s,S, Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right, Prod.norm_def,
      norm_zero, max_eq_left (norm_nonneg _)]
    exact (le_max_left _ _).trans h'

theorem Runs.stays {Y : VecDer} {x : ℝ → Pt} (h : Runs (fieldOf Y) x)
    {R : ℝ} (hr : ∀ t, ‖x t‖ ≤ R)
    {I : Ideal Pol} (hi : ∀ H ∈ I, Y H ∈ I) (h0 : OnCurve I (x 0)) :
    ∀ t, OnCurve I (x t) := by
  classical
  have hfg : I.FG := (isNoetherianRing_iff_ideal_fg Pol).mp inferInstance I
  obtain ⟨m,G,hG⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hfg
  have he : Ideal.span (Set.range G) = I := hG
  have hm (i : Fin m) : G i ∈ I := by rw [← he]; exact Ideal.subset_span (Set.mem_range_self i)
  have hc : ∀ i, ∃ c : Fin m → Pol, ∑ j, c j * G j = Y (G i) := by
    intro i
    apply Ideal.mem_span_range_iff_exists_fun.mp
    rw [he]
    exact hi _ (hm i)
  choose c hc using hc
  let F (p : Pt × (Fin m → ℝ)) (i : Fin m) := ∑ j, eval p.1 (c i j) * p.2 j
  have hF : ContDiff ℝ 1 F := by
    refine contDiff_pi.mpr (fun i => ?_)
    unfold F
    refine ContDiff.sum (fun j _ => ?_)
    exact ((smooth_eval _).comp contDiff_fst).mul (by fun_prop)
  let γ (p : Pt) (i : Fin m) := eval p (G i)
  let g (t : ℝ) := γ (x t)
  have hd : ∀ t, HasDerivAt g (F (x t,g t)) t := by
    intro t
    refine hasDerivAt_pi.mpr (fun i => ?_)
    have h' := h.along (G i) t
    rw [← hc] at h'
    simpa only [F,g,γ,map_sum,map_mul] using h'
  have hb : Continuous (fun y : Pt => (y,γ y)) :=
    continuous_id.prodMk (continuous_pi fun i => (smooth_eval _).continuous)
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : Pt) R).exists_bound_of_continuousOn hb.continuousOn
  have hg : g = fun _ => 0 := system_unique F hF (by simp [F,funext_iff]) hd
    (funext (fun i => h0 _ (hm i))) (R := B)
    (fun t => hB (x t) (by simpa using hr t))
  intro t H hH
  rw [← he] at hH
  obtain ⟨a,rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hH
  rw [map_sum]
  exact Finset.sum_eq_zero (fun j _ => by
    have h' : eval (x t) (G j) = 0 := congrFun (congrFun hg t) j
    rw [map_mul,h',mul_zero])

end MaxwellCurve
end

/- ## Bounded trajectories -/

noncomputable section
namespace MaxwellCurve
open MvPolynomial Finset Module Set
open scoped BigOperators

open scoped NNReal

def wall (R : ℝ) : Pol := ∏ i : Fin 3, (C (R^2) - (X i)^2)

theorem wall_degree (R : ℝ) : (wall R).totalDegree ≤ 6 := by
  apply (totalDegree_finsetProd _ _).trans
  calc
    _ ≤ ∑ _ : Fin 3, 2 := Finset.sum_le_sum (fun i _ =>
      (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_C]; decide)
        ((totalDegree_pow _ _).trans (by simp))))
    _ = 6 := by simp

theorem wall_zero {x : Pt} {R : ℝ} (hr : 0 < R) (hx : ‖x‖ = R) : eval x (wall R) = 0 := by
  have ha : ¬ ∀ i, ‖x i‖ < R := fun h => lt_irrefl R (hx ▸ (pi_norm_lt_iff hr).mpr h)
  push Not at ha
  obtain ⟨i,hi⟩ := ha
  have he : ‖x i‖ = R := le_antisymm ((norm_le_pi_norm x i).trans hx.le) hi
  simp only [wall,map_prod,map_sub,eval_C,map_pow,eval_X]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rw [← he,Real.norm_eq_abs,sq_abs,sub_self]

theorem wall_ne {x : Pt} {R : ℝ} (hx : ‖x‖ < R) : eval x (wall R) ≠ 0 := by
  simp only [wall,map_prod,map_sub,eval_C,map_pow,eval_X]
  refine Finset.prod_ne_zero_iff.mpr ?_
  intro i _
  have h := lt_of_le_of_lt (norm_le_pi_norm x i) hx
  rw [Real.norm_eq_abs,abs_lt] at h
  have ht := mul_pos (sub_pos.mpr h.2) (show 0 < R + x i by linarith [h.1])
  exact sub_ne_zero.mpr (ne_of_gt (by nlinarith))

theorem Runs.ne_zero {W : Pt → Pt} {K : ℝ≥0} (hW : LipschitzWith K W)
    {x : ℝ → Pt} (hx : Runs W x) (h0 : W (x 0) ≠ 0) (t : ℝ) : W (x t) ≠ 0 := by
  intro h
  have h' : Runs W (fun _ => x t) := fun u => by simpa [h] using hasDerivAt_const u (x t)
  have he := congrFun (runs_unique hW hx h' (t := t) rfl) 0
  exact h0 ((congrArg W he).trans h)

theorem Runs.range_eq {W : Pt → Pt} {K : ℝ≥0} (hW : LipschitzWith K W)
    {x y : ℝ → Pt} (hx : Runs W x) (hy : Runs W y) {a b : ℝ} (he : x a = y b) :
    Set.range x = Set.range y := by
  have h := runs_unique hW (hx.shift a) (hy.shift b) (t := 0) (by simpa using he)
  ext p
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨t-a+b, by simpa using (congrFun h (t-a)).symm⟩
  · rintro ⟨t,rfl⟩
    exact ⟨t-b+a, by simpa using congrFun h (t-b)⟩

theorem Runs.box {W : Pt → Pt} {K : ℝ≥0} (hW : LipschitzWith K W)
    {x : ℝ → Pt} (hx : Runs W x) (h0 : W (x 0) ≠ 0) {R : ℝ} (hr : ‖x 0‖ < R)
    (hw : ∀ p, ‖p‖ = R → W p = 0) (t : ℝ) : ‖x t‖ < R := by
  by_contra! h
  obtain ⟨u,hu⟩ := intermediate_value_univ 0 t hx.cont.norm
    (show R ∈ Set.Icc ‖x 0‖ ‖x t‖ from ⟨hr.le,h⟩)
  exact hx.ne_zero hW h0 u (hw _ hu)

theorem reach_level {f g : ℝ → ℝ} {R c : ℝ} (hc : 0 < c) (h0 : c < g 0)
    (h : ∀ t, HasDerivAt f (g t) t) (hg : Continuous g) (hb : ∀ t, f t ≤ R) :
    ∃ t, g t = c := by
  have ha := hb 0
  let T := (R - f 0 + 1)/c
  have hT : 0 < T := div_pos (by linarith) hc
  have ht : T * c = R - f 0 + 1 := div_mul_cancel₀ _ hc.ne'
  obtain ⟨a,_,he⟩ := exists_hasDerivAt_eq_slope f g hT
    (HasDerivAt.continuousOn fun t _ => h t) (fun t _ => h t)
  have hl : g a < c := by
    rw [he,sub_zero,div_lt_iff₀ hT]
    linarith [hb T]
  exact intermediate_value_univ a 0 hg ⟨hl.le,h0.le⟩

theorem parametrize {S : Finset Pt} {W : Pt → Pt} {K : ℝ≥0} (hW : LipschitzWith K W)
    (x : S → ℝ → Pt) (h0 : ∀ p, x p 0 = p.val) (hr : ∀ p, Runs W (x p))
    (hi : ∀ p, Function.Injective (x p)) :
    ∃ m : ℕ, ∃ r : Fin m → S,
      Function.Injective (fun z : Fin m × ℝ => x (r z.1) z.2) ∧
      ∀ p ∈ S, ∃ i t, x (r i) t = p := by
  classical
  let A := Set.range (fun p => Set.range (x p))
  have hf : A.Finite := Set.finite_range _
  let := hf.fintype
  let m := Fintype.card A
  let e : Fin m ≃ A := (Fintype.equivFin A).symm
  have hp : ∀ i, ∃ p : S, Set.range (x p) = (e i).val := fun i => (e i).property
  choose r hr' using hp
  refine ⟨m,r,?_,?_⟩
  · rintro ⟨i,s⟩ ⟨j,t⟩ he
    change x (r i) s = x (r j) t at he
    have heq : i = j := e.injective (Subtype.ext ((hr' i).symm.trans
      ((Runs.range_eq hW (hr _) (hr _) he).trans (hr' j))))
    subst j
    simp [hi _ he]
  intro p h
  let a : A := ⟨Set.range (x ⟨p,h⟩),Set.mem_range_self _⟩
  refine ⟨e.symm a,?_⟩
  change p ∈ Set.range (x (r _))
  rw [hr',e.apply_symm_apply]
  exact ⟨0,h0 _⟩

end MaxwellCurve
end

/- ## Covering a finite sample by trajectories -/

noncomputable section
namespace MaxwellCurve
open MvPolynomial Finset Module Set
open scoped BigOperators

abbrev Lines (m : ℕ) := Fin m × ℝ

structure Arcs (I : Ideal Pol) (Y : VecDer) (m : ℕ) where
  x : Lines m → Pt
  inj : Function.Injective x
  stays : ∀ z, OnCurve I (x z)
  scale : Pol
  regular : ∀ z, eval (x z) scale ≠ 0
  runs : ∀ i, Runs (fieldOf (scale • Y)) (fun t => x (i,t))

theorem Arcs.diff {I : Ideal Pol} {Y : VecDer} {m : ℕ} (a : Arcs I Y m)
    (H : Pol) (i : Fin m) (t : ℝ) :
    HasDerivAt (fun u => eval (a.x (i,u)) H)
      (eval (a.x (i,t)) a.scale * eval (a.x (i,t)) (Y H)) t := by
  simpa only [Derivation.smul_apply,smul_eq_mul,map_mul] using (a.runs i).along H t

theorem select_arcs {I : Ideal Pol} {d b : ℕ} (hc : CutsBound I d b)
    {Y : VecDer} (hi : ∀ U ∈ I, Y U ∈ I)
    (k : Fin 3) (B : Pol) (hd : 2 * (6 + B.totalDegree) + 2 * (Y (X k)).totalDegree ≤ d)
    {S : Finset Pt} (hne : S.Nonempty) (hs : ∀ p ∈ S, OnCurve I p)
    (hsB : ∀ p ∈ S, eval p B ≠ 0) (hsL : ∀ p ∈ S, eval p (Y (X k)) ≠ 0) :
    ∃ m ≤ b, ∃ a : Arcs I Y m, (∀ z, eval (a.x z) B ≠ 0) ∧
      (∀ z, eval (a.x z) (Y (X k)) ≠ 0) ∧ ∀ p ∈ S, ∃ z, a.x z = p := by
  classical
  obtain ⟨p0,hp0,hmax⟩ := S.exists_max_image (fun p => ‖p‖) hne
  let R := ‖p0‖ + 1
  have hr : 0 < R := by unfold R; positivity
  have hsr (p : S) : ‖p.val‖ < R := lt_of_le_of_lt (hmax _ p.property) (by unfold R; linarith)
  let L := Y (X k)
  let M := wall R * B
  let A := M^2 * L
  let G := M^2 * L^2
  let Z : VecDer := A • Y
  have hzk (p : Pt) : fieldOf Z p k = eval p G := by
    simp only [fieldOf,Z,A,G,L,Derivation.smul_apply,smul_eq_mul,map_mul,map_pow]
    ring
  have hsg (p : Pt) (hp : p ∈ S) : 0 < eval p G := by
    have h1 := wall_ne (hsr ⟨p,hp⟩)
    have h2 := hsB p hp
    have h3 := hsL p hp
    change eval p (wall R) ≠ 0 at h1
    simp only [G,L,M,map_mul,map_pow]
    exact mul_pos (sq_pos_of_ne_zero (mul_ne_zero h1 h2)) (sq_pos_of_ne_zero h3)
  obtain ⟨p1,hp1,hmin⟩ := S.exists_min_image (fun p => eval p G) hne
  let c := eval p1 G / 2
  have hcp : 0 < c := half_pos (hsg p1 hp1)
  have hcs (p : Pt) (hp : p ∈ S) : c < eval p G :=
    (half_lt_self (hsg p1 hp1)).trans_le (hmin _ hp)
  obtain ⟨W,K,hK,hb,hw⟩ := cut_extension hr (smooth_field Z)
  have hw0 : ∀ p, ‖p‖ = R → W p = 0 := by
    intro p h
    rw [hw _ h.le]
    ext i
    simp [fieldOf,Z,A,M,Derivation.smul_apply,wall_zero hr h]
  choose x hx0 hx using fun p : S => runs_exists W hK hb p.val
  have hxw (p : S) : W (x p 0) ≠ 0 := by
    intro he
    rw [hx0,hw _ (hsr p).le] at he
    have h := congrFun he k
    rw [hzk] at h
    exact (hsg _ p.property).ne' h
  have hxR (p : S) (t : ℝ) : ‖x p t‖ ≤ R :=
    ((hx p).box hK (hxw p) (show ‖x p 0‖ < R by rw [hx0];exact hsr p) hw0 t).le
  have hxZ (p : S) : Runs (fieldOf Z) (x p) := by
    intro t
    rw [← hw _ (hxR p t)]
    exact hx p t
  have hxI (p : S) : ∀ t, OnCurve I (x p t) := by
    apply (hxZ p).stays (hxR p)
    · intro U hu
      change A * Y U ∈ I
      exact I.mul_mem_left _ (hi _ hu)
    rw [hx0]
    exact hs _ p.property
  have hxA (p : S) (t : ℝ) : eval (x p t) A ≠ 0 := by
    intro he
    apply Runs.ne_zero hK (hx p) (hxw p) t
    rw [hw _ (hxR p t)]
    ext i
    simp [fieldOf,Z,Derivation.smul_apply,he]
  have hxM (p : S) (t : ℝ) : eval (x p t) M ≠ 0 ∧ eval (x p t) L ≠ 0 := by
    have ha := hxA p t
    simp only [A,map_mul,map_pow] at ha
    exact ⟨fun h => ha (by simp [h]),right_ne_zero_of_mul ha⟩
  have hxG (p : S) (t : ℝ) : 0 < eval (x p t) G := by
    simp only [G,map_mul,map_pow]
    exact mul_pos (sq_pos_of_ne_zero (hxM p t).1) (sq_pos_of_ne_zero (hxM p t).2)
  have hdx (p : S) (t : ℝ) :
      HasDerivAt (fun u => x p u k) (eval (x p t) G) t := by
    rw [← hzk]
    exact hasDerivAt_pi.mp (hxZ p t) k
  have hin (p : S) : Function.Injective (x p) := by
    have hmo : StrictMono (fun t => x p t k) :=
      strictMono_of_deriv_pos (fun t => by rw [(hdx p t).deriv]; exact hxG p t)
    exact fun _ _ h => hmo.injective (congrFun h k)
  obtain ⟨m,r,hj,hcover⟩ := parametrize hK x hx0 hx hin
  let a : Arcs I Y m :=
    ⟨fun z => x (r z.1) z.2,hj,fun z => hxI (r z.1) z.2,A,
      fun z => hxA (r z.1) z.2,fun i => hxZ (r i)⟩
  have hreach (i : Fin m) : ∃ t, eval (a.x (i,t)) G = c := by
    apply reach_level (R := R) (f := fun t => x (r i) t k) hcp
    · change c < eval (x (r i) 0) G
      rw [hx0]
      exact hcs _ (r i).property
    · exact hdx (r i)
    · exact (smooth_eval G).continuous.comp (hx (r i)).cont
    intro t
    apply (le_abs_self _).trans
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ _).trans (hxR (r i) t)
  choose τ hτ using hreach
  refine ⟨m,?_,a,?_,fun z => (hxM (r z.1) z.2).2,?_⟩
  · have hnot : G - C c ∉ I := by
      intro h
      have hu := hs p1 hp1 _ h
      rw [map_sub,eval_C,sub_eq_zero] at hu
      exact (hcs p1 hp1).ne' hu
    have hd' : (G-C c).totalDegree ≤ d := by
      apply (totalDegree_sub _ _).trans (max_le _ (by simp))
      apply (totalDegree_mul _ _).trans
      have hdM : M.totalDegree ≤ 6+B.totalDegree :=
        (totalDegree_mul _ _).trans (Nat.add_le_add_right (wall_degree _) _)
      exact (Nat.add_le_add ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hdM))
        (totalDegree_pow _ _)).trans hd
    have hj' : Function.Injective (fun i => a.x (i,τ i)) :=
      fun _ _ h => congrArg Prod.fst (a.inj h)
    simpa using cut_along hc hnot hd' hj' Finset.univ (fun i _ =>
      ⟨a.stays _,by rw [map_sub,eval_C,hτ,sub_self]⟩)
  · intro z
    have h := (hxM (r z.1) z.2).1
    rw [show M = wall R * B from rfl,map_mul] at h
    exact right_ne_zero_of_mul h
  · intro p hp
    obtain ⟨i,t,h⟩ := hcover p hp
    exact ⟨(i,t),h⟩

end MaxwellCurve
end

/- ## Counting gaps between consecutive points -/

noncomputable section
namespace MaxwellCurve
open MvPolynomial Finset Module Set
open scoped BigOperators

def Limited {α : Type} (P : α → Prop) (b : ℕ) : Prop :=
  ∀ S : Finset α, (∀ z ∈ S, P z) → S.card ≤ b

theorem Limited.mono {α : Type} {P Q : α → Prop} {a b : ℕ}
    (hp : Limited P a) (h : ∀ z, Q z → P z) (hab : a ≤ b) : Limited Q b :=
  fun S hs => (hp S (fun z hz => h z (hs z hz))).trans hab

theorem Limited.union {α : Type} {P Q : α → Prop} {a b : ℕ}
    (hp : Limited P a) (hq : Limited Q b) : Limited (fun z => P z ∨ Q z) (a+b) := by
  classical
  intro S hs
  rw [← Finset.card_filter_add_card_filter_not P]
  exact Nat.add_le_add (hp _ (fun z hz => (Finset.mem_filter.mp hz).2))
    (hq _ (fun z hz => (hs z (Finset.mem_filter.mp hz).1).resolve_left (Finset.mem_filter.mp hz).2))

theorem Limited.none {α : Type} {P : α → Prop} (h : ∀ z, ¬ P z) (a : ℕ) : Limited P a := by
  intro S hs
  have he : S = ∅ := Finset.eq_empty_of_forall_notMem (fun z hz => h z (hs z hz))
  simp [he]

theorem count_gaps {m b : ℕ} {R : Lines m → Prop} (hr : Limited R b)
    (T : Finset (Lines m))
    (h : ∀ i s t, (i,s) ∈ T → (i,t) ∈ T → s < t → ∃ u ∈ Set.Ioo s t, R (i,u)) :
    T.card ≤ b + m := by
  classical
  let later (z w : Lines m) := w.1 = z.1 ∧ z.2 < w.2
  let more (z : Lines m) := ∃ w ∈ T, later z w
  let U := T.filter more
  let V := T.filter (fun z => ¬ more z)
  have hv : V.card ≤ m := by
    have hi : Function.Injective (fun z : V => z.val.1) := by
      intro z w he
      have hz := Finset.mem_filter.mp z.property
      have hw := Finset.mem_filter.mp w.property
      refine Subtype.ext (Prod.ext he (le_antisymm (le_of_not_gt ?_) (le_of_not_gt ?_)))
      · exact fun h' => hw.2 ⟨z.val,hz.1,he,h'⟩
      · exact fun h' => hz.2 ⟨w.val,hw.1,he.symm,h'⟩
    simpa using Fintype.card_le_of_injective _ hi
  have hu : ∀ z : U, ∃ u : ℝ, z.val.2 < u ∧ R (z.val.1,u) ∧
      ∀ w ∈ T, later z.val w → u < w.2 := by
    intro z
    obtain ⟨hz,w,hw,hw'⟩ := Finset.mem_filter.mp z.property
    have hne : (T.filter (later z.val)).Nonempty := ⟨w,Finset.mem_filter.mpr ⟨hw,hw'⟩⟩
    obtain ⟨v,hv,hmin⟩ := Finset.exists_min_image _ Prod.snd hne
    obtain ⟨hvt,hv1,hv2⟩ := Finset.mem_filter.mp hv
    have hvt' : (z.val.1,v.2) ∈ T := by rw [← hv1]; exact hvt
    obtain ⟨u,⟨h1,h2⟩,h3⟩ := h z.val.1 z.val.2 v.2 hz hvt' hv2
    exact ⟨u,h1,h3,fun w hw hl => h2.trans_le (hmin w (Finset.mem_filter.mpr ⟨hw,hl⟩))⟩
  choose u hu using hu
  let F (z : U) : Lines m := (z.val.1,u z)
  have hlt (z w : U) (he : z.val.1 = w.val.1) (hlt : z.val.2 < w.val.2) : u z < u w :=
    ((hu z).2.2 w.val (Finset.mem_filter.mp w.property).1 ⟨he.symm,hlt⟩).trans (hu w).1
  have hi : Function.Injective F := by
    intro z w he
    have he1 : z.val.1 = w.val.1 := (Prod.mk.inj he).1
    have he2 : u z = u w := (Prod.mk.inj he).2
    exact Subtype.ext (Prod.ext he1 (le_antisymm
      (le_of_not_gt (fun h => (hlt w z he1.symm h).ne he2.symm))
      (le_of_not_gt (fun h => (hlt z w he1 h).ne he2))))
  have hU : U.card ≤ b := by
    have h' := hr (Finset.univ.image F) (by
      intro z hz
      obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hz
      exact (hu y).2.1)
    simpa [Finset.card_image_of_injective _ hi] using h'
  rw [← Finset.card_filter_add_card_filter_not more]
  exact Nat.add_le_add hU hv

def ExitZero (f : ℝ → ℝ) (s : ℝ) : Prop :=
  f s = 0 ∧ ∀ t, s < t → ∃ u ∈ Set.Ioo s t, f u ≠ 0

def Edge {m : ℕ} (f : Lines m → ℝ) (z : Lines m) : Prop :=
  ExitZero (fun t => f (z.1,t)) z.2

theorem edge_count {m a b : ℕ} {B : Lines m → Prop} {f g : Lines m → ℝ}
    (hb : Limited B b) (hg : Limited (Edge g) a)
    (h : ∀ i s t, Edge f (i,s) → Edge f (i,t) → s < t →
      (∀ v ∈ Set.Icc s t, ¬ B (i,v)) → ∃ u ∈ Set.Ioo s t, Edge g (i,u)) :
    Limited (Edge f) (b + (b+a+m)) := by
  classical
  intro S hs
  rw [← Finset.card_filter_add_card_filter_not B]
  apply Nat.add_le_add (hb _ (fun z hz => (Finset.mem_filter.mp hz).2))
  apply count_gaps (hb.union hg)
  intro i s t hs' ht' hst
  obtain ⟨hs1,hs2⟩ := Finset.mem_filter.mp hs'
  obtain ⟨ht1,ht2⟩ := Finset.mem_filter.mp ht'
  by_cases h' : ∀ v ∈ Set.Icc s t, ¬ B (i,v)
  · obtain ⟨u,hu,hg⟩ := h _ _ _ (hs _ hs1) (hs _ ht1) hst h'
    exact ⟨u,hu,Or.inr hg⟩
  push Not at h'
  obtain ⟨u,hu,h'⟩ := h'
  have h1 : s ≠ u := by rintro rfl; exact hs2 h'
  have h2 : u ≠ t := by rintro rfl; exact ht2 h'
  exact ⟨u,⟨lt_of_le_of_ne hu.1 h1,lt_of_le_of_ne hu.2 h2⟩,Or.inl h'⟩

end MaxwellCurve
end

/- ## Rolle estimates for zeros with nonzeros immediately to the right -/

noncomputable section
namespace MaxwellCurve
open MvPolynomial Finset Module Set
open scoped BigOperators

open Filter
open scoped Topology

theorem simple_exit {f : ℝ → ℝ} {t d : ℝ} (hf : f t = 0) (hd : HasDerivAt f d t)
    (hne : d ≠ 0) : ExitZero f t := by
  refine ⟨hf,?_⟩
  intro u hu
  have he : ∀ᶠ v in 𝓝[>] t, f v ≠ 0 :=
    (hd.eventually_ne hne).filter_mono (nhdsWithin_mono _ (fun _ h => ne_of_gt h))
  exact ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hu)).and he).exists

theorem exit_rolle {f g : ℝ → ℝ} {s t : ℝ} (hst : s < t)
    (hd : ∀ u ∈ Set.Icc s t, DifferentiableAt ℝ f u)
    (hg : ∀ u ∈ Set.Ioo s t, deriv f u = 0 ↔ g u = 0)
    (h1 : f s = 0) (h2 : f t = 0) (h3 : ∃ u ∈ Set.Ioo s t, f u ≠ 0) :
    ∃ u ∈ Set.Ioo s t, ExitZero g u := by
  obtain ⟨a,ha,ha'⟩ := h3
  have hc : ContinuousOn f (Set.Icc s t) :=
    fun u hu => (hd u hu).continuousAt.continuousWithinAt
  have hc' : ContinuousOn (f^2) (Set.Icc s t) := hc.pow 2
  obtain ⟨b,hb,hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hst.le) hc'
  let U := {u ∈ Set.Icc s t | (f^2) u = (f^2) b}
  have hu : IsCompact U := by
    have hcl : IsClosed U := hc'.preimage_isClosed_of_isClosed isClosed_Icc
      (isClosed_singleton (x := (f^2) b))
    exact isCompact_Icc.of_isClosed_subset hcl (fun _ h => h.1)
  obtain ⟨v,hv,hlast⟩ := hu.exists_isMaxOn (show U.Nonempty from ⟨b,hb,rfl⟩)
    (continuousOn_id : ContinuousOn id U)
  have hp : 0 < (f^2) v := by
    rw [hv.2]
    exact lt_of_lt_of_le (sq_pos_of_ne_zero ha') (hmax (Set.Ioo_subset_Icc_self ha))
  have hvn : f v ≠ 0 := by
    intro he
    simp [he] at hp
  have hs : s < v := lt_of_le_of_ne hv.1.1 (fun h => hvn (h ▸ h1))
  have ht : v < t := lt_of_le_of_ne hv.1.2 (fun h => hvn (h.symm ▸ h2))
  refine ⟨v,⟨hs,ht⟩, (hg v ⟨hs,ht⟩).mp ?_,?_⟩
  · have hmax' : IsMaxOn (f^2) (Set.Icc s t) v := by
      intro z hz
      rw [hv.2]
      exact hmax hz
    have he := (hmax'.isLocalMax (Icc_mem_nhds hs ht)).deriv_eq_zero
    rw [((hd v hv.1).hasDerivAt.pow 2).deriv] at he
    exact (mul_eq_zero.mp he).resolve_left (by norm_num;exact hvn)
  intro w hw
  obtain ⟨y,hy,hy'⟩ := exists_between (lt_min ht hw)
  have hyt : y < t := hy'.trans_le (min_le_left _ _)
  have hyw : y < w := hy'.trans_le (min_le_right _ _)
  have hne : f y ≠ f v := by
    intro he
    have hym : y ∈ U := ⟨⟨(hs.trans hy).le,hyt.le⟩,by
      rw [Pi.pow_apply,he,← Pi.pow_apply,hv.2]⟩
    exact hy.not_ge (hlast hym)
  obtain ⟨u,hu',he⟩ := exists_deriv_eq_slope f hy
    (hc.mono (Set.Icc_subset_Icc hs.le hyt.le))
    (fun z hz => (hd z ⟨(hs.trans hz.1).le,(hz.2.trans hyt).le⟩).differentiableWithinAt)
  refine ⟨u,⟨hu'.1,hu'.2.trans hyw⟩,?_⟩
  rw [Ne,← hg _ ⟨hs.trans hu'.1,hu'.2.trans hyt⟩,he]
  exact div_ne_zero (sub_ne_zero.mpr hne) (sub_ne_zero.mpr hy.ne')

theorem quotient_count {m a b : ℕ} {B : Lines m → Prop} {f g w : Lines m → ℝ}
    (hb : Limited B b) (hg : Limited (Edge g) a)
    (hw : ∀ z, ¬ B z → w z ≠ 0)
    (hd : ∀ i t, ¬ B (i,t) →
      DifferentiableAt ℝ (fun u => f (i,u) / w (i,u)) t ∧
        (deriv (fun u => f (i,u) / w (i,u)) t = 0 ↔ g (i,t) = 0)) :
    Limited (Edge f) (b+(b+a+m)) := by
  apply edge_count hb hg
  intro i s t hs ht hst hb'
  apply exit_rolle (f := fun u => f (i,u)/w (i,u)) (g := fun u => g (i,u)) hst
  · exact fun u hu => (hd i u (hb' u hu)).1
  · exact fun u hu => (hd i u (hb' u (Set.Ioo_subset_Icc_self hu))).2
  · exact (congrArg (· / w (i,s)) hs.1).trans (zero_div _)
  · exact (congrArg (· / w (i,t)) ht.1).trans (zero_div _)
  obtain ⟨u,hu,he⟩ := hs.2 t hst
  exact ⟨u,hu,div_ne_zero he (hw _ (hb' _ (Set.Ioo_subset_Icc_self hu)))⟩

end MaxwellCurve
end

/- ## Jets and determinants -/

noncomputable section
namespace MaxwellCurve
open MvPolynomial Finset Module Set
open scoped BigOperators

open Matrix
open scoped Matrix

abbrev Jet (m : ℕ) := ℕ → Lines m → ℝ

def SeqDiff {m : ℕ} (w : Lines m → ℝ) (f : Jet m) : Prop :=
  ∀ (j : ℕ) (i : Fin m) (t : ℝ),
    HasDerivAt (fun u => f j (i,u)) (w (i,t) * f (j+1) (i,t)) t

def appendCol {k m : ℕ} (F : Fin k → Jet m) (g : Jet m) : Fin (k+1) → Jet m :=
  Fin.snoc F g

@[simp] theorem append_cast {k m : ℕ} (F : Fin k → Jet m) (g : Jet m) (j : Fin k) :
    appendCol F g j.castSucc = F j := by simp [appendCol]

@[simp] theorem append_last {k m : ℕ} (F : Fin k → Jet m) (g : Jet m) :
    appendCol F g (Fin.last k) = g := by simp [appendCol]

def wm {m k : ℕ} (F : Fin k → Jet m) (z : Lines m) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of (fun i j => F j i.val z)

def wr {m k : ℕ} (F : Fin k → Jet m) (z : Lines m) : ℝ := (wm F z).det

def column {m : ℕ} (g : Jet m) (z : Lines m) (k : ℕ) : Fin k → ℝ :=
  fun i => g i.val z

theorem wr_last {m k : ℕ} (F : Fin k → Jet m) (g : Jet m) (z : Lines m)
    (A : Matrix (Fin (k+1)) (Fin (k+1)) ℝ)
    (ha : ∀ i j, A i (Fin.castSucc j) = F j i.val z) :
    wr (appendCol F g) z = A.cramer (column g z (k+1)) (Fin.last k) := by
  rw [cramer_apply,wr]
  congr 1
  ext i j
  induction j using Fin.lastCases with
  | last => simp [wm,column]
  | cast j => simp [wm,ha]

theorem wr_sum {m k n : ℕ} (F : Fin k → Jet m) (g : Fin n → Jet m) (z : Lines m) :
    wr (appendCol F (∑ j, g j)) z = ∑ j, wr (appendCol F (g j)) z := by
  let A := wm (appendCol F 0) z
  have ha : ∀ i j, A i (Fin.castSucc j) = F j i.val z := by simp [A,wm]
  have hs : column (∑ j, g j) z (k+1) = ∑ j, column (g j) z (k+1) := by
    ext i
    simp only [column,Finset.sum_apply]
  simp_rw [fun p => wr_last F p z A ha]
  rw [hs,map_sum,Finset.sum_apply]

theorem square_inj {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ} (h : A.det ≠ 0)
    {v : Fin k → ℝ} (hv : ∀ i, ∑ j, A i j * v j = 0) : ∀ j, v j = 0 := by
  have hh := Matrix.mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr h))
  have he : A *ᵥ v = 0 := funext hv
  exact fun j => congrFun (hh (he.trans (Matrix.mulVec_zero A).symm)) j

theorem wr_border {m k : ℕ} {F : Fin k → Jet m} {g : Jet m} {z : Lines m}
    (h : wr F z ≠ 0) {u : Fin k → ℝ}
    (hu : ∀ i : Fin k, ∑ j, F j i.val z * u j = g i.val z) :
    wr (appendCol F g) z = 0 ↔ ∑ j, F j k z * u j = g k z := by
  classical
  rw [wr,← Matrix.exists_mulVec_eq_zero_iff]
  let A := wm (appendCol F g) z
  have hrow (v : Fin (k+1) → ℝ) (i : Fin (k+1)) :
      (A *ᵥ v) i = (∑ j, F j i.val z * v j.castSucc) + g i.val z * v (Fin.last k) := by
    rw [Matrix.mulVec,dotProduct,Fin.sum_univ_castSucc]
    simp only [A,wm,Matrix.of_apply,append_cast,append_last]
  constructor
  · rintro ⟨v,hv,hv0⟩
    have he (i : Fin (k+1)) :
        (∑ j, F j i.val z * v j.castSucc) + g i.val z * v (Fin.last k) = 0 :=
      (hrow v i).symm.trans (congrFun hv0 i)
    let w (j : Fin k) := v j.castSucc + u j * v (Fin.last k)
    have hw : ∀ j, w j = 0 := by
      apply square_inj (A := wm F z) h
      intro i
      simp only [w,wm,Matrix.of_apply,mul_add,Finset.sum_add_distrib,
        ← mul_assoc,← Finset.sum_mul,hu]
      exact he i.castSucc
    have hvl : v (Fin.last k) ≠ 0 := by
      intro he'
      apply hv
      ext j
      induction j using Fin.lastCases with
      | last => exact he'
      | cast j => simpa [w,he'] using hw j
    have hw' (j : Fin k) : v j.castSucc = -(u j * v (Fin.last k)) :=
      eq_neg_of_add_eq_zero_left (hw j)
    have hl := he (Fin.last k)
    simp only [Fin.val_last,hw',mul_neg,Finset.sum_neg_distrib,
      ← mul_assoc,← Finset.sum_mul] at hl
    apply mul_right_cancel₀ hvl
    linarith
  · intro he
    let v : Fin (k+1) → ℝ := Fin.snoc u (-1)
    refine ⟨v,?_,?_⟩
    · intro hz
      have hh := congrFun hz (Fin.last k)
      simp [v] at hh
    ext i
    rw [hrow]
    simp only [v,Fin.snoc_castSucc,Fin.snoc_last,mul_neg,mul_one,Pi.zero_apply]
    induction i using Fin.lastCases with
    | last => simp [he]
    | cast j => simp [hu]

end MaxwellCurve
end

/- ## Derivatives of the Cramer coefficients -/

noncomputable section
namespace MaxwellCurve
open MvPolynomial Finset Module Set
open scoped BigOperators

open Filter Matrix
open scoped Topology

theorem det_diff {k : ℕ} {A : ℝ → Matrix (Fin k) (Fin k) ℝ} {t : ℝ}
    (h : ∀ i j, DifferentiableAt ℝ (fun u => A u i j) t) :
    DifferentiableAt ℝ (fun u => (A u).det) t := by
  simp only [Matrix.det_apply']
  refine DifferentiableAt.fun_sum ?_
  intro σ _
  apply DifferentiableAt.const_mul
  suffices hp : ∀ S : Finset (Fin k),
      DifferentiableAt ℝ (fun u => ∏ i ∈ S, A u (σ i) i) t from hp _
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h _ _).mul ih

def coeffs {m k : ℕ} (F : Fin k → Jet m) (g : Jet m) (i : Fin m) (j : Fin k) (t : ℝ) : ℝ :=
  (wm F (i,t)).cramer (column g (i,t) k) j / wr F (i,t)

theorem coeffs_solve {m k : ℕ} {F : Fin k → Jet m} {g : Jet m} {i : Fin m} {t : ℝ}
    (h : wr F (i,t) ≠ 0) (r : Fin k) :
    ∑ j, F j r.val (i,t) * coeffs F g i j t = g r.val (i,t) := by
  simp only [coeffs,← mul_div_assoc,← Finset.sum_div]
  have he := congrFun (Matrix.mulVec_cramer (wm F (i,t)) (column g (i,t) k)) r
  rw [div_eq_iff h,mul_comm (g _ _)]
  exact he

theorem wr_diff {m k : ℕ} {F : Fin k → Jet m} {w : Lines m → ℝ}
    (hf : ∀ j, SeqDiff w (F j)) (i : Fin m) (t : ℝ) :
    DifferentiableAt ℝ (fun u => wr F (i,u)) t := by
  exact det_diff (A := fun u => wm F (i,u)) (fun a b => (hf b a.val i t).differentiableAt)

theorem coeffs_diff {m k : ℕ} {F : Fin k → Jet m} {g : Jet m} {w : Lines m → ℝ}
    (hf : ∀ j, SeqDiff w (F j)) (hg : SeqDiff w g) {i : Fin m} {t : ℝ}
    (h : wr F (i,t) ≠ 0) (j : Fin k) : DifferentiableAt ℝ (coeffs F g i j) t := by
  unfold coeffs
  apply DifferentiableAt.div _ (wr_diff hf i t) h
  simp only [Matrix.cramer_apply]
  apply det_diff
  intro r s
  by_cases he : s = j
  · subst s
    simp only [Matrix.updateCol_self]
    exact (hg r.val i t).differentiableAt
  · simp only [Matrix.updateCol_ne he]
    exact (hf s r.val i t).differentiableAt

theorem coeffs_deriv {m k : ℕ} {F : Fin k → Jet m} {g : Jet m} {w : Lines m → ℝ}
    (hf : ∀ j, SeqDiff w (F j)) (hg : SeqDiff w g) {i : Fin m} {t : ℝ}
    (h : wr F (i,t) ≠ 0) (r : Fin k) :
    (∑ j, F j r.val (i,t) * deriv (coeffs F g i j) t) =
      w (i,t) * (g (r.val+1) (i,t) - ∑ j, F j (r.val+1) (i,t) * coeffs F g i j t) := by
  have he : (fun u => ∑ j, F j r.val (i,u) * coeffs F g i j u) =ᶠ[𝓝 t]
      fun u => g r.val (i,u) := by
    filter_upwards [(wr_diff hf i t).continuousAt.eventually_ne h] with u hu
    exact coeffs_solve hu r
  have hsum : HasDerivAt (fun u => ∑ j, F j r.val (i,u) * coeffs F g i j u)
      (∑ j, (w (i,t) * F j (r.val+1) (i,t) * coeffs F g i j t +
        F j r.val (i,t) * deriv (coeffs F g i j) t)) t :=
    HasDerivAt.fun_sum (fun j _ => (hf j _ i t).mul (coeffs_diff hf hg h j).hasDerivAt)
  have ht := hsum.unique ((hg r.val i t).congr_of_eventuallyEq he)
  simp only [Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum] at ht
  rw [mul_sub]
  exact eq_sub_of_add_eq' ht

theorem coeffs_zero {m k : ℕ} {F : Fin k → Jet m} {g : Jet m} {w : Lines m → ℝ}
    (hf : ∀ j, SeqDiff w (F j)) (hg : SeqDiff w g) {i : Fin m} {t : ℝ}
    (h : wr F (i,t) ≠ 0) (hw : w (i,t) ≠ 0) (hk : 0 < k) :
    (∀ j, deriv (coeffs F g i j) t = 0) ↔ wr (appendCol F g) (i,t) = 0 := by
  rw [wr_border h (u := fun j => coeffs F g i j t) (coeffs_solve h)]
  constructor
  · intro he
    cases k with
    | zero => omega
    | succ k =>
      have hr := coeffs_deriv hf hg h (Fin.last k)
      simp only [he,mul_zero,Finset.sum_const_zero,Fin.val_last] at hr
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hr.symm).resolve_left hw)).symm
  intro he
  apply square_inj (A := wm F (i,t)) h
  intro r
  rw [show (∑ j, wm F (i,t) r j * deriv (coeffs F g i j) t) =
      (∑ j, F j r.val (i,t) * deriv (coeffs F g i j) t) from rfl,
      coeffs_deriv hf hg h r]
  by_cases hr : r.val + 1 = k
  · rw [hr,he,sub_self,mul_zero]
  have hr' : r.val + 1 < k := by omega
  have hs := coeffs_solve (g := g) h ⟨r.val+1,hr'⟩
  simp only [hs,sub_self,mul_zero]

end MaxwellCurve
end

/- ## Extending a family of columns -/

noncomputable section
namespace MaxwellCurve
open MvPolynomial Finset Module Set
open scoped BigOperators

open Matrix

theorem wr_step {m k : ℕ} {F : Fin k → Jet m} {f g : Jet m} {w : Lines m → ℝ}
    (hF : ∀ j, SeqDiff w (F j)) (hf : SeqDiff w f) (hg : SeqDiff w g) {i : Fin m} {t : ℝ}
    (h : wr F (i,t) ≠ 0) (h' : wr (appendCol F f) (i,t) ≠ 0) (hw : w (i,t) ≠ 0) :
    DifferentiableAt ℝ (fun u => wr (appendCol F g) (i,u) / wr (appendCol F f) (i,u)) t ∧
    (deriv (fun u => wr (appendCol F g) (i,u) / wr (appendCol F f) (i,u)) t = 0 ↔
      wr (appendCol (appendCol F f) g) (i,t) = 0) := by
  let G := appendCol F f
  have hd : ∀ j, SeqDiff w (G j) := by
    intro j
    induction j using Fin.lastCases with
    | last => simpa [G] using hf
    | cast j => simpa [G] using hF j
  have he : (fun u => wr (appendCol F g) (i,u) / wr (appendCol F f) (i,u)) =
      coeffs G g i (Fin.last k) := by
    funext u
    rw [wr_last F g (i,u) (wm G (i,u)) (by simp [wm,G])]
    rfl
  rw [he]
  refine ⟨coeffs_diff hd hg h' _,?_⟩
  rw [← coeffs_zero hd hg h' hw (Nat.succ_pos _)]
  constructor
  · intro hlast
    let d (j : Fin (k+1)) := deriv (coeffs G g i j) t
    have hd0 : d (Fin.last k) = 0 := hlast
    have hlin : ∀ r : Fin k, ∑ j, wm F (i,t) r j * d j.castSucc = 0 := by
      intro r
      have hd' := coeffs_deriv hd hg h' r.castSucc
      have hs := coeffs_solve (g := g) h' r.succ
      change ∑ j, G j (r.val+1) (i,t) * coeffs G g i j t = g (r.val+1) (i,t) at hs
      change (∑ j, G j r.val (i,t) * d j) =
        w (i,t) * (g (r.val+1) (i,t) - ∑ j, G j (r.val+1) (i,t) * coeffs G g i j t) at hd'
      rw [hs,sub_self,mul_zero,Fin.sum_univ_castSucc,hd0,mul_zero,add_zero] at hd'
      simpa only [G,append_cast,wm,Matrix.of_apply] using hd'
    have hd1 := square_inj (A := wm F (i,t)) h (v := fun j => d j.castSucc) hlin
    intro j
    induction j using Fin.lastCases with
    | last => exact hlast
    | cast j => exact hd1 j
  exact fun h => h _

theorem wr_count_step {m k a b : ℕ} {F : Fin k → Jet m} {f g : Jet m} {w : Lines m → ℝ}
    (hF : ∀ j, SeqDiff w (F j)) (hf : SeqDiff w f) (hg : SeqDiff w g)
    (hw : ∀ z, w z ≠ 0) (h0 : Limited (fun z => wr F z = 0) b)
    (h1 : Limited (fun z => wr (appendCol F f) z = 0) b)
    (ha : Limited (Edge (wr (appendCol (appendCol F f) g))) a) (hm : m ≤ b) :
    Limited (Edge (wr (appendCol F g))) (a+5*b) := by
  have h2 := h0.union h1
  have hq := quotient_count (f := wr (appendCol F g)) (w := wr (appendCol F f)) h2 ha
    (fun _ h => fun e => h (Or.inr e))
    (fun i t h => wr_step hF hf hg (fun e => h (Or.inl e)) (fun e => h (Or.inr e)) (hw (i,t)))
  exact hq.mono (fun _ h => h) (by omega)

theorem seq_sum {m n : ℕ} {w : Lines m → ℝ} {G : Fin n → Jet m}
    (hd : ∀ j, SeqDiff w (G j)) : SeqDiff w (∑ j, G j) := by
  intro r i t
  simp only [Finset.sum_apply,Finset.mul_sum]
  exact HasDerivAt.fun_sum (fun j _ => hd j r i t)

theorem wr_size {m n k : ℕ} {G : Fin n → Jet m} {F : Fin k → Jet m}
    (h : ∀ j, ∃ a, F j = G a) {z : Lines m} (hz : wr F z ≠ 0) : k ≤ n := by
  choose a ha using h
  have hi : Function.Injective a := by
    intro j l he
    by_contra hne
    exact hz (Matrix.det_zero_of_column_eq (M := wm F z) hne
      (by simp [wm,ha j,ha l,he]))
  simpa using Fintype.card_le_of_injective _ hi

end MaxwellCurve
end

/- ## Zero bound for sums of functions -/

noncomputable section
namespace MaxwellCurve
open MvPolynomial Finset Module Set
open scoped BigOperators

theorem wr_count_aux {m n b : ℕ} {G : Fin n → Jet m} {w : Lines m → ℝ}
    (hm : m ≤ b) (hw : ∀ z, w z ≠ 0) (hG : ∀ j, SeqDiff w (G j))
    (hb : ∀ k ≤ n, ∀ a : Fin k → Fin n, (∃ z, wr (G ∘ a) z ≠ 0) →
      Limited (fun z => wr (G ∘ a) z = 0) b)
    (r : ℕ) {k : ℕ} (F : Fin k → Jet m) (hk : n ≤ k+r)
    (hF : ∀ j, ∃ i, F j = G i) (h0 : Limited (fun z => wr F z = 0) b) :
    Limited (Edge (wr (appendCol F (∑ j, G j)))) (r*(5*b)) := by
  induction r generalizing k
  all_goals
    by_cases hn : ∃ z, wr (appendCol F (∑ j, G j)) z ≠ 0
    case neg =>
      push Not at hn
      apply Limited.none
      rintro ⟨i,t⟩ hz
      obtain ⟨u,_,hu⟩ := hz.2 (t+1) (by linarith)
      exact hu (hn (i,u))
    obtain ⟨z,hz⟩ := hn
    rw [wr_sum] at hz
    obtain ⟨a,ha_mem,ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
    let E := appendCol F (G a)
    have hE : ∀ j, ∃ i, E j = G i := by
      intro j
      induction j using Fin.lastCases with
      | last => exact ⟨a,append_last _ _⟩
      | cast j => simpa [E] using hF j
    have hle := wr_size hE (z := z) ha
    try omega
  rename_i r ih
  have he : Limited (fun z => wr E z = 0) b := by
    choose c hc using hE
    have h' : E = G ∘ c := funext hc
    rw [h']
    exact hb _ hle c ⟨z,h' ▸ (show wr E z ≠ 0 from ha)⟩
  have hstep := ih E (by omega) hE he
  have hd : ∀ j, SeqDiff w (F j) := by
    intro j
    obtain ⟨v,hv⟩ := hF j
    rw [hv]
    exact hG v
  rw [Nat.succ_mul]
  exact wr_count_step hd (hG a) (seq_sum hG) hw h0 he hstep hm

theorem wr_count {m n b : ℕ} {G : Fin n → Jet m} {w : Lines m → ℝ}
    (hm : m ≤ b) (hw : ∀ z, w z ≠ 0) (hG : ∀ j, SeqDiff w (G j))
    (hb : ∀ k ≤ n, ∀ a : Fin k → Fin n, (∃ z, wr (G ∘ a) z ≠ 0) →
      Limited (fun z => wr (G ∘ a) z = 0) b) :
    Limited (Edge (fun z => ∑ j, G j 0 z)) (n*(5*b)) := by
  let F : Fin 0 → Jet m := Fin.elim0
  have he : wr (appendCol F (∑ j, G j)) = (fun z => ∑ j, G j 0 z) := by
    funext z
    rw [wr,Matrix.det_fin_one]
    change appendCol F (∑ j, G j) (Fin.last 0) 0 z = _
    simp only [append_last,Finset.sum_apply]
  rw [← he]
  exact wr_count_aux hm hw hG hb n F (by omega) (fun j => Fin.elim0 j)
    (Limited.none (by simp [wr,Matrix.det_isEmpty]) _)

end MaxwellCurve
end

/- ## Iterated derivatives of individual terms -/

noncomputable section
namespace MaxwellCurve
open MvPolynomial Finset Module Set
open scoped BigOperators

def exponent (j : ℕ) : ℝ := -(3/2) - j

def numerator (Y : VecDer) (h r : Pol) : ℕ → Pol
  | 0 => h
  | j+1 => r * Y (numerator Y h r j) + C (exponent j) * Y r * numerator Y h r j

theorem numerator_degree {D : ℕ} {Y : VecDer}
    (hd : ∀ U : Pol, (Y U).totalDegree ≤ 201*D + U.totalDegree)
    {h r : Pol} (hh : h.totalDegree ≤ 1) (hr : r.totalDegree ≤ 2) (j : ℕ) :
    (numerator Y h r j).totalDegree ≤ 1 + j * (201*D+2) := by
  induction j with
  | zero => simpa [numerator] using hh
  | succ j ih =>
    rw [numerator,Nat.succ_mul]
    apply (totalDegree_add _ _).trans
    apply max_le
    · apply (totalDegree_mul _ _).trans
      have := hd (numerator Y h r j)
      omega
    · apply (totalDegree_mul _ _).trans
      have h' := totalDegree_mul (C (exponent j)) (Y r)
      rw [totalDegree_C] at h'
      have := hd r
      omega

variable {I : Ideal Pol} {Y : VecDer} {m : ℕ}

def jetTerm (a : Arcs I Y m) (h r : Pol) : Jet m :=
  fun j z => eval (a.x z) (numerator Y h r j) * eval (a.x z) r ^ exponent j

theorem jet_diff (a : Arcs I Y m) (h r : Pol) (hr : ∀ z, 0 < eval (a.x z) r) :
    SeqDiff (fun z => eval (a.x z) a.scale) (jetTerm a h r) := by
  intro j i t
  have hd := (a.diff (numerator Y h r j) i t).mul
    ((a.diff r i t).rpow_const (p := exponent j) (.inl (hr (i,t)).ne'))
  unfold jetTerm
  convert! hd using 1
  have he : exponent (j+1) = exponent j - 1 := by
    unfold exponent
    push_cast
    ring
  simp only [numerator, map_add,map_mul,eval_C,he, Real.rpow_sub_one (hr (i,t)).ne']
  field_simp [(hr (i,t)).ne']

end MaxwellCurve
end

/- ## Clearing the Wronskian denominators -/

noncomputable section
namespace MaxwellCurve
open MvPolynomial Finset Module Set
open scoped BigOperators

theorem det_degree {k d : ℕ} (A : Matrix (Fin k) (Fin k) Pol)
    (ha : ∀ i j, (A i j).totalDegree ≤ d) : A.det.totalDegree ≤ k * d := by
  rw [Matrix.det_apply']
  refine totalDegree_finsetSum_le ?_
  intro σ _
  apply (totalDegree_mul _ _).trans
  have hz (u : ℤˣ) : (↑(↑u : ℤ) : Pol).totalDegree = 0 := by
    rw [← map_intCast (C : ℝ →+* Pol), totalDegree_C]
  rw [hz,zero_add]
  apply (totalDegree_finsetProd _ _).trans
  simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k)))
    (fun i _ => ha (σ i) i)

variable {I : Ideal Pol} {Y : VecDer} {m k D : ℕ}

def cleared (Y : VecDer) (h r : Fin k → Pol) : Matrix (Fin k) (Fin k) Pol :=
  Matrix.of fun i j => numerator Y (h j) (r j) i.val * (r j) ^ (k - i.val)

theorem cleared_degree (hD : 0 < D)
    (hd : ∀ U : Pol, (Y U).totalDegree ≤ 201*D + U.totalDegree)
    {h r : Fin k → Pol} (hh : ∀ j, (h j).totalDegree ≤ 1) (hr : ∀ j, (r j).totalDegree ≤ 2) :
    (cleared Y h r).det.totalDegree ≤ 210*k^2*D := by
  have he : 210*k^2*D = k * (210*k*D) := by ring
  rw [he]
  apply det_degree
  intro i j
  simp only [cleared,Matrix.of_apply]
  apply (totalDegree_mul _ _).trans
  have h1 := (numerator_degree hd (hh j) (hr j) i.val).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right (201*D+2) i.isLt.le) _)
  have h2 := (totalDegree_pow (r j) (k - i.val)).trans
    (Nat.mul_le_mul (Nat.sub_le k i.val) (hr j))
  apply (Nat.add_le_add h1 h2).trans
  have hk : 0 < k := Nat.zero_lt_of_lt i.isLt
  nlinarith

theorem cleared_iff (a : Arcs I Y m) (z : Lines m) (h r : Fin k → Pol)
    (hr : ∀ j, 0 < eval (a.x z) (r j)) :
    eval (a.x z) (cleared Y h r).det = 0 ↔
    wr (fun j => jetTerm a (h j) (r j)) z = 0 := by
  let v : Fin k → ℝ := fun j => eval (a.x z) (r j) ^ (-exponent k)
  let M := wm (fun j => jetTerm a (h j) (r j)) z
  have he : (eval (a.x z)).mapMatrix (cleared Y h r) =
      Matrix.of (fun i j => v j * M i j) := by
    ext i j
    change eval (a.x z) (numerator Y (h j) (r j) i.val * r j ^ (k-i.val)) =
      v j * jetTerm a (h j) (r j) i.val z
    rw [map_mul,map_pow]
    unfold jetTerm v
    have he' : (↑(k - i.val) : ℝ) = -exponent k + exponent i.val := by
      rw [Nat.cast_sub i.isLt.le]
      unfold exponent
      ring
    rw [← Real.rpow_natCast,he',Real.rpow_add (hr j)]
    ring
  have hv : (∏ j, v j) ≠ 0 := Finset.prod_ne_zero_iff.mpr
    (fun j _ => (Real.rpow_pos_of_pos (hr j) _).ne')
  rw [RingHom.map_det,he,Matrix.det_mul_row,mul_eq_zero,or_iff_right hv]
  rfl

end MaxwellCurve
end

/- ## Counting by polynomial sections -/

noncomputable section
namespace MaxwellCurve
open MvPolynomial Finset Module Set
open scoped BigOperators

theorem jet_count {I : Ideal Pol} {Y : VecDer} {m n b D d : ℕ}
    (a : Arcs I Y m) (hm : m ≤ b) (hD : 0 < D)
    (hd : ∀ U : Pol, (Y U).totalDegree ≤ 201*D + U.totalDegree)
    (hc : CutsBound I d b) (hn : 210*n^2*D ≤ d)
    {h r : Fin n → Pol} (hh : ∀ j, (h j).totalDegree ≤ 1) (hr : ∀ j, (r j).totalDegree ≤ 2)
    (hp : ∀ j z, 0 < eval (a.x z) (r j)) :
    Limited (Edge (fun z => ∑ j, jetTerm a (h j) (r j) 0 z)) (n*(5*b)) := by
  apply wr_count (G := fun j => jetTerm a (h j) (r j)) hm a.regular
    (fun j => jet_diff a _ _ (hp j))
  rintro k hk f ⟨z,hz⟩
  let A := (cleared Y (h ∘ f) (r ∘ f)).det
  have H (u : Lines m) := cleared_iff a u (h ∘ f) (r ∘ f) (fun i => hp (f i) u)
  have hnot : A ∉ I := fun hi => hz ((H z).mp (a.stays _ A hi))
  have hdeg : A.totalDegree ≤ d :=
    (cleared_degree hD hd (h := h ∘ f) (r := r ∘ f) (fun i => hh (f i))
      (fun i => hr (f i))).trans
      ((Nat.mul_le_mul_right D (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk 2))).trans hn)
  exact fun S hs => cut_along hc hnot hdeg a.inj S
    (fun u hu => ⟨a.stays u,(H u).mpr (hs u hu)⟩)

end MaxwellCurve
end

/- ## Force and Hessian identities -/
section
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Arxiv.2607.27197.maxwell_conjecture.variants.polynomial_bound.R2.H2.R2.H2.lean (via LTS Wiki)
open scoped Gradient
open Set
namespace MaxwellProbability
abbrev PhysicalSpace := EuclideanSpace ℝ (Fin 3)
noncomputable def force {m : ℕ} (q : Fin m → ℝ) (a : Fin m → PhysicalSpace)
    (x : PhysicalSpace) : PhysicalSpace :=
  ∑ j, (q j / ‖x - a j‖ ^ 3) • (x - a j)

end MaxwellProbability

open Arxiv.«2607.27197» Filter Set InnerProductSpace
open scoped BigOperators ContDiff Gradient InnerProductSpace Topology

namespace MaxwellProbability

/-- The derivative of an individual summand of the potential. The proof
uses the distance calculation from the accepted R2.H2.R1.H1 proof. -/
private theorem chargeDerivative (q : ℝ) (a x : PhysicalSpace) (h : x ≠ a) :
    HasFDerivAt (fun y => q / dist y a)
      ((-q / dist x a ^ 3) • innerSL ℝ (x - a)) x := by
  have hr : dist x a ≠ 0 := dist_ne_zero.mpr h
  have hdist : HasFDerivAt (fun y => dist y a)
      ((dist x a)⁻¹ • innerSL ℝ (x-a)) x := by
    have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
    have hs : HasFDerivAt (fun y : PhysicalSpace => ‖y-a‖^2)
        (2 • innerSL ℝ (x-a)) x := by
      simpa using ((hasFDerivAt_id x).sub_const a).norm_sq
    convert! hs.sqrt (pow_ne_zero 2 hn) using 1
    · funext y
      simp [dist_eq_norm, Real.sqrt_sq (norm_nonneg _)]
    · simp only [dist_eq_norm, Real.sqrt_sq (norm_nonneg _), ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      congr 1
      field_simp
      norm_num
  convert! ((hasDerivAt_inv hr).comp_hasFDerivAt x hdist).const_mul q using 1
  rw [smul_smul, smul_smul]
  congr 1
  field_simp

theorem gradient_eq_neg_force {m : ℕ} (q : Fin m → ℝ) (a : Fin m → PhysicalSpace)
    {x : PhysicalSpace} (hx : x ∉ range a) : ∇ (potential q a) x = -force q a x := by
  have hout (i : Fin m) : x ≠ a i := fun h => hx ⟨i, h.symm⟩
  have hD : fderiv ℝ (potential q a) x =
      ∑ i, (-q i / dist x (a i)^3) • innerSL ℝ (x-a i) :=
    (HasFDerivAt.fun_sum (u := Finset.univ)
      (fun i _ => chargeDerivative (q i) (a i) x (hout i))).fderiv
  apply (toDual ℝ PhysicalSpace).injective
  rw [toDual_gradient]
  change fderiv ℝ (potential q a) x = innerSL ℝ (-force q a x)
  rw [hD, force, map_neg, map_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp [map_smul, dist_eq_norm, neg_div, neg_smul]

theorem mem_equilibria_iff_force_zero {m : ℕ} (q : Fin m → ℝ) (a : Fin m → PhysicalSpace)
    (x : PhysicalSpace) : x ∈ equilibria q a ↔ x ∉ range a ∧ force q a x = 0 := by
  change (x ∉ range a ∧ ∇ (potential q a) x = 0) ↔ _
  apply and_congr_right
  intro hx
  rw [gradient_eq_neg_force q a hx, neg_eq_zero]

private noncomputable def dualInverse : StrongDual ℝ PhysicalSpace →L[ℝ] PhysicalSpace :=
  (toDual ℝ PhysicalSpace).symm.toContinuousLinearEquiv.toContinuousLinearMap

private theorem hessian_via_gradient {V : PhysicalSpace → ℝ} {x : PhysicalSpace}
    (h : ContDiffAt ℝ 2 V x) (v w : PhysicalSpace) :
    iteratedFDeriv ℝ 2 V x ![v,w] = ⟪fderiv ℝ (∇ V) x v, w⟫_ℝ := by
  have hd : DifferentiableAt ℝ (fderiv ℝ V) x :=
    (h.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt one_ne_zero
  have hg := dualInverse.hasFDerivAt.comp x hd.hasFDerivAt
  rw [iteratedFDeriv_two_apply]
  change fderiv ℝ (fderiv ℝ V) x v w = _
  change _ = ⟪fderiv ℝ (dualInverse ∘ fderiv ℝ V) x v, w⟫_ℝ
  rw [hg.fderiv, ContinuousLinearMap.comp_apply]
  exact (toDual_symm_apply (𝕜 := ℝ)).symm

/-- Every equilibrium counted in the probabilistic statement is a regular
zero of the field. -/
theorem force_derivative_invertible_of_nondegenerate {m : ℕ} (q : Fin m → ℝ)
    (a : Fin m → PhysicalSpace) {x : PhysicalSpace}
    (hx : x ∈ nondegenerateEquilibria q a) : (fderiv ℝ (force q a) x).IsInvertible := by
  have hout : x ∉ range a := hx.1.1
  have hs : ContDiffAt ℝ 2 (potential q a) x := by
    apply ContDiffAt.sum
    intro i _
    have hxi : x - a i ≠ 0 := sub_ne_zero.mpr (fun h => hout ⟨i, h.symm⟩)
    simp_rw [dist_eq_norm]
    exact contDiffAt_const.div ((contDiffAt_id.sub contDiffAt_const).norm ℝ hxi)
      (norm_ne_zero_iff.mpr hxi)
  have heq : ∇ (potential q a) =ᶠ[𝓝 x] fun y => -force q a y := by
    have hnear := (finite_range a).isClosed.isOpen_compl.mem_nhds hout
    filter_upwards [hnear] with y hy
    exact gradient_eq_neg_force q a hy
  have hD : fderiv ℝ (∇ (potential q a)) x = -fderiv ℝ (force q a) x := by
    rw [heq.fderiv_eq, fderiv_fun_neg]
  let L := fderiv ℝ (force q a) x
  have hker : ∀ v, L v = 0 → v = 0 := by
    intro v hv
    by_contra hn
    obtain ⟨w, hw⟩ := hx.2 v hn
    rw [hessian_via_gradient hs, hD, neg_apply,
      show fderiv ℝ (force q a) x v = 0 from hv, neg_zero, inner_zero_left] at hw
    exact hw rfl
  have hi : Function.Injective L := (injective_iff_map_eq_zero L).mpr hker
  have hj : Function.Surjective L := LinearMap.surjective_of_injective (f := L.toLinearMap) hi
  exact ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr hj), rfl⟩

end MaxwellProbability
end

/- ## Applying the count to the three field coordinates -/

noncomputable section
namespace MaxwellCurve
open MvPolynomial Finset Module Set
open scoped BigOperators

open MaxwellProbability Arxiv.«2607.27197»

def liftPt : Pt ≃L[ℝ] E := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm

def proj (i : Fin 3) : E →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) i

def squareDist (u : E) : Pol := ∑ i : Fin 3, (X i - C (u i))^2

def linearTerm (v : ℝ) (u : E) (i : Fin 3) : Pol := C v * (X i - C (u i))

theorem squareDist_degree (u : E) : (squareDist u).totalDegree ≤ 2 := by
  apply totalDegree_finsetSum_le
  intro i _
  apply (totalDegree_pow _ _).trans
  apply (Nat.mul_le_mul_left _ (totalDegree_sub _ _)).trans
  simp

theorem linearTerm_degree (v : ℝ) (u : E) (i : Fin 3) :
    (linearTerm v u i).totalDegree ≤ 1 := by
  apply (totalDegree_mul _ _).trans
  apply (Nat.add_le_add_left (totalDegree_sub _ _) _).trans
  simp

theorem squareDist_eval (x : Pt) (u : E) :
    eval x (squareDist u) = ‖liftPt x - u‖^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [squareDist,map_sum,map_pow,map_sub,eval_C,eval_X,PiLp.sub_apply,
    Real.norm_eq_abs,sq_abs]
  rfl

variable {n m D d b : ℕ} {I : Ideal Pol} {Y : VecDer}

def poles (u : Fin n → E) : Pol := ∏ j, squareDist (u j)

theorem poles_degree (u : Fin n → E) : (poles u).totalDegree ≤ 2*n := by
  apply (totalDegree_finsetProd _ _).trans
  simpa [mul_comm] using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n)))
    (fun j _ => squareDist_degree (u j))

theorem poles_ne (u : Fin n → E) {x : Pt} (hx : liftPt x ∉ Set.range u) :
    eval x (poles u) ≠ 0 := by
  rw [poles,map_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  rw [squareDist_eval]
  exact pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (fun h => hx ⟨j,h.symm⟩)))

theorem squareDist_pos {u : Fin n → E} {x : Pt} (hx : eval x (poles u) ≠ 0) (j : Fin n) :
    0 < eval x (squareDist (u j)) := by
  rw [poles,map_prod] at hx
  have h := Finset.prod_ne_zero_iff.mp hx j (Finset.mem_univ _)
  exact lt_of_le_of_ne (by rw [squareDist_eval]; exact sq_nonneg _) (Ne.symm h)

theorem negPower (x : ℝ) (hx : 0 ≤ x) :
    (x ^ 2) ^ exponent 0 = (x^3)⁻¹ := by
  have he : exponent 0 = -((1/2 : ℝ) * (↑(3 : ℕ) : ℝ)) := by norm_num [exponent]
  rw [he,Real.rpow_neg (sq_nonneg x),Real.rpow_mul_natCast (sq_nonneg x),
    ← Real.sqrt_eq_rpow,Real.sqrt_sq hx]

theorem field_eq (a : Arcs I Y m) (q : Fin n → ℝ) (u : Fin n → E) (i : Fin 3) :
    (fun z => proj i (force q u (liftPt (a.x z)))) =
    (fun z => ∑ j, jetTerm a (linearTerm (q j) (u j) i) (squareDist (u j)) 0 z) := by
  funext z
  rw [force,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,map_sub,smul_eq_mul,jetTerm,numerator,squareDist_eval,negPower _ (norm_nonneg _)]
  simp only [linearTerm,map_mul,map_sub,eval_C,eval_X,div_eq_mul_inv]
  change q j * _ * (a.x z i - u j i) = _
  ring

theorem coordinate_count (a : Arcs I Y m) (hm : m ≤ b) (hD : 0 < D)
    (hd : ∀ U : Pol, (Y U).totalDegree ≤ 201*D + U.totalDegree)
    (hc : CutsBound I d b) (hn : 210*n^2*D ≤ d)
    (q : Fin n → ℝ) (u : Fin n → E) (hp : ∀ z, eval (a.x z) (poles u) ≠ 0) (i : Fin 3) :
    Limited (Edge (fun z => proj i (force q u (liftPt (a.x z))))) (n*(5*b)) := by
  rw [field_eq]
  exact jet_count a hm hD hd hc hn (fun j => linearTerm_degree (q j) (u j) i)
    (fun j => squareDist_degree (u j)) (fun j z => squareDist_pos (hp z) j)

theorem detects (a : Arcs I Y m) (k : Fin 3)
    (q : Fin n → ℝ) (u : Fin n → E) {z : Lines m} (hy : eval (a.x z) (Y (X k)) ≠ 0)
    (hx : liftPt (a.x z) ∈ nondegenerateEquilibria q u) :
    ∃ i : Fin 3, Edge (fun y => proj i (force q u (liftPt (a.x y)))) z := by
  obtain ⟨j,t⟩ := z
  let x := liftPt (a.x (j,t))
  let v := liftPt (fieldOf (a.scale • Y) (a.x (j,t)))
  have hv : v ≠ 0 := by
    intro h
    have h0 := congrArg (proj k) h
    rw [map_zero] at h0
    change eval (a.x (j,t)) ((a.scale • Y) (X k)) = 0 at h0
    rw [Derivation.smul_apply,smul_eq_mul,map_mul] at h0
    exact mul_ne_zero (a.regular _) hy h0
  have hder : HasDerivAt (fun s => liftPt (a.x (j,s))) v t :=
    liftPt.hasFDerivAt.comp_hasDerivAt t (a.runs j t)
  have hreg := force_derivative_invertible_of_nondegenerate q u hx
  have hv' : fderiv ℝ (force q u) x v ≠ 0 := by
    intro h
    exact hv (hreg.injective (h.trans (map_zero _).symm))
  have hdf : DifferentiableAt ℝ (force q u) x := by
    by_contra h
    rw [fderiv_zero_of_not_differentiableAt h] at hv'
    exact hv' rfl
  have hsome : ∃ i : Fin 3, proj i (fderiv ℝ (force q u) x v) ≠ 0 := by
    by_contra! h
    apply hv'
    ext i
    exact h i
  obtain ⟨i,hi⟩ := hsome
  have hz : force q u x = 0 := ((mem_equilibria_iff_force_zero q u x).mp hx.1).2
  have hfield : HasDerivAt (fun s => force q u (liftPt (a.x (j,s))))
      (fderiv ℝ (force q u) x v) t :=
    hdf.hasFDerivAt.comp_hasDerivAt (f := fun s => liftPt (a.x (j,s))) t hder
  have hi' : HasDerivAt (fun s => proj i (force q u (liftPt (a.x (j,s)))))
      (proj i (fderiv ℝ (force q u) x v)) t :=
    (proj i).hasFDerivAt.comp_hasDerivAt (f := fun s => force q u (liftPt (a.x (j,s)))) t hfield
  refine ⟨i,simple_exit ?_ hi' hi⟩
  change proj i (force q u x) = 0
  rw [hz,map_zero]

end MaxwellCurve
end

/- ## The complete intersection estimate -/

noncomputable section
namespace MaxwellCurve
open MvPolynomial Finset Module Set
open scoped BigOperators

open MaxwellProbability Arxiv.«2607.27197»

variable {n m D b : ℕ} {I : Ideal Pol} {Y : VecDer}

theorem points_on_arcs (a : Arcs I Y m) (hm : m ≤ b) (hD : 0 < D)
    (hd : ∀ U : Pol, (Y U).totalDegree ≤ 201*D + U.totalDegree)
    (hc : CutsBound I (420*n^2*D) b) (k : Fin 3)
    (q : Fin n → ℝ) (u : Fin n → E) (hp : ∀ z, eval (a.x z) (poles u) ≠ 0)
    (hy : ∀ z, eval (a.x z) (Y (X k)) ≠ 0)
    {S : Finset Pt} (hs : ∀ p ∈ S, liftPt p ∈ nondegenerateEquilibria q u)
    (ha : ∀ p ∈ S, ∃ z, a.x z = p) :
    S.card ≤ 15*n*b := by
  classical
  have hn : 210*n^2*D ≤ 420*n^2*D := by gcongr; norm_num
  have H := coordinate_count a hm hD hd hc hn q u hp
  have hs' : Limited (fun z => liftPt (a.x z) ∈ nondegenerateEquilibria q u) (15*n*b) := by
    apply ((H 0).union ((H 1).union (H 2))).mono
    · intro z hz
      obtain ⟨i,hi⟩ := detects a k q u (hy z) hz
      fin_cases i
      · exact .inl hi
      · exact .inr (.inl hi)
      · exact .inr (.inr hi)
    · exact le_of_eq (by ring)
  choose g hg using fun p : S => ha p p.property
  have hin : Function.Injective g := fun p p' h =>
    Subtype.ext ((hg p).symm.trans ((congrArg a.x h).trans (hg p')))
  have hcard := hs' (Finset.univ.image g) (by
    intro z hz
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hz
    rw [hg]
    exact hs _ p.property)
  simpa only [Finset.card_image_of_injective _ hin,Finset.card_univ,Fintype.card_coe] using hcard

theorem points_on_component (hn : 0 < n) (hD : 0 < D)
    (hc : CutsBound I (420*n^2*D) b) (k : Fin 3) (hk : Y (X k) ∉ I)
    (hi : ∀ U ∈ I, Y U ∈ I)
    (hd : ∀ U : Pol, (Y U).totalDegree ≤ 201*D + U.totalDegree)
    (q : Fin n → ℝ) (u : Fin n → E) {S : Finset Pt}
    (hs : ∀ p ∈ S, liftPt p ∈ nondegenerateEquilibria q u)
    (hsI : ∀ p ∈ S, OnCurve I p) :
    S.card ≤ 16*n*b := by
  classical
  let L := Y (X k)
  have hl : L.totalDegree ≤ 201*D + 1 := by simpa [L] using hd (X k)
  have h1 : D ≤ n^2*D := Nat.le_mul_of_pos_left _ (by positivity)
  have h2 : n ≤ n^2*D := (show n ≤ n^2 by nlinarith).trans (Nat.le_mul_of_pos_right _ hD)
  have H : 2*(6+(poles u).totalDegree) + 2*L.totalDegree ≤ 420*n^2*D := by
    rw [Nat.mul_assoc 420]
    have := poles_degree u
    omega
  let Bad (x : Pt) := eval x L = 0
  have hbad : (S.filter Bad).card ≤ b := by
    apply hc
    refine ⟨L,hk,?_,fun x hx =>
      ⟨hsI x (Finset.mem_filter.mp hx).1,(Finset.mem_filter.mp hx).2⟩⟩
    omega
  let W := S.filter (fun x => ¬ Bad x)
  have hw : W.card ≤ 15*n*b := by
    rcases W.eq_empty_or_nonempty with hw | hw
    · simp [hw]
    have hsub : W ⊆ S := Finset.filter_subset _ _
    obtain ⟨m,hm,a,hp,hy,ha⟩ := select_arcs hc hi k (poles u) H hw
      (fun x hx => hsI x (hsub hx)) (fun x hx => poles_ne u (hs x (hsub hx)).1.1)
      (fun x hx => (Finset.mem_filter.mp hx).2)
    exact points_on_arcs a hm hD hd hc k q u hp hy (fun x hx => hs x (hsub hx)) ha
  rw [← Finset.card_filter_add_card_filter_not Bad]
  apply (Nat.add_le_add hbad hw).trans
  calc
    b + 15*n*b ≤ n*b + 15*n*b := Nat.add_le_add_right (Nat.le_mul_of_pos_left b hn) _
    _ = _ := by ring

theorem count_intersection {P Q : Pol} (hp : P ≠ 0) (hPQ : IsRelPrime P Q)
    (hn : 0 < n) (q : Fin n → ℝ) (u : Fin n → E) {T : Finset E}
    (hs : ∀ x ∈ T, x ∈ nondegenerateEquilibria q u)
    (ht : ∀ x ∈ T, eval (fun j => x j) P = 0 ∧ eval (fun j => x j) Q = 0) :
    T.card ≤ 181872 * n^3 * (P.totalDegree+1)^2 * (Q.totalDegree+1)^2 := by
  classical
  let D := dimCost P Q
  have hD : 0 < D := by unfold D dimCost; positivity
  let S := T.image liftPt.symm
  have hs' (x : Pt) (hx : x ∈ S) : liftPt x ∈ nondegenerateEquilibria q u := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    rw [liftPt.apply_symm_apply]
    exact hs _ hp
  have ht' (x : Pt) (hx : x ∈ S) : eval x P = 0 ∧ eval x Q = 0 := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    exact ht _ hp
  have ho : T.card = S.card := (Finset.card_image_of_injective _ liftPt.symm.injective).symm
  rw [ho]
  apply (curve_count hp hPQ (420*n^2*D) (16*n) ht' ?_).trans
  · have h : 420*n^2*D+1 ≤ 421*n^2*D := by
      have : 0 < n^2*D := by positivity
      rw [Nat.mul_assoc 420,Nat.mul_assoc 421]
      omega
    apply (Nat.mul_le_mul_left (16*n) (Nat.mul_le_mul_left (27*D) h)).trans
    exact le_of_eq (by unfold D dimCost; ring)
  intro J hj c hc U hu hi
  obtain ⟨Y,k,hk,hy,hd⟩ := has_tangent hp hPQ hj
  exact points_on_component hn hD hc k hk hy hd q u (fun x hx => hs' x (hu hx)) hi

theorem intersection_bound : OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R4.H1 := by
  refine ⟨181872,?_⟩
  intro n hn q u _ _ T P Q hs hp _ hPQ ht
  exact count_intersection hp hPQ hn q u hs ht

end MaxwellCurve
end

theorem OMA.solution : OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R4.H1 := by
  exact MaxwellCurve.intersection_bound
