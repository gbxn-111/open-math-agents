import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R4
import Mathlib

/-!
# Visible equilibria for a single random charge

With N charges, choose any natural l with N ≤ 2^l. The theorem
OneMovingCharge.quantitative gives the bound

  C N² (14 (A + 5 l + s) + 1)³ + 1

whenever at least k visible nondegenerate equilibria occur with probability
at least 2^(-s). The fixed charges need no quantitative separation or lower
bound on their magnitudes. The final arithmetic weakens the estimate to H2.

The first two sections reuse the credited geometric lemmas and deterministic
counting proof. The new argument is in namespace OneMovingCharge. It
recovers the moving position from a zero, then covers positions giving an
ill-conditioned visible root by images with small volume. For an index of
maximum derivative scale the relative weight b = sqrt (|qᵢ| / |w|) may
be arbitrarily small. The neighborhoods in the domain have radii proportional
to b, cancelling the inverse cubic loss in the Jacobian. The exterior uses
comparison with the injective Coulomb kernel and its inverse ninth power
Jacobian. Finally, visibility at any remote point bounds the absolute charge
sum in terms of the moving charge. This lets a single moving position
control the dipole exception.
-/

section
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Arxiv.2607.27197.maxwell_conjecture.variants.polynomial_bound.R2.H2.R2.H2.lean (via LTS Wiki)
open scoped BigOperators ENNReal Gradient
open Set MeasureTheory

namespace OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1
open Arxiv.«2607.27197»

def H1 : Prop :=
  ∃ C : ℕ, ∀ (n : ℕ), 0 < n → ∀ (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3)),
    Function.Injective a → (∀ j, q j ≠ 0) → ∀ (L : ℕ) (T : Finset (EuclideanSpace ℝ (Fin 3))),
    (∀ x ∈ T, x ∈ equilibria q a) →
    (∀ x ∈ T, let F := fun y : EuclideanSpace ℝ (Fin 3) =>
        ∑ j, (q j / ‖y - a j‖ ^ 3) • (y - a j)
      let A := ∑ j, |q j| / ‖x - a j‖ ^ 2
      ∀ (v : EuclideanSpace ℝ (Fin 3)) (j : Fin n),
        A * ‖v‖ ≤ (2 : ℝ) ^ L * ‖x - a j‖ * ‖fderiv ℝ F x v‖) →
    T.card ≤ C * n^2 * (L+1)^3

end OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1

open Set Filter Topology

namespace MaxwellProbability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def coulombKernel (v : E) : E := (‖v‖ ^ 3)⁻¹ • v

noncomputable def inverseCoulombKernel (w : E) : E :=
  (‖w‖ * Real.sqrt ‖w‖)⁻¹ • w

theorem norm_coulombKernel {v : E} (hv : v ≠ 0) :
    ‖coulombKernel v‖ = ‖v‖⁻¹ ^ 2 := by
  have hr : 0 < ‖v‖ := norm_pos_iff.mpr hv
  rw [coulombKernel, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hr.le _))]
  field_simp [hr.ne']

theorem inverseCoulombKernel_apply {v : E} (hv : v ≠ 0) :
    inverseCoulombKernel (coulombKernel v) = v := by
  have hr : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hs : Real.sqrt (‖v‖⁻¹ ^ 2) = ‖v‖⁻¹ := Real.sqrt_sq (inv_nonneg.mpr hr.le)
  rw [inverseCoulombKernel, norm_coulombKernel hv, hs, coulombKernel, smul_smul]
  have hc : ((‖v‖⁻¹ ^ 2) * ‖v‖⁻¹)⁻¹ * (‖v‖ ^ 3)⁻¹ = 1 := by
    field_simp [hr.ne']
  rw [hc, one_smul]

/-- Conditioning on the remaining charges, the candidate position of the
distinguished charge is determined by the spatial location of a root. -/
theorem pinnedSite_eq_of_balance {q : ℝ} {a x field : E}
    (hq : q ≠ 0) (hx : x ≠ a) (hbalance : q • coulombKernel (x - a) + field = 0) :
    a = x - inverseCoulombKernel (q⁻¹ • (-field)) := by
  have hforce : q • coulombKernel (x - a) = -field := eq_neg_of_add_eq_zero_left hbalance
  have hkernel : coulombKernel (x - a) = q⁻¹ • (-field) := by
    simpa [smul_smul, inv_mul_cancel₀ hq] using congrArg (fun y : E => q⁻¹ • y) hforce
  rw [← hkernel, inverseCoulombKernel_apply (sub_ne_zero.mpr hx)]
  abel

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem contDiffAt_coulombKernel {v : F} (hv : v ≠ 0) :
    ContDiffAt ℝ 1 coulombKernel v := by
  have hr : ContDiffAt ℝ 1 (fun y : F => ‖y‖) v := contDiffAt_norm ℝ hv
  exact ((hr.pow 3).inv (pow_ne_zero _ (norm_ne_zero_iff.mpr hv))).smul contDiffAt_id

end MaxwellProbability

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace MaxwellProbability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Differentiate the equation defining a graph of zeroes. Here the second
coordinate is the position recovered from the first coordinate. -/
theorem partial_comp_eq_neg_of_zero_graph {f : E × E → E} {g : E → E} {x : E}
    {df : E × E →L[ℝ] E} {dg : E →L[ℝ] E}
    (hf : HasFDerivAt f df (x, g x)) (hg : HasFDerivAt g dg x)
    (hz : (fun y => f (y, g y)) =ᶠ[nhds x] fun _ => 0) :
    (df.comp (ContinuousLinearMap.inr ℝ E E)).comp dg =
      -(df.comp (ContinuousLinearMap.inl ℝ E E)) := by
  have hgraph : HasFDerivAt (fun y : E => (y, g y))
      ((ContinuousLinearMap.id ℝ E).prod dg) x :=
    HasFDerivAt.prodMk (hasFDerivAt_id x) hg
  have hcomp := (hf.comp x hgraph).fderiv
  have hzero : fderiv ℝ (fun y => f (y, g y)) x = 0 := by
    rw [hz.fderiv_eq]
    exact (hasFDerivAt_const (0 : E) x).fderiv
  change fderiv ℝ (fun y => f (y, g y)) x =
    df.comp ((ContinuousLinearMap.id ℝ E).prod dg) at hcomp
  rw [hzero] at hcomp
  ext v
  change df (0, dg v) = -(df (v, 0))
  apply eq_neg_of_add_eq_zero_left
  rw [← df.map_add]
  have hv : df (v, dg v) = 0 := by
    simpa using (DFunLike.congr_fun hcomp v).symm
  simpa using hv

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Bound the measure of an image using a pointwise Jacobian bound. The map can
take the same value at several points. -/
theorem measure_image_le_of_det_le (μ : Measure E) [μ.IsAddHaarMeasure]
    {s : Set E} {f : E → E} {f' : E → E →L[ℝ] E} {D : ℝ≥0∞}
    (hs : MeasurableSet s)
    (hderiv : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x)
    (hdet : ∀ x ∈ s, ENNReal.ofReal |(f' x).det| ≤ D) :
    μ (f '' s) ≤ D * μ s := by
  refine (addHaar_image_le_lintegral_abs_det_fderiv μ hs hderiv).trans ?_
  rw [← setLIntegral_const s D]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem hs] with x hx
  exact hdet x hx

/-- A bound for all finite samples already bounds the entire set of roots. -/
theorem encard_le_of_finset_bounds {A : Type*} (S : Set A) (N : ℕ)
    (h : ∀ T : Finset A, (T : Set A) ⊆ S → T.card ≤ N) : S.encard ≤ (N : ℕ∞) := by
  classical
  by_contra! hlarge
  have hsucc : (((N + 1) : ℕ) : ℕ∞) ≤ S.encard :=
    by exact_mod_cast ENat.natCast_add_one_le_iff.mpr hlarge
  obtain ⟨T, hTS, hcard⟩ := Set.exists_subset_encard_eq hsucc
  have hfinite : T.Finite := Set.encard_ne_top_iff.mp (by rw [hcard]; simp)
  have hle := h hfinite.toFinset (by simpa using hTS)
  have hTc : ((hfinite.toFinset.card : ℕ) : ℕ∞) = ((N + 1 : ℕ) : ℕ∞) := by
    rw [← hfinite.encard_eq_coe_toFinset_card, hcard]
  have hn : hfinite.toFinset.card = N + 1 := by exact_mod_cast hTc
  omega

end MaxwellProbability

open scoped InnerProductSpace

namespace MaxwellProbability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
/-- A Lipschitz bound below one on the correction implies uniqueness. -/
theorem eq_of_small_correction {x y d fₓ fᵧ : E} {k : ℝ}
    (hk : k < 1) (hL : ‖fₓ - fᵧ‖ ≤ k * ‖x - y‖)
    (hx : x + d + fₓ = 0) (hy : y + d + fᵧ = 0) : x = y := by
  have hxy : x - y = -(fₓ - fᵧ) := by
    calc
      _ = (x + d + fₓ) - (y + d + fᵧ) - (fₓ - fᵧ) := by abel
      _ = _ := by rw [hx, hy, sub_self, zero_sub]
  by_contra hne
  have hp : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have heq : ‖x - y‖ = ‖fₓ - fᵧ‖ := by rw [hxy, norm_neg]
  have hstrict : k * ‖x-y‖ < ‖x-y‖ := by
    simpa using mul_lt_mul_of_pos_right hk hp
  exact (not_lt_of_ge (heq.le.trans hL)) hstrict

end MaxwellProbability

open scoped InnerProductSpace

namespace MaxwellProbability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Differentiate the norm through the square root of the squared norm. -/
theorem norm_derivative_off_zero {x : E} (hx : x ≠ 0) :
    HasFDerivAt (fun y : E => ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
  have hr := norm_ne_zero_iff.mpr hx
  have hs : HasFDerivAt (fun y : E => ‖y‖^2) (2 • innerSL ℝ x) x := by
    simpa using (hasFDerivAt_id x).norm_sq
  convert! hs.sqrt (pow_ne_zero 2 hr) using 1
  · funext y
    simp [Real.sqrt_sq (norm_nonneg y)]
  · simp only [Real.sqrt_sq (norm_nonneg _), ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1
    field_simp
    norm_num

/-- The derivative of the force kernel has a scalar part and a rank-one part. -/
theorem coulombKernel_derivative {x : E} (hx : x ≠ 0) :
    HasFDerivAt coulombKernel
      ((‖x‖^3)⁻¹ • ContinuousLinearMap.id ℝ E +
        (-(3 / ‖x‖^5)) • (innerSL ℝ x).smulRight x) x := by
  have hr := norm_ne_zero_iff.mpr hx
  have hpow : HasFDerivAt (fun v : E => ‖v‖^3) ((3 * ‖x‖) • innerSL ℝ x) x := by
    convert! (norm_derivative_off_zero hx).pow 3 using 1
    simp only [← Nat.cast_smul_eq_nsmul ℝ, smul_eq_mul, smul_smul]
    congr 1
    norm_num
    field_simp
  have hi := (hasDerivAt_inv (pow_ne_zero 3 hr)).comp_hasFDerivAt x hpow
  have h := hi.smul (hasFDerivAt_id x)
  change HasFDerivAt coulombKernel
    ((‖x‖^3)⁻¹ • ContinuousLinearMap.id ℝ E +
      ((-((‖x‖^3)^2)⁻¹) • ((3 * ‖x‖) • innerSL ℝ x)).smulRight x) x at h
  have hc : -((‖x‖^3)^2)⁻¹ * (3 * ‖x‖) = -(3 / ‖x‖^5) := by
    field_simp
  rw [smul_smul, hc] at h
  convert h using 1
  ext v
  simp [smul_smul]

/-- Linear part of the Coulomb kernel after factoring out the inverse cube
of the distance. -/
noncomputable def coulombDirection (x u : E) : E :=
  u - (3 * ⟪x, u⟫_ℝ / ‖x‖^2) • x

theorem norm_sq_coulombDirection {x : E} (hx : x ≠ 0) (u : E) :
    ‖coulombDirection x u‖^2 = ‖u‖^2 + 3 * ⟪x, u⟫_ℝ^2 / ‖x‖^2 := by
  rw [coulombDirection, norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
    real_inner_smul_right, real_inner_comm u x, mul_pow, sq_abs]
  field_simp [norm_ne_zero_iff.mpr hx]
  ring

/-- A Coulomb term expands by at least the inverse cube of the distance and
at most twice as much. -/
theorem norm_coulombDirection_bounds {x : E} (hx : x ≠ 0) (u : E) :
    ‖u‖ ≤ ‖coulombDirection x u‖ ∧ ‖coulombDirection x u‖ ≤ 2 * ‖u‖ := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have habs : |⟪x, u⟫_ℝ| ≤ ‖x‖ * ‖u‖ := abs_real_inner_le_norm x u
  have hsq : ⟪x, u⟫_ℝ^2 ≤ ‖x‖^2 * ‖u‖^2 := by
    rw [← sq_abs, ← mul_pow]
    exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hr.le (norm_nonneg u))).2 habs
  have hterm : ⟪x, u⟫_ℝ^2 / ‖x‖^2 ≤ ‖u‖^2 := by
    apply (div_le_iff₀ (pow_pos hr _)).2
    simpa [mul_comm] using hsq
  have hnonneg : 0 ≤ 3 * ⟪x, u⟫_ℝ^2 / ‖x‖^2 := by positivity
  have hthree : 3 * ⟪x, u⟫_ℝ^2 / ‖x‖^2 ≤ 3 * ‖u‖^2 := by
    simpa [mul_div_assoc] using mul_le_mul_of_nonneg_left hterm (by norm_num : (0 : ℝ) ≤ 3)
  constructor
  · apply (sq_le_sq₀ (norm_nonneg u) (norm_nonneg _)).1
    rw [norm_sq_coulombDirection hx]
    linarith
  · apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
    rw [norm_sq_coulombDirection hx]
    nlinarith

theorem coulombKernel_fderiv_apply {x : E} (hx : x ≠ 0) (u : E) :
    fderiv ℝ coulombKernel x u = (‖x‖^3)⁻¹ • coulombDirection x u := by
  have hr := norm_ne_zero_iff.mpr hx
  have hcoef : -(3 / ‖x‖^5) * ⟪x,u⟫_ℝ = -((‖x‖^3)⁻¹ * (3 * ⟪x,u⟫_ℝ / ‖x‖^2)) := by
    field_simp
  rw [(coulombKernel_derivative hx).fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, smul_smul]
  rw [hcoef, neg_smul, ← sub_eq_add_neg, coulombDirection, smul_sub, smul_smul]

theorem coulombKernel_fderiv_norm_bounds {x : E} (hx : x ≠ 0) (u : E) :
    (‖x‖^3)⁻¹ * ‖u‖ ≤ ‖fderiv ℝ coulombKernel x u‖ ∧
      ‖fderiv ℝ coulombKernel x u‖ ≤ (‖x‖^3)⁻¹ * (2 * ‖u‖) := by
  have hb : 0 ≤ (‖x‖^3)⁻¹ := by positivity
  rw [coulombKernel_fderiv_apply hx, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb]
  exact ⟨mul_le_mul_of_nonneg_left (norm_coulombDirection_bounds hx u).1 hb,
    mul_le_mul_of_nonneg_left (norm_coulombDirection_bounds hx u).2 hb⟩

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Verify the reverse identity for the inverse of the Coulomb kernel. -/
theorem coulombKernel_inverse_apply {w : F} (hw : w ≠ 0) :
    coulombKernel (inverseCoulombKernel w) = w := by
  have hr : 0 < ‖w‖ := norm_pos_iff.mpr hw
  let s := Real.sqrt ‖w‖
  have hs : 0 < s := Real.sqrt_pos.2 hr
  have hsq : s^2 = ‖w‖ := Real.sq_sqrt hr.le
  have hn : ‖inverseCoulombKernel w‖ = s⁻¹ := by
    unfold inverseCoulombKernel
    change ‖(‖w‖ * s)⁻¹ • w‖ = s⁻¹
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (mul_pos hr hs))]
    field_simp [hr.ne', hs.ne']
  rw [coulombKernel, hn, inverseCoulombKernel, smul_smul]
  change (((s⁻¹)^3)⁻¹ * (‖w‖ * s)⁻¹) • w = w
  have hcoef : ((s⁻¹)^3)⁻¹ * (‖w‖ * s)⁻¹ = 1 := by
    rw [← hsq]
    field_simp [hs.ne']
  rw [hcoef, one_smul]

/-- The recovered site position gives a zero of the full force. -/
theorem balance_of_pinnedSite {q : ℝ} {x field : F} (hq : q ≠ 0) (hf : field ≠ 0) :
    q • coulombKernel (x - (x - inverseCoulombKernel (q⁻¹ • (-field)))) + field = 0 := by
  rw [sub_sub_cancel, coulombKernel_inverse_apply (smul_ne_zero (inv_ne_zero hq) (neg_ne_zero.mpr hf)),
    smul_smul, mul_inv_cancel₀ hq, one_smul, neg_add_cancel]

end MaxwellProbability

open Set MeasureTheory
open scoped ENNReal

namespace MaxwellProbability

abbrev PhysicalSpace := EuclideanSpace ℝ (Fin 3)

noncomputable def singleCoordinateCube : Measure (Fin 3 → ℝ) :=
  Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ).restrict (Icc 0 1))

noncomputable def singlePhysicalCube : Measure PhysicalSpace :=
  singleCoordinateCube.map (WithLp.toLp 2)

def coordinateCube : Set (Fin 3 → ℝ) := Set.univ.pi (fun _ => Icc 0 1)

def physicalCube : Set PhysicalSpace := (WithLp.ofLp (p := 2)) ⁻¹' coordinateCube

theorem physicalCube_apply_mem_Icc {x : PhysicalSpace} (hx : x ∈ physicalCube) (i : Fin 3) :
    x i ∈ Icc (0 : ℝ) 1 :=
  hx i (mem_univ i)

theorem norm_sub_le_two_of_mem_physicalCube {x y : PhysicalSpace}
    (hx : x ∈ physicalCube) (hy : y ∈ physicalCube) : ‖x - y‖ ≤ 2 := by
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).1
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    _ ≤ ∑ _i : Fin 3, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      obtain ⟨hxi, hxi'⟩ := physicalCube_apply_mem_Icc hx i
      obtain ⟨hyi, hyi'⟩ := physicalCube_apply_mem_Icc hy i
      change (x i - y i)^2 ≤ 1
      have h : |x i - y i| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      rw [← sq_abs, show (1 : ℝ) = 1^2 by norm_num]
      exact (sq_le_sq₀ (abs_nonneg _) (by norm_num)).2 h
    _ ≤ (2 : ℝ)^2 := by norm_num

theorem singleCoordinateCube_eq_restrict :
    singleCoordinateCube = (volume : Measure (Fin 3 → ℝ)).restrict coordinateCube := by
  rw [volume_pi, singleCoordinateCube, coordinateCube, Measure.restrict_pi_pi]

theorem singlePhysicalCube_eq_restrict :
    singlePhysicalCube = (volume : Measure PhysicalSpace).restrict physicalCube := by
  let e := MeasurableEquiv.toLp 2 (Fin 3 → ℝ)
  have he : Measure.map e volume = (volume : Measure PhysicalSpace) :=
    (PiLp.volume_preserving_toLp (Fin 3)).map_eq
  rw [← he, e.restrict_map]
  change singleCoordinateCube.map e = _
  rw [singleCoordinateCube_eq_restrict]
  have hpre : e ⁻¹' physicalCube = coordinateCube := by
    ext u
    change (WithLp.ofLp (WithLp.toLp 2 u) ∈ coordinateCube) ↔ u ∈ coordinateCube
    rfl
  rw [hpre]

theorem measurableSet_physicalCube : MeasurableSet physicalCube := by
  unfold physicalCube coordinateCube
  exact (PiLp.volume_preserving_ofLp (Fin 3)).measurable
    (MeasurableSet.univ_pi fun _ => measurableSet_Icc)

theorem measurePreserving_site : MeasurePreserving (WithLp.toLp 2)
    singleCoordinateCube singlePhysicalCube :=
  ⟨(PiLp.volume_preserving_toLp (Fin 3)).measurable, rfl⟩

theorem singleCoordinateCube_le_volume : singleCoordinateCube ≤ volume := by
  rw [singleCoordinateCube_eq_restrict]
  exact Measure.restrict_le_self

theorem singlePhysicalCube_le_volume : singlePhysicalCube ≤ volume := by
  let e := PiLp.volume_preserving_toLp (Fin 3)
  calc
    _ ≤ Measure.map (WithLp.toLp 2) (volume : Measure (Fin 3 → ℝ)) :=
      Measure.map_mono singleCoordinateCube_le_volume e.measurable
    _ = _ := e.map_eq

end MaxwellProbability

open Set MeasureTheory
open scoped BigOperators ENNReal

namespace MaxwellProbability

noncomputable def ballMass (r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal r ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3)

theorem volume_ball_mass (x : PhysicalSpace) (r : ℝ) :
    volume (Metric.ball x r) = ballMass r := by
  exact EuclideanSpace.volume_ball_fin_three x r

/-- A sublevel set of a nonzero scalar multiple plus a fixed vector is
contained in a ball with explicitly rescaled radius. -/
theorem volume_affine_small_ball_le {q : ℝ} (hq : q ≠ 0) (b : PhysicalSpace)
    (r : ℝ) : volume {u : PhysicalSpace | ‖q • u + b‖ < r} ≤ ballMass (r / |q|) := by
  let c : PhysicalSpace := -(q⁻¹ • b)
  refine (measure_mono (show {u : PhysicalSpace | ‖q • u + b‖ < r} ⊆
    Metric.ball c (r / |q|) from ?_)).trans (volume_ball_mass _ _).le
  intro u hu
  change dist u c < r / |q|
  rw [dist_eq_norm]
  apply (lt_div_iff₀ (abs_pos.mpr hq)).2
  have hfield : q • (u - c) = q • u + b := by
    simp [c, smul_smul, mul_inv_cancel₀ hq]
  calc
    ‖u - c‖ * |q| = ‖q • (u - c)‖ := by rw [norm_smul, Real.norm_eq_abs, mul_comm]
    _ = ‖q • u + b‖ := by rw [hfield]
    _ < r := hu

noncomputable def firstMoment {m : ℕ} (q : Fin m → ℝ) (a : Fin m → PhysicalSpace) :
    PhysicalSpace := ∑ i, q i • a i

end MaxwellProbability

open Arxiv.«2607.27197» MeasureTheory Set
open scoped BigOperators ENNReal

namespace MaxwellProbability

noncomputable def force {m : ℕ} (q : Fin m → ℝ) (a : Fin m → PhysicalSpace)
    (x : PhysicalSpace) : PhysicalSpace :=
  ∑ j, (q j / ‖x - a j‖ ^ 3) • (x - a j)

noncomputable def forceScale {m : ℕ} (q : Fin m → ℝ) (a : Fin m → PhysicalSpace)
    (x : PhysicalSpace) : ℝ :=
  ∑ j, |q j| / ‖x - a j‖ ^ 2

/-- Conditioning hypothesis of the accepted deterministic counting theorem. -/
def IsConditioned {m : ℕ} (q : Fin m → ℝ) (a : Fin m → PhysicalSpace) (L : ℕ)
    (x : PhysicalSpace) : Prop :=
  ∀ (v : PhysicalSpace) (j : Fin m),
    forceScale q a x * ‖v‖ ≤ (2 : ℝ) ^ L * ‖x - a j‖ * ‖fderiv ℝ (force q a) x v‖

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

end MaxwellProbability

open Matrix InnerProductSpace
open scoped BigOperators InnerProductSpace

namespace MaxwellProbability

/-- The determinant of the identity plus a rank-one matrix in dimension three. -/
theorem det_one_add_vecMulVec_three (u v : Fin 3 → ℝ) :
    (1 + Matrix.vecMulVec u v).det = 1 + v ⬝ᵥ u := by
  simp [Matrix.det_fin_three, Matrix.vecMulVec_apply, dotProduct,
    Fin.sum_univ_three]
  ring

theorem det_id_add_smulRight_three (b : Module.Basis (Fin 3) ℝ PhysicalSpace)
    (f : PhysicalSpace →ₗ[ℝ] ℝ) (x : PhysicalSpace) :
    LinearMap.det (LinearMap.id + f.smulRight x) = 1 + f x := by
  rw [← LinearMap.det_toMatrix b, map_add, LinearMap.toMatrix_id,
    LinearMap.toMatrix_smulRight, det_one_add_vecMulVec_three]
  congr 1
  have hx := congrArg f (b.sum_repr x)
  simp only [map_sum, map_smul, smul_eq_mul] at hx
  simpa only [dotProduct, Function.comp_apply, mul_comm] using hx

/-- The determinant of the Coulomb kernel derivative is the product of its
two tangential factors and its signed radial factor. -/
theorem coulombKernel_det {x : PhysicalSpace} (hx : x ≠ 0) :
    (fderiv ℝ coulombKernel x).det = -2 * ((‖x‖^3)⁻¹)^3 := by
  have hr := norm_ne_zero_iff.mpr hx
  let f : PhysicalSpace →ₗ[ℝ] ℝ := (-(3 / ‖x‖^2)) • (innerSL ℝ x).toLinearMap
  have hf : f x = -3 := by
    change (-(3 / ‖x‖^2)) * ⟪x, x⟫_ℝ = -3
    rw [real_inner_self_eq_norm_sq]
    field_simp
  have hL : (fderiv ℝ coulombKernel x).toLinearMap =
      (‖x‖^3)⁻¹ • (LinearMap.id + f.smulRight x) := by
    apply LinearMap.ext
    intro u
    change fderiv ℝ coulombKernel x u = _
    rw [coulombKernel_fderiv_apply hx]
    congr 1
    change u - (3 * ⟪x, u⟫_ℝ / ‖x‖^2) • x =
      u + ((-(3 / ‖x‖^2)) * ⟪x, u⟫_ℝ) • x
    have hcoef : (-(3 / ‖x‖^2)) * ⟪x, u⟫_ℝ = -(3 * ⟪x,u⟫_ℝ / ‖x‖^2) := by ring
    rw [hcoef, neg_smul, sub_eq_add_neg]
  change LinearMap.det (fderiv ℝ coulombKernel x).toLinearMap = _
  rw [hL, LinearMap.det_smul, finrank_euclideanSpace_fin,
    det_id_add_smulRight_three (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, hf]
  ring

/-- The determinant in the position of one charge. The absolute value
removes the sign of the strength and the sign from changing positions. -/
theorem abs_det_single_site_derivative {x : PhysicalSpace} (hx : x ≠ 0) (q : ℝ) :
    |((-q) • fderiv ℝ coulombKernel x).det| = 2 * (|q| / ‖x‖^3)^3 := by
  change |LinearMap.det ((-q) • (fderiv ℝ coulombKernel x).toLinearMap)| = _
  rw [LinearMap.det_smul, finrank_euclideanSpace_fin]
  change |(-q)^3 * (fderiv ℝ coulombKernel x).det| = _
  rw [coulombKernel_det hx, abs_mul, abs_pow, abs_neg, abs_mul, abs_pow,
    abs_of_nonneg (by positivity : 0 ≤ (‖x‖^3)⁻¹)]
  norm_num [div_eq_mul_inv, mul_pow]
  ring

end MaxwellProbability

open Filter MeasureTheory Set
open scoped BigOperators ContDiff Topology

namespace MaxwellProbability

abbrev FieldParameters (m : ℕ) := (Fin m → PhysicalSpace) × PhysicalSpace

noncomputable def siteDerivativeScale {m : ℕ} (q : Fin m → ℝ) (i : Fin m)
    (p : FieldParameters m) : ℝ :=
  |q i| / ‖p.2 - p.1 i‖^3

noncomputable def fieldDerivativeScale {m : ℕ} (q : Fin m → ℝ) (p : FieldParameters m) : ℝ :=
  ∑ i, siteDerivativeScale q i p

end MaxwellProbability

open Matrix
open scoped BigOperators

namespace MaxwellProbability

private noncomputable abbrev coordinateBasis := EuclideanSpace.basisFun (Fin 3) ℝ

private theorem abs_coordinate_le_norm (v : PhysicalSpace) (i : Fin 3) : |v i| ≤ ‖v‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i

private theorem det_le_product_of_column_bounds (M : Matrix (Fin 3) (Fin 3) ℝ)
    (c : Fin 3 → ℝ) (_hc : ∀ i, 0 ≤ c i) (hM : ∀ i j, |M i j| ≤ c j) :
    |M.det| ≤ 6 * ∏ j, c j := by
  rw [Matrix.det_apply']
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : Equiv.Perm (Fin 3), ∏ j, c j := by
      apply Finset.sum_le_sum
      intro σ _
      have hsign : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
        exact_mod_cast Equiv.Perm.sign_abs σ
      rw [abs_mul, hsign, one_mul, Finset.abs_prod]
      exact Finset.prod_le_prod (fun j _ => abs_nonneg _) (fun j _ => hM (σ j) j)
    _ = _ := by norm_num [Fintype.card_perm]

/-- Compare the determinant and the action of a linear map in dimension
three. Replacing the column with maximal input coordinate by the image of
the input bounds the determinant using the remaining two columns. -/
theorem abs_det_mul_norm_le_opNorm_sq {L : PhysicalSpace →L[ℝ] PhysicalSpace}
    {B : ℝ} (hB : 0 ≤ B) (hL : ∀ u, ‖L u‖ ≤ B * ‖u‖) (v : PhysicalSpace) :
    |L.det| * ‖v‖ ≤ 18 * B^2 * ‖L v‖ := by
  let b := coordinateBasis.toBasis
  let M := L.toLinearMap.toMatrix b b
  have hr (u : PhysicalSpace) (j : Fin 3) : b.repr u j = u j := by
    exact coordinateBasis.coe_toBasis_repr_apply u j
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3))
    (fun j => |v j|) Finset.univ_nonempty
  have hv : ‖v‖ ≤ 3 * |v i| := by
    calc
      ‖v‖ = ‖∑ j, (b.repr v j) • b j‖ := congrArg norm (b.sum_repr v).symm
      _ ≤ ∑ j, ‖(b.repr v j) • b j‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin 3, |v i| := by
        apply Finset.sum_le_sum
        intro j hj
        rw [norm_smul, Real.norm_eq_abs, hr,
          show ‖b j‖ = 1 from coordinateBasis.norm_eq_one j, mul_one]
        exact hi j (Finset.mem_univ _)
      _ = _ := by norm_num
  have hM (j k : Fin 3) : |M j k| ≤ B := by
    simp only [M, LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe]
    rw [hr]
    refine (abs_coordinate_le_norm _ _).trans ?_
    simpa [show ‖b k‖ = 1 from coordinateBasis.norm_eq_one k] using hL (b k)
  have hu : (M.updateCol i (fun j => L v j)).det = v i * L.det := by
    have hcol : (fun k : Fin 3 => ∑ j, (b.repr v j) • M k j) = fun k => L v k := by
      ext k
      have hm := congrFun (LinearMap.toMatrix_mulVec_repr b b L.toLinearMap v) k
      simpa [M, Matrix.mulVec, dotProduct, smul_eq_mul, mul_comm, hr] using hm
    have hdet : M.det = L.det := LinearMap.det_toMatrix b L.toLinearMap
    have h := Matrix.det_updateCol_sum M i (b.repr v)
    rw [hcol] at h
    simpa only [hdet, hr, smul_eq_mul] using h
  let c : Fin 3 → ℝ := fun j => if j = i then ‖L v‖ else B
  have hc : ∀ j, 0 ≤ c j := by
    intro j
    dsimp [c]
    split_ifs <;> positivity
  have hcprod : (∏ j, c j) = B^2 * ‖L v‖ := by
    rw [← Finset.prod_erase_mul Finset.univ c (Finset.mem_univ i)]
    have hprod : ∏ j ∈ Finset.univ.erase i, c j = ∏ _j ∈ Finset.univ.erase i, B := by
      apply Finset.prod_congr rfl
      intro j hj
      simp [c, (Finset.mem_erase.mp hj).1]
    rw [hprod, Finset.prod_const]
    simp [c]
  have hup := det_le_product_of_column_bounds (M.updateCol i (fun j => L v j)) c hc (by
    intro j k
    by_cases h : k = i
    · subst k
      simpa [c] using abs_coordinate_le_norm (L v) j
    · simpa [c, Matrix.updateCol_apply, h, Ne.symm h] using hM j k)
  rw [hu, abs_mul, hcprod] at hup
  calc
    _ ≤ |L.det| * (3 * |v i|) := mul_le_mul_of_nonneg_left hv (abs_nonneg _)
    _ = 3 * (|v i| * |L.det|) := by ring
    _ ≤ 3 * (6 * (B^2 * ‖L v‖)) := mul_le_mul_of_nonneg_left hup (by norm_num)
    _ = _ := by ring

end MaxwellProbability

open Set
open scoped BigOperators

namespace MaxwellProbability

theorem fderiv_force_apply {m : ℕ} (q : Fin m → ℝ) (a : Fin m → PhysicalSpace)
    {x : PhysicalSpace} (hx : ∀ i, x ≠ a i) (v : PhysicalSpace) :
    fderiv ℝ (force q a) x v = ∑ i, q i • fderiv ℝ coulombKernel (x - a i) v := by
  have hforce : force q a = fun y => ∑ i, q i • coulombKernel (y-a i) := by
    funext y
    simp [force, coulombKernel, smul_smul, div_eq_mul_inv]
  rw [hforce]
  have hterm (i : Fin m) :=
    ((coulombKernel_derivative (sub_ne_zero.mpr (hx i))).differentiableAt.hasFDerivAt.comp x
      ((hasFDerivAt_id x).sub_const (a i))).const_smul (q i)
  have hD : fderiv ℝ (fun y : PhysicalSpace => ∑ i, q i • coulombKernel (y-a i)) x =
      ∑ i, q i • fderiv ℝ coulombKernel (x-a i) := by
    simpa only [Pi.smul_apply, Function.comp_apply, id_eq, ContinuousLinearMap.comp_id] using
      (HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => hterm i)).fderiv
  rw [hD]
  simp

theorem fderiv_force_norm_le_two_scale {m : ℕ} (q : Fin m → ℝ) (a : Fin m → PhysicalSpace)
    {x : PhysicalSpace} (hx : ∀ i, x ≠ a i) (v : PhysicalSpace) :
    ‖fderiv ℝ (force q a) x v‖ ≤ 2 * fieldDerivativeScale q (a,x) * ‖v‖ := by
  rw [fderiv_force_apply q a hx]
  calc
    _ ≤ ∑ j, ‖q j • fderiv ℝ coulombKernel (x-a j) v‖ := norm_sum_le _ _
    _ ≤ ∑ j, (2 * siteDerivativeScale q j (a,x)) * ‖v‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_smul, Real.norm_eq_abs]
      have h := mul_le_mul_of_nonneg_left
        (coulombKernel_fderiv_norm_bounds (sub_ne_zero.mpr (hx j)) v).2 (abs_nonneg (q j))
      exact h.trans_eq (by simp only [siteDerivativeScale, div_eq_mul_inv]; ring)
    _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum]; rfl

end MaxwellProbability

open Set Metric InnerProductSpace
open scoped BigOperators ContDiff Gradient InnerProductSpace

namespace MaxwellProbability

noncomputable def kelvinRadicand (p : PhysicalSpace × PhysicalSpace) : ℝ :=
  1 - 2 * ⟪p.1, p.2⟫_ℝ + ‖p.1‖^2 * ‖p.2‖^2

noncomputable def kelvinTerm (p : PhysicalSpace × PhysicalSpace) : ℝ :=
  (Real.sqrt (kelvinRadicand p))⁻¹

theorem kelvinRadicand_pos {a y : PhysicalSpace} (ha : ‖a‖ ≤ 2) (hy : ‖y‖ ≤ 1 / 8) :
    0 < kelvinRadicand (a, y) := by
  have hinner := real_inner_le_norm a y
  have hprod : ‖a‖ * ‖y‖ ≤ 2 * (1 / 8 : ℝ) :=
    mul_le_mul ha hy (norm_nonneg _) (by norm_num)
  have hsquares : 0 ≤ ‖a‖^2 * ‖y‖^2 := by positivity
  unfold kelvinRadicand
  dsimp
  linarith

theorem kelvinTerm_contDiffAt {p : PhysicalSpace × PhysicalSpace}
    (hp : 0 < kelvinRadicand p) : ContDiffAt ℝ 2 kelvinTerm p := by
  have hf : ContDiffAt ℝ 2 (fun p : PhysicalSpace × PhysicalSpace => p.1) p := contDiffAt_fst
  have hg : ContDiffAt ℝ 2 (fun p : PhysicalSpace × PhysicalSpace => p.2) p := contDiffAt_snd
  have hrad : ContDiffAt ℝ 2 kelvinRadicand p :=
    (contDiffAt_const.sub (contDiffAt_const.mul (hf.inner ℝ hg))).add (hf.norm_sq ℝ |>.mul (hg.norm_sq ℝ))
  exact (hrad.sqrt hp.ne').inv (Real.sqrt_pos.mpr hp).ne'

theorem kelvinTerm_derivative_zero (a : PhysicalSpace) :
    HasFDerivAt (fun y => kelvinTerm (a,y)) (innerSL ℝ a) 0 := by
  have hlin := ((innerSL ℝ a).hasFDerivAt (x := (0 : PhysicalSpace))).const_mul 2
  have hquad := ((hasFDerivAt_id (0 : PhysicalSpace)).norm_sq).const_mul (‖a‖^2)
  have hv := ((hasFDerivAt_const (1 : ℝ) (0 : PhysicalSpace)).sub hlin).add hquad
  have hrad : HasFDerivAt (fun y => kelvinRadicand (a,y)) (-(2 : ℝ) • innerSL ℝ a) 0 := by
    change HasFDerivAt
      (((fun _ : PhysicalSpace => (1 : ℝ)) - fun y => 2 * ⟪a,y⟫_ℝ) + fun y => ‖a‖^2 * ‖y‖^2)
      (-(2 : ℝ) • innerSL ℝ a) 0
    simpa [kelvinRadicand, neg_smul] using hv
  have hnonzero : kelvinRadicand (a, 0) ≠ 0 := by simp [kelvinRadicand]
  have hSqrt := hrad.sqrt hnonzero
  have hSqrtNonzero : Real.sqrt (kelvinRadicand (a,0)) ≠ 0 := by simp [kelvinRadicand]
  have h := (hasDerivAt_inv hSqrtNonzero).comp_hasFDerivAt (0 : PhysicalSpace) hSqrt
  simpa [kelvinTerm, kelvinRadicand, Function.comp_def, smul_smul] using h

noncomputable def kelvinWeighted {m : ℕ} (q : Fin m → ℝ) (a : Fin m → PhysicalSpace)
    (y : PhysicalSpace) : ℝ :=
  ∑ i, q i * kelvinTerm (a i,y)

theorem kelvinWeighted_derivative_zero {m : ℕ} (q : Fin m → ℝ) (a : Fin m → PhysicalSpace) :
    HasFDerivAt (kelvinWeighted q a) (innerSL ℝ (∑ i, q i • a i)) 0 := by
  have h := HasFDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => (kelvinTerm_derivative_zero (a i)).const_mul (q i))
  unfold kelvinWeighted
  rw [map_sum]
  simp only [map_smul]
  exact h

/-- Compactness gives a single second derivative bound for every charge
position in the cube and every inverted point in a fixed small ball. -/
theorem exists_kelvinTerm_second_derivative_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ a y : PhysicalSpace, ‖a‖ ≤ 2 → ‖y‖ ≤ 1/8 →
      ‖fderiv ℝ (fderiv ℝ kelvinTerm) (a,y)‖ ≤ C := by
  let K := closedBall (0 : PhysicalSpace) 2 ×ˢ closedBall (0 : PhysicalSpace) (1/8)
  have hK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hcon : ContinuousOn (fun p => ‖fderiv ℝ (fderiv ℝ kelvinTerm) p‖) K := by
    intro p hp
    obtain ⟨ha, hy⟩ := hp
    have hpos : 0 < kelvinRadicand p := kelvinRadicand_pos
      (by simpa [mem_closedBall, dist_zero_right] using ha)
      (by simpa [mem_closedBall, dist_zero_right] using hy)
    have h₁ := (kelvinTerm_contDiffAt hpos).fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)
    have h₂ := h₁.fderiv_right (by norm_num : (0 : ℕ∞ω) + 1 ≤ 1)
    exact h₂.continuousAt.norm.continuousWithinAt
  obtain ⟨C, hC⟩ := hK.bddAbove_image hcon
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro a y ha hy
  exact (hC ⟨(a,y), ⟨by simpa [mem_closedBall, dist_zero_right] using ha,
    by simpa [mem_closedBall, dist_zero_right] using hy⟩, rfl⟩).trans (le_max_left _ _)

theorem kelvinTerm_spatial_derivative {a y : PhysicalSpace} (ha : ‖a‖ ≤ 2) (hy : ‖y‖ ≤ 1/8) :
    fderiv ℝ (fun z => kelvinTerm (a,z)) y =
      (fderiv ℝ kelvinTerm (a,y)).comp (ContinuousLinearMap.inr ℝ PhysicalSpace PhysicalSpace) := by
  have hg : HasFDerivAt (fun z : PhysicalSpace => (a,z))
      (ContinuousLinearMap.inr ℝ PhysicalSpace PhysicalSpace) y := by
    simpa [ContinuousLinearMap.inr] using (hasFDerivAt_const a y).prodMk (hasFDerivAt_id y)
  have hf := ((kelvinTerm_contDiffAt (kelvinRadicand_pos ha hy)).differentiableAt (by norm_num)).hasFDerivAt
  exact (hf.comp y hg).fderiv

theorem exists_kelvinTerm_spatial_lipschitz : ∃ C : ℝ, 0 < C ∧
    ∀ a y z : PhysicalSpace, ‖a‖ ≤ 2 → ‖y‖ ≤ 1/8 → ‖z‖ ≤ 1/8 →
      ‖fderiv ℝ (fun w => kelvinTerm (a,w)) y -
        fderiv ℝ (fun w => kelvinTerm (a,w)) z‖ ≤ C * ‖y-z‖ := by
  obtain ⟨C, hC, hbound⟩ := exists_kelvinTerm_second_derivative_bound
  refine ⟨C, hC, ?_⟩
  intro a y z ha hy hz
  let K := closedBall (0 : PhysicalSpace) 2 ×ˢ closedBall (0 : PhysicalSpace) (1/8)
  have hK : Convex ℝ K := (convex_closedBall _ _).prod (convex_closedBall _ _)
  have hmem {v w : PhysicalSpace} : (v,w) ∈ K ↔ ‖v‖ ≤ 2 ∧ ‖w‖ ≤ 1/8 := by
    simp [K, mem_closedBall, dist_zero_right]
  have hjoint : ‖fderiv ℝ kelvinTerm (a,y) - fderiv ℝ kelvinTerm (a,z)‖ ≤ C * ‖y-z‖ := by
    have h := hK.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fderiv ℝ kelvinTerm)
      (fun p hp => by
        obtain ⟨h₁, h₂⟩ := hmem.mp hp
        exact ((kelvinTerm_contDiffAt (kelvinRadicand_pos h₁ h₂)).fderiv_right
          (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt one_ne_zero)
      (fun p hp => hbound p.1 p.2 (hmem.mp hp).1 (hmem.mp hp).2)
      (hmem.mpr ⟨ha,hz⟩) (hmem.mpr ⟨ha,hy⟩)
    simpa [Prod.norm_def] using h
  rw [kelvinTerm_spatial_derivative ha hy, kelvinTerm_spatial_derivative ha hz,
    ← ContinuousLinearMap.sub_comp]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have h := mul_le_mul hjoint
    (ContinuousLinearMap.norm_inr_le_one ℝ PhysicalSpace PhysicalSpace)
    (norm_nonneg _) (by positivity : 0 ≤ C * ‖y - z‖)
  simpa only [mul_one] using h

theorem kelvinWeighted_derivative_eq {m : ℕ} (q : Fin m → ℝ) (a : Fin m → PhysicalSpace)
    {y : PhysicalSpace} (ha : ∀ i, ‖a i‖ ≤ 2) (hy : ‖y‖ ≤ 1/8) :
    fderiv ℝ (kelvinWeighted q a) y = ∑ i, q i • fderiv ℝ (fun z => kelvinTerm (a i,z)) y := by
  have hs (i : Fin m) : DifferentiableAt ℝ (fun z => kelvinTerm (a i,z)) y :=
    ((kelvinTerm_contDiffAt (kelvinRadicand_pos (ha i) hy)).comp y
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by norm_num)
  exact (HasFDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => (hs i).hasFDerivAt.const_mul (q i))).fderiv

theorem exists_kelvinWeighted_derivative_lipschitz : ∃ C : ℝ, 0 < C ∧
    ∀ {m : ℕ} (q : Fin m → ℝ) (a : Fin m → PhysicalSpace) (y z : PhysicalSpace),
      (∀ i, ‖a i‖ ≤ 2) → ‖y‖ ≤ 1/8 → ‖z‖ ≤ 1/8 →
      ‖fderiv ℝ (kelvinWeighted q a) y - fderiv ℝ (kelvinWeighted q a) z‖ ≤
        C * (∑ i, |q i|) * ‖y-z‖ := by
  obtain ⟨C, hC, hbound⟩ := exists_kelvinTerm_spatial_lipschitz
  refine ⟨C, hC, ?_⟩
  intro m q a y z ha hy hz
  let D (i : Fin m) (x : PhysicalSpace) := fderiv ℝ (fun w => kelvinTerm (a i,w)) x
  rw [kelvinWeighted_derivative_eq _ _ ha hy, kelvinWeighted_derivative_eq _ _ ha hz,
    ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, ‖q i • D i y - q i • D i z‖ := norm_sum_le _ _
    _ ≤ ∑ i, |q i| * (C * ‖y-z‖) := by
      apply Finset.sum_le_sum
      intro i _
      rw [← smul_sub, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hbound (a i) y z (ha i) hy hz) (abs_nonneg _)
    _ = _ := by rw [← Finset.sum_mul]; ring

end MaxwellProbability

open Set MeasureTheory
open scoped ENNReal

namespace MaxwellProbability

noncomputable def siteProbe (q : ℝ) (a c u : PhysicalSpace) : PhysicalSpace :=
  q • coulombKernel (a - u) + c

theorem siteProbe_derivative (q : ℝ) {a u : PhysicalSpace} (c : PhysicalSpace) (hu : u ≠ a) :
    HasFDerivAt (siteProbe q a c) ((-q) • fderiv ℝ coulombKernel (a - u)) u := by
  have hg := (hasFDerivAt_id (𝕜 := ℝ) u).const_sub a
  have hz : a - u ≠ 0 := sub_ne_zero.mpr hu.symm
  have hk := (coulombKernel_derivative hz).differentiableAt.hasFDerivAt
  have hp := ((hk.comp u hg).const_smul q).add_const c
  let D := fderiv ℝ coulombKernel (a-u)
  have hp' : HasFDerivAt (siteProbe q a c)
      (q • (D.comp (-ContinuousLinearMap.id ℝ PhysicalSpace))) u := hp
  have hD : q • (D.comp (-ContinuousLinearMap.id ℝ PhysicalSpace)) = (-q) • D := by
    apply ContinuousLinearMap.ext
    intro v
    simp [neg_smul]
  exact hD ▸ hp'

theorem siteProbe_injOn {q : ℝ} (hq : q ≠ 0) (a c : PhysicalSpace) :
    InjOn (siteProbe q a c) {u | u ≠ a} := by
  intro u hu v hv h
  have hk := congrArg (fun w : PhysicalSpace => q⁻¹ • (w-c)) h
  have hk' : coulombKernel (a-u) = coulombKernel (a-v) := by
    simpa [siteProbe, smul_smul, inv_mul_cancel₀ hq] using hk
  have hinv := congrArg inverseCoulombKernel hk'
  rw [inverseCoulombKernel_apply (sub_ne_zero.mpr hu.symm),
      inverseCoulombKernel_apply (sub_ne_zero.mpr hv.symm)] at hinv
  exact (by simpa only [sub_sub_cancel] using congrArg (fun w : PhysicalSpace => a-w) hinv)

end MaxwellProbability

open Set Filter MeasureTheory
open scoped BigOperators ENNReal Topology

namespace MaxwellProbability

noncomputable def otherForce {n : ℕ} (q : Fin (n + 1) → ℝ) (j : Fin (n + 1))
    (a : Fin n → PhysicalSpace) (x : PhysicalSpace) : PhysicalSpace :=
  ∑ i, q (j.succAbove i) • coulombKernel (x - a i)

theorem force_insertNth_eq {n : ℕ} (q : Fin (n + 1) → ℝ) (j : Fin (n + 1))
    (a : Fin n → PhysicalSpace) (u x : PhysicalSpace) :
    force q (j.insertNth u a) x = q j • coulombKernel (x-u) + otherForce q j a x := by
  unfold force otherForce
  rw [Fin.sum_univ_succAbove _ j]
  simp [coulombKernel, div_eq_mul_inv, smul_smul]

noncomputable def recoveredSite {n : ℕ} (q : Fin (n + 1) → ℝ) (j : Fin (n + 1))
    (a : Fin n → PhysicalSpace) (x : PhysicalSpace) : PhysicalSpace :=
  x - inverseCoulombKernel ((q j)⁻¹ • (-otherForce q j a x))

theorem recoveredSite_eq_of_zero {n : ℕ} (q : Fin (n + 1) → ℝ) (j : Fin (n + 1))
    (a : Fin n → PhysicalSpace) {u x : PhysicalSpace} (hq : q j ≠ 0)
    (hx : x ≠ u) (hzero : force q (j.insertNth u a) x = 0) :
    recoveredSite q j a x = u := by
  rw [force_insertNth_eq] at hzero
  exact (pinnedSite_eq_of_balance hq hx hzero).symm

theorem otherForce_contDiffAt {n : ℕ} (q : Fin (n + 1) → ℝ) (j : Fin (n + 1))
    (a : Fin n → PhysicalSpace) {x : PhysicalSpace} (hx : ∀ i, x ≠ a i) :
    ContDiffAt ℝ 1 (otherForce q j a) x := by
  unfold otherForce
  apply ContDiffAt.sum
  intro i _
  have ho : ContDiffAt ℝ 1 (fun y : PhysicalSpace => y - a i) x :=
    contDiffAt_id.sub contDiffAt_const
  have hr := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hx i))
  have hn := ho.norm ℝ (sub_ne_zero.mpr (hx i))
  have hk : ContDiffAt ℝ 1 (fun y : PhysicalSpace => coulombKernel (y-a i)) x := by
    change ContDiffAt ℝ 1 (fun y : PhysicalSpace => (‖y-a i‖^3)⁻¹ • (y-a i)) x
    exact ((hn.pow 3).inv (pow_ne_zero 3 hr)).smul ho
  exact (contDiffAt_const (c := q (j.succAbove i))).smul hk

theorem recoveredSite_contDiffAt {n : ℕ} (q : Fin (n + 1) → ℝ) (j : Fin (n + 1))
    (a : Fin n → PhysicalSpace) {x : PhysicalSpace} (hq : q j ≠ 0)
    (hx : ∀ i, x ≠ a i) (hfield : otherForce q j a x ≠ 0) :
    ContDiffAt ℝ 1 (recoveredSite q j a) x := by
  have hc : ContDiffAt ℝ 1 (fun y => (q j)⁻¹ • (-otherForce q j a y)) x :=
    (contDiffAt_const (c := (q j)⁻¹)).smul (otherForce_contDiffAt q j a hx).neg
  have hnonzero : (q j)⁻¹ • (-otherForce q j a x) ≠ 0 :=
    smul_ne_zero (inv_ne_zero hq) (neg_ne_zero.mpr hfield)
  have hn := hc.norm ℝ hnonzero
  have hr : 0 < ‖(q j)⁻¹ • (-otherForce q j a x)‖ := norm_pos_iff.mpr hnonzero
  have hk : ContDiffAt ℝ 1
      (fun y : PhysicalSpace => inverseCoulombKernel ((q j)⁻¹ • (-otherForce q j a y))) x := by
    unfold inverseCoulombKernel
    exact ((hn.mul (hn.sqrt hr.ne')).inv (mul_ne_zero hr.ne' (Real.sqrt_pos.mpr hr).ne')).smul hc
  exact contDiffAt_id.sub hk

theorem force_recoveredSite_eq_zero {n : ℕ} (q : Fin (n + 1) → ℝ) (j : Fin (n + 1))
    (a : Fin n → PhysicalSpace) {x : PhysicalSpace} (hq : q j ≠ 0)
    (hfield : otherForce q j a x ≠ 0) : force q (j.insertNth (recoveredSite q j a x) a) x = 0 := by
  rw [force_insertNth_eq]
  exact balance_of_pinnedSite hq hfield

noncomputable def forceMovingSite {n : ℕ} (q : Fin (n + 1) → ℝ) (j : Fin (n + 1))
    (a : Fin n → PhysicalSpace) (p : PhysicalSpace × PhysicalSpace) : PhysicalSpace :=
  force q (j.insertNth p.2 a) p.1

theorem forceMovingSite_contDiffAt {n : ℕ} (q : Fin (n + 1) → ℝ) (j : Fin (n + 1))
    (a : Fin n → PhysicalSpace) {x u : PhysicalSpace} (hx : ∀ i, x ≠ a i)
    (hu : x ≠ u) : ContDiffAt ℝ 1 (forceMovingSite q j a) (x,u) := by
  have hxs : ContDiffAt ℝ 1 (fun p : PhysicalSpace × PhysicalSpace => p.1-p.2) (x,u) :=
    contDiffAt_fst.sub contDiffAt_snd
  have hc := (contDiffAt_coulombKernel (sub_ne_zero.mpr hu)).comp (x,u) hxs
  have ho := (otherForce_contDiffAt q j a hx).comp (x,u) contDiffAt_fst
  have heq : forceMovingSite q j a =
      fun p => q j • coulombKernel (p.1-p.2) + otherForce q j a p.1 :=
    funext fun p => force_insertNth_eq q j a p.2 p.1
  rw [heq]
  exact ((contDiffAt_const (c := q j)).smul hc).add ho

theorem forceMovingSite_partials {n : ℕ} (q : Fin (n + 1) → ℝ) (j : Fin (n + 1))
    (a : Fin n → PhysicalSpace) {x u : PhysicalSpace} (hx : ∀ i, x ≠ a i) (hu : x ≠ u) :
    let df := fderiv ℝ (forceMovingSite q j a) (x,u)
    df.comp (ContinuousLinearMap.inl ℝ PhysicalSpace PhysicalSpace) =
      fderiv ℝ (force q (j.insertNth u a)) x ∧
    df.comp (ContinuousLinearMap.inr ℝ PhysicalSpace PhysicalSpace) =
      (-q j) • fderiv ℝ coulombKernel (x-u) := by
  intro df
  have hf := ((forceMovingSite_contDiffAt q j a hx hu).differentiableAt one_ne_zero).hasFDerivAt
  have hl : HasFDerivAt (fun y : PhysicalSpace => (y,u))
      (ContinuousLinearMap.inl ℝ PhysicalSpace PhysicalSpace) x := by
    simpa [ContinuousLinearMap.inl] using (hasFDerivAt_id x).prodMk (hasFDerivAt_const u x)
  have hr : HasFDerivAt (fun w : PhysicalSpace => (x,w))
      (ContinuousLinearMap.inr ℝ PhysicalSpace PhysicalSpace) u := by
    simpa [ContinuousLinearMap.inr] using (hasFDerivAt_const x u).prodMk (hasFDerivAt_id u)
  constructor
  · exact (hf.comp x hl).fderiv.symm
  · have heq : forceMovingSite q j a ∘ (fun w => (x,w)) =
        siteProbe (q j) x (otherForce q j a x) :=
      funext fun w => force_insertNth_eq q j a w x
    rw [← (hf.comp u hr).fderiv, heq]
    exact (siteProbe_derivative (q j) (otherForce q j a x) hu.symm).fderiv

end MaxwellProbability

open scoped InnerProductSpace

namespace MaxwellProbability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Error term after separating the affine part of the inverted critical
point equation. All denominators depend only on the dipole magnitude. -/
noncomputable def kelvinBilinearCorrection (p : E) (d Q W : ℝ) (U y : E) : E :=
  let e := U - d • p
  let r := W - Q + ⟪y, U⟫_ℝ - 2 * d * ⟪p, y⟫_ℝ
  (r / (2*d)) • p - d⁻¹ • (⟪p,y⟫_ℝ • e - ⟪p,e⟫_ℝ • y)

theorem eq_with_kelvinBilinearCorrection (p y U : E) (d Q W : ℝ) (hd : d ≠ 0)
    (hp : ‖p‖ = 1) (hy : y ≠ 0) (hcrit : W • y + ‖y‖^2 • U = 0) :
    y + (Q / (2*d)) • p + kelvinBilinearCorrection p d Q W U y = 0 := by
  have hr : ‖y‖^2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hy)
  have hradial : W + ⟪y,U⟫_ℝ = 0 := by
    have h := congrArg (fun z : E => ⟪y,z⟫_ℝ) hcrit
    simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      inner_zero_right] at h
    refine (mul_eq_zero.mp ?_).resolve_left hr
    rw [mul_add, mul_comm (‖y‖^2) W]
    exact h
  have hU : U = (-(‖y‖^2)⁻¹ * W) • y := by
    have h := congrArg (fun z : E => (‖y‖^2)⁻¹ • z) (eq_neg_of_add_eq_zero_right hcrit)
    simpa [smul_smul, inv_mul_cancel₀ hr, neg_smul] using h
  have hcross : ⟪p,y⟫_ℝ • U = ⟪p,U⟫_ℝ • y := by
    rw [hU, real_inner_smul_right, smul_smul, mul_comm]
  let e := U - d • p
  have he : ⟪p,e⟫_ℝ = ⟪p,U⟫_ℝ - d := by
    simp [e, inner_sub_right, real_inner_smul_right, hp]
  have horth : ⟪p,y⟫_ℝ • e - ⟪p,e⟫_ℝ • y = d • (y - ⟪p,y⟫_ℝ • p) := by
    rw [he]
    change ⟪p,y⟫_ℝ • (U - d • p) - (⟪p,U⟫_ℝ - d) • y = d • (y - ⟪p,y⟫_ℝ • p)
    rw [smul_sub, sub_smul, smul_sub, hcross, smul_smul, smul_smul, mul_comm ⟪p,y⟫_ℝ d]
    abel
  let r := W - Q + ⟪y,U⟫_ℝ - 2*d*⟪p,y⟫_ℝ
  have hscalar : Q/(2*d) + r/(2*d) = -⟪p,y⟫_ℝ := by
    rw [← add_div, div_eq_iff (mul_ne_zero (by norm_num) hd)]
    dsimp [r]
    linear_combination hradial
  change y + (Q/(2*d)) • p + ((r/(2*d)) • p -
    d⁻¹ • (⟪p,y⟫_ℝ • e - ⟪p,e⟫_ℝ • y)) = 0
  rw [horth, smul_smul, inv_mul_cancel₀ hd, one_smul]
  calc
    _ = y + (Q/(2*d) + r/(2*d)) • p - (y-⟪p,y⟫_ℝ • p) := by rw [add_smul]; abel
    _ = _ := by rw [hscalar, neg_smul]; abel

end MaxwellProbability

open Set MeasureTheory
open scoped BigOperators ENNReal

namespace MaxwellProbability

theorem ballMass_eq_ofReal {r : ℝ} (hr : 0 ≤ r) :
    ballMass r = ENNReal.ofReal ((Real.pi * 4 / 3) * r^3) := by
  rw [ballMass, ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (pow_nonneg hr _)]
  congr 1
  ring

end MaxwellProbability

open Arxiv.«2607.27197» Filter Set InnerProductSpace
open scoped BigOperators ContDiff Gradient InnerProductSpace Topology

namespace MaxwellProbability

noncomputable def spatialInversion (y : PhysicalSpace) : PhysicalSpace :=
  (‖y‖^2)⁻¹ • y

theorem norm_spatialInversion {y : PhysicalSpace} (hy : y ≠ 0) :
    ‖spatialInversion y‖ = ‖y‖⁻¹ := by
  have hr := norm_pos_iff.mpr hy
  rw [spatialInversion, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  field_simp

theorem spatialInversion_ne_zero {y : PhysicalSpace} (hy : y ≠ 0) :
    spatialInversion y ≠ 0 := by
  apply norm_ne_zero_iff.mp
  rw [norm_spatialInversion hy]
  exact inv_ne_zero (norm_ne_zero_iff.mpr hy)

theorem spatialInversion_involutive : Function.Involutive spatialInversion := by
  intro y
  rcases eq_or_ne y 0 with rfl | hy
  · simp [spatialInversion]
  · change (‖spatialInversion y‖^2)⁻¹ • spatialInversion y = y
    rw [norm_spatialInversion hy, inv_pow, inv_inv]
    unfold spatialInversion
    rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr hy)), one_smul]

theorem differentiableAt_spatialInversion {y : PhysicalSpace} (hy : y ≠ 0) :
    DifferentiableAt ℝ spatialInversion y := by
  unfold spatialInversion
  exact ((differentiableAt_id.norm_sq ℝ).inv
    (pow_ne_zero _ (norm_ne_zero_iff.mpr hy))).smul differentiableAt_id

theorem norm_sub_spatialInversion {y : PhysicalSpace} (hy : y ≠ 0) (a : PhysicalSpace) :
    ‖spatialInversion y - a‖ = Real.sqrt (kelvinRadicand (a,y)) / ‖y‖ := by
  have hr := norm_pos_iff.mpr hy
  have hsq : ‖spatialInversion y - a‖^2 = kelvinRadicand (a,y) / ‖y‖^2 := by
    rw [norm_sub_sq_real, norm_spatialInversion hy]
    have hinner : ⟪spatialInversion y,a⟫_ℝ = (‖y‖^2)⁻¹ * ⟪a,y⟫_ℝ :=
      (real_inner_smul_left _ _ _).trans (congrArg _ (real_inner_comm a y))
    rw [hinner]
    unfold kelvinRadicand
    dsimp
    field_simp
  have h := congrArg Real.sqrt hsq
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_div' _ (sq_nonneg ‖y‖)] using h

theorem potential_spatialInversion {m : ℕ} (q : Fin m → ℝ) (a : Fin m → PhysicalSpace)
    {y : PhysicalSpace} (hy : y ≠ 0) :
    potential q a (spatialInversion y) = ‖y‖ * kelvinWeighted q a y := by
  unfold potential kelvinWeighted
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [dist_eq_norm, norm_sub_spatialInversion hy, kelvinTerm, div_div_eq_mul_div,
    div_eq_mul_inv]
  ring

theorem hasFDerivAt_norm_at_nonzero {y : PhysicalSpace} (hy : y ≠ 0) :
    HasFDerivAt (fun z : PhysicalSpace => ‖z‖) (‖y‖⁻¹ • innerSL ℝ y) y := by
  have hn := norm_ne_zero_iff.mpr hy
  have h := ((hasFDerivAt_id y).norm_sq).sqrt (pow_ne_zero 2 hn)
  convert! h using 1
  · funext z
    exact (Real.sqrt_sq (norm_nonneg z)).symm
  · simp only [id_eq, Real.sqrt_sq (norm_nonneg _), ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1
    field_simp [hn]
    <;> ring

/-- Every nonzero inverted equilibrium satisfies the Kelvin critical-point
equation used in the remote-root uniqueness argument. -/
theorem kelvin_critical_of_equilibrium {m : ℕ} (q : Fin m → ℝ) (a : Fin m → PhysicalSpace)
    {y : PhysicalSpace} (hy : y ≠ 0) (hsmall : ‖y‖ ≤ 1/8) (ha : ∀ i, ‖a i‖ ≤ 2)
    (heq : spatialInversion y ∈ equilibria q a) :
    kelvinWeighted q a y • y + ‖y‖^2 • ∇ (kelvinWeighted q a) y = 0 := by
  have hV : DifferentiableAt ℝ (potential q a) (spatialInversion y) := by
    apply DifferentiableAt.fun_sum
    intro i _
    have hne : spatialInversion y ≠ a i := fun h => heq.1 ⟨i,h.symm⟩
    exact (chargeDerivative (q i) (a i) (spatialInversion y) hne).differentiableAt
  have h0 : fderiv ℝ (potential q a) (spatialInversion y) = 0 := by
    rw [← toDual_gradient, heq.2, map_zero]
  have hP : HasFDerivAt (𝕜 := ℝ) (potential q a ∘ spatialInversion) 0 y := by
    simpa [h0] using hV.hasFDerivAt.comp y (differentiableAt_spatialInversion hy).hasFDerivAt
  have hlocal : potential q a ∘ spatialInversion =ᶠ[𝓝 y]
      fun z => ‖z‖ * kelvinWeighted q a z := by
    filter_upwards [isOpen_ne.mem_nhds hy] with z hz
    exact potential_spatialInversion q a hz
  have hW : DifferentiableAt ℝ (kelvinWeighted q a) y := by
    apply DifferentiableAt.fun_sum
    intro i _
    exact (((kelvinTerm_contDiffAt (kelvinRadicand_pos (ha i) hsmall)).comp y
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by norm_num)).const_mul _
  have hd := (hasFDerivAt_norm_at_nonzero hy).mul hW.hasFDerivAt
  have hd0 := hd.unique (hP.congr_of_eventuallyEq hlocal.symm)
  let W := kelvinWeighted q a y
  let U := ∇ (kelvinWeighted q a) y
  have hdual : fderiv ℝ (kelvinWeighted q a) y = innerSL ℝ U := by
    change fderiv ℝ (kelvinWeighted q a) y = (toDual ℝ PhysicalSpace) (∇ (kelvinWeighted q a) y)
    rw [toDual_gradient]
  have hvec : W • (‖y‖⁻¹ • y) + ‖y‖ • U = 0 := by
    let v := W • (‖y‖⁻¹ • y) + ‖y‖ • U
    change v = 0
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    have h := DFunLike.congr_fun hd0 v
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.zero_apply, hdual, innerSL_apply_apply, smul_eq_mul] at h
    change ⟪W • (‖y‖⁻¹ • y) + ‖y‖ • U, v⟫_ℝ = 0
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left]
    exact (add_comm _ _).trans h
  have hr := norm_ne_zero_iff.mpr hy
  have hs := congrArg (fun z : PhysicalSpace => ‖y‖ • z) hvec
  have hterm : ‖y‖ • (W • (‖y‖⁻¹ • y)) = W • y := by
    rw [smul_smul, smul_smul]
    congr 1
    field_simp
  change ‖y‖ • (W • (‖y‖⁻¹ • y) + ‖y‖ • U) = ‖y‖ • (0 : PhysicalSpace) at hs
  rw [smul_add, hterm, smul_smul, smul_zero, ← pow_two] at hs
  change W • y + ‖y‖^2 • U = 0
  exact hs

end MaxwellProbability

open Set Metric InnerProductSpace
open scoped BigOperators Gradient InnerProductSpace

namespace MaxwellProbability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem norm_smul_sub_smul_le (c d : ℝ) (u v : E) :
    ‖c • u - d • v‖ ≤ |c| * ‖u-v‖ + |c-d| * ‖v‖ := by
  have h : c • u - d • v = c • (u-v) + (c-d) • v := by
    rw [smul_sub, sub_smul]
    abel
  rw [h]
  exact (norm_add_le _ _).trans_eq (by simp [norm_smul, Real.norm_eq_abs])

private theorem abs_inner_sub_le (y z u v : E) :
    |⟪y,u⟫_ℝ - ⟪z,v⟫_ℝ| ≤ ‖y‖ * ‖u-v‖ + ‖y-z‖ * ‖v‖ := by
  have h : ⟪y,u⟫_ℝ - ⟪z,v⟫_ℝ = ⟪y,u-v⟫_ℝ + ⟪y-z,v⟫_ℝ := by
    simp only [inner_sub_left, inner_sub_right]
    ring
  rw [h]
  exact (abs_add_le ..).trans (add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _))

/-- Quantitative contraction estimate once the dipole is separated from
zero and the differentiated Kelvin remainder has an absolute bound. -/
theorem kelvinBilinearCorrection_norm_sub_le (p y z U V : E) (d Q Wy Wz H ρ : ℝ)
    (hd : 0 < d) (hp : ‖p‖ = 1) (hH : 0 ≤ H) (hρ : 0 ≤ ρ)
    (hy : ‖y‖ ≤ ρ) (hz : ‖z‖ ≤ ρ)
    (hU : ‖U - d • p‖ ≤ H*ρ) (hV : ‖V - d • p‖ ≤ H*ρ)
    (hUV : ‖U-V‖ ≤ H*‖y-z‖)
    (hW : |(Wy - d*⟪p,y⟫_ℝ) - (Wz - d*⟪p,z⟫_ℝ)| ≤ H*ρ*‖y-z‖) :
    ‖kelvinBilinearCorrection p d Q Wy U y - kelvinBilinearCorrection p d Q Wz V z‖ ≤
      (6*H*ρ/d)*‖y-z‖ := by
  let e := U - d • p
  let f := V - d • p
  let Δ := ‖y-z‖
  have hΔ : 0 ≤ Δ := norm_nonneg _
  have hef : ‖e-f‖ ≤ H*Δ := by
    convert hUV using 2
    dsimp [e,f]
    abel
  have hup : |⟪p,y⟫_ℝ| ≤ ρ := by
    simpa [hp] using (abs_real_inner_le_norm p y).trans
      (mul_le_mul_of_nonneg_left hy (norm_nonneg p))
  have hdiffp : |⟪p,y⟫_ℝ - ⟪p,z⟫_ℝ| ≤ Δ := by
    rw [← inner_sub_right]
    simpa [hp, Δ] using abs_real_inner_le_norm p (y-z)
  have hpe : |⟪p,e⟫_ℝ| ≤ H*ρ := by
    have h := (abs_real_inner_le_norm p e).trans (mul_le_mul_of_nonneg_left hU (norm_nonneg p))
    simpa [hp] using h
  have hpdiff : |⟪p,e⟫_ℝ - ⟪p,f⟫_ℝ| ≤ H*Δ := by
    rw [← inner_sub_right]
    simpa [hp] using (abs_real_inner_le_norm p (e-f)).trans
      (mul_le_mul_of_nonneg_left hef (by positivity))
  have h₁ : ‖⟪p,y⟫_ℝ • e - ⟪p,z⟫_ℝ • f‖ ≤ 2*H*ρ*Δ := calc
    _ ≤ _ := norm_smul_sub_smul_le _ _ _ _
    _ ≤ ρ*(H*Δ) + Δ*(H*ρ) := by gcongr
    _ = _ := by ring
  have h₂ : ‖⟪p,e⟫_ℝ • y - ⟪p,f⟫_ℝ • z‖ ≤ 2*H*ρ*Δ := calc
    _ ≤ _ := norm_smul_sub_smul_le _ _ _ _
    _ ≤ (H*ρ)*Δ + (H*Δ)*ρ := by gcongr
    _ = _ := by ring
  have h₃ : |⟪y,e⟫_ℝ - ⟪z,f⟫_ℝ| ≤ 2*H*ρ*Δ := calc
    _ ≤ _ := abs_inner_sub_le _ _ _ _
    _ ≤ ρ*(H*Δ) + Δ*(H*ρ) := by gcongr
    _ = _ := by ring
  let r := Wy - Q + ⟪y,U⟫_ℝ - 2*d*⟪p,y⟫_ℝ
  let s := Wz - Q + ⟪z,V⟫_ℝ - 2*d*⟪p,z⟫_ℝ
  have hrad : |r-s| ≤ 3*H*ρ*Δ := by
    have hsplit : r-s = ((Wy - d*⟪p,y⟫_ℝ) - (Wz - d*⟪p,z⟫_ℝ)) +
        (⟪y,e⟫_ℝ - ⟪z,f⟫_ℝ) := by
      simp only [r,s,e,f,inner_sub_right,real_inner_smul_right]
      rw [real_inner_comm y p, real_inner_comm z p]
      ring
    rw [hsplit]
    calc
      _ ≤ _ := abs_add_le _ _
      _ ≤ H*ρ*Δ + 2*H*ρ*Δ := add_le_add hW h₃
      _ = _ := by ring
  have hcross : ‖(⟪p,y⟫_ℝ • e - ⟪p,e⟫_ℝ • y) - (⟪p,z⟫_ℝ • f - ⟪p,f⟫_ℝ • z)‖ ≤
      4*H*ρ*Δ := by
    rw [sub_sub_sub_comm]
    exact (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))
  change ‖((r/(2*d)) • p - d⁻¹ • (⟪p,y⟫_ℝ • e - ⟪p,e⟫_ℝ • y)) -
    ((s/(2*d)) • p - d⁻¹ • (⟪p,z⟫_ℝ • f - ⟪p,f⟫_ℝ • z))‖ ≤ _
  rw [sub_sub_sub_comm, ← sub_smul, ← smul_sub, ← sub_div]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, hp, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_div, abs_of_pos (by positivity : 0 < 2*d), abs_of_pos (inv_pos.mpr hd)]
  calc
    _ ≤ 3*H*ρ*Δ/(2*d) + d⁻¹*(4*H*ρ*Δ) :=
      add_le_add (div_le_div_of_nonneg_right hrad (by positivity))
        (mul_le_mul_of_nonneg_left hcross (by positivity))
    _ ≤ _ := by
      have hnonneg : 0 ≤ H*ρ*Δ := by positivity
      field_simp
      <;> nlinarith

end MaxwellProbability

open Arxiv.«2607.27197» Set Metric InnerProductSpace
open scoped BigOperators Gradient InnerProductSpace

namespace MaxwellProbability

private theorem kelvinWeighted_differentiableAt {m : ℕ} (q : Fin m → ℝ)
    (a : Fin m → PhysicalSpace) {y : PhysicalSpace}
    (ha : ∀ i, ‖a i‖ ≤ 2) (hy : ‖y‖ ≤ 1/8) :
    DifferentiableAt ℝ (kelvinWeighted q a) y := by
  apply DifferentiableAt.fun_sum
  intro i _
  exact (((kelvinTerm_contDiffAt (kelvinRadicand_pos (ha i) hy)).comp y
    (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by norm_num)).const_mul _

/-- Provided the dipole is not too small, at most one equilibrium lies
outside a radius inversely proportional to the dipole threshold. -/
theorem exists_remote_equilibria_encard_le_one :
    ∃ B : ℝ, 8 ≤ B ∧ ∀ {m : ℕ} (q : Fin m → ℝ) (a : Fin m → PhysicalSpace),
      (∀ i, ‖a i‖ ≤ 2) → (0 < ∑ i, |q i|) → ∀ {η : ℝ}, 0 < η → η ≤ 1 →
      η * (∑ i, |q i|) ≤ ‖firstMoment q a‖ →
      {x | x ∈ equilibria q a ∧ B/η ≤ ‖x‖}.encard ≤ 1 := by
  obtain ⟨C,hC,hLip⟩ := exists_kelvinWeighted_derivative_lipschitz
  let B : ℝ := max 8 (12*C)
  have hB : 8 ≤ B := le_max_left _ _
  have hB' : 12*C ≤ B := le_max_right _ _
  have hBp : 0 < B := by linarith
  refine ⟨B,hB,?_⟩
  intro m q a ha hM η hη hη₁ hfirst
  let W := kelvinWeighted q a
  let U := ∇ W
  let P := firstMoment q a
  let Q := ∑ i, q i
  let M := ∑ i, |q i|
  let d := ‖P‖
  let ρ := η/B
  let H := C*M
  have hd : 0 < d := (mul_pos hη hM).trans_le hfirst
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hH : 0 < H := by dsimp [H]; positivity
  have hρ₈ : ρ ≤ 1/8 := (div_le_div_of_nonneg_right hη₁ hBp.le).trans
    (div_le_div_of_nonneg_left zero_le_one (by norm_num) hB)
  let p := d⁻¹ • P
  have hp0 : d • p = P := by dsimp [p]; rw [smul_smul, mul_inv_cancel₀ hd.ne', one_smul]
  have hp : ‖p‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd)]
    exact inv_mul_cancel₀ hd.ne'
  have hU₀ : U 0 = P := by
    apply (toDual ℝ PhysicalSpace).injective
    change (toDual ℝ PhysicalSpace) (∇ W 0) = innerSL ℝ P
    rw [toDual_gradient]
    exact (kelvinWeighted_derivative_zero q a).fderiv
  have hUlip {y z : PhysicalSpace} (hy : ‖y‖ ≤ ρ) (hz : ‖z‖ ≤ ρ) :
      ‖U y-U z‖ ≤ H*‖y-z‖ := by
    rw [← (toDual ℝ PhysicalSpace).norm_map, map_sub, toDual_gradient, toDual_gradient]
    exact hLip q a y z ha (hy.trans hρ₈) (hz.trans hρ₈)
  have hU {y : PhysicalSpace} (hy : ‖y‖ ≤ ρ) : ‖U y-P‖ ≤ H*ρ := by
    have h := hUlip hy (y := y) (z := 0) (by simpa using hρ.le)
    rw [hU₀, sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left hy hH.le)
  let rem := fun z : PhysicalSpace => W z - innerSL ℝ P z
  have hdiff {z : PhysicalSpace} (hz : ‖z‖ ≤ ρ) :
      HasFDerivAt rem (fderiv ℝ W z - innerSL ℝ P) z :=
    ((kelvinWeighted_differentiableAt q a ha (hz.trans hρ₈)).hasFDerivAt.sub
      ((innerSL ℝ P).hasFDerivAt))
  have hrem {y z : PhysicalSpace} (hy : ‖y‖ ≤ ρ) (hz : ‖z‖ ≤ ρ) :
      |(W y - d*⟪p,y⟫_ℝ) - (W z - d*⟪p,z⟫_ℝ)| ≤ H*ρ*‖y-z‖ := by
    have hmem {v : PhysicalSpace} : v ∈ closedBall (0 : PhysicalSpace) ρ ↔ ‖v‖ ≤ ρ := by
      simp [mem_closedBall, dist_zero_right]
    have h := (convex_closedBall (0 : PhysicalSpace) ρ).norm_image_sub_le_of_norm_fderiv_le
      (𝕜 := ℝ) (fun v hv => (hdiff (hmem.mp hv)).differentiableAt)
      (fun v hv => by
        rw [(hdiff (hmem.mp hv)).fderiv, ← toDual_gradient]
        change ‖(toDual ℝ PhysicalSpace) (U v) - (toDual ℝ PhysicalSpace) P‖ ≤ H*ρ
        rw [← map_sub, (toDual ℝ PhysicalSpace).norm_map]
        exact hU (hmem.mp hv))
      (hmem.mpr hz) (hmem.mpr hy)
    have hlinear (v : PhysicalSpace) : innerSL ℝ P v = d*⟪p,v⟫_ℝ := by
      change ⟪P,v⟫_ℝ = _
      rw [← hp0, real_inner_smul_left]
    simpa only [rem, hlinear, Real.norm_eq_abs] using h
  have hsmallK : 6*H*ρ/d < 1 := by
    have hx : 6*C < B := by linarith
    apply (div_lt_iff₀ hd).2
    calc
      _ = (6*C/B)*(η*M) := by dsimp [H,ρ]; ring
      _ < 1*(η*M) := mul_lt_mul_of_pos_right ((div_lt_iff₀ hBp).2 (by simpa using hx))
        (mul_pos hη hM)
      _ ≤ _ := by simpa using hfirst
  rw [Set.encard_le_one_iff]
  rintro x z ⟨hx,hxr⟩ ⟨hz,hzr⟩
  have hinv {v : PhysicalSpace} (hv : B/η ≤ ‖v‖) :
      spatialInversion v ≠ 0 ∧ ‖spatialInversion v‖ ≤ ρ := by
    have hnorm := (div_pos hBp hη).trans_le hv
    have hn := norm_pos_iff.mp hnorm
    refine ⟨spatialInversion_ne_zero hn, ?_⟩
    rw [norm_spatialInversion hn, inv_eq_one_div, show ρ = 1/(B/η) by dsimp [ρ]; field_simp]
    exact one_div_le_one_div_of_le (div_pos hBp hη) hv
  obtain ⟨hy₁,hy₂⟩ := hinv hxr
  obtain ⟨hz₁,hz₂⟩ := hinv hzr
  let y := spatialInversion x
  let w := spatialInversion z
  have hcrit (t : PhysicalSpace) (ht : t ≠ 0) (htρ : ‖t‖ ≤ ρ)
      (heq : spatialInversion t ∈ equilibria q a) :
      t + (Q/(2*d)) • p + kelvinBilinearCorrection p d Q (W t) (U t) t = 0 :=
    eq_with_kelvinBilinearCorrection p t (U t) d Q (W t) hd.ne' hp ht
      (kelvin_critical_of_equilibrium q a ht (htρ.trans hρ₈) ha heq)
  have hequal : y = w := by
    apply eq_of_small_correction hsmallK
    · apply kelvinBilinearCorrection_norm_sub_le p y w (U y) (U w) d Q (W y) (W w) H ρ
        hd hp hH.le hρ.le hy₂ hz₂
      · simpa only [hp0] using hU hy₂
      · simpa only [hp0] using hU hz₂
      · exact hUlip hy₂ hz₂
      · exact hrem hy₂ hz₂
    · exact hcrit y hy₁ hy₂ (by change spatialInversion (spatialInversion x) ∈ _; rwa [spatialInversion_involutive x])
    · exact hcrit w hz₁ hz₂ (by change spatialInversion (spatialInversion z) ∈ _; rwa [spatialInversion_involutive z])
  exact spatialInversion_involutive.injective hequal

end MaxwellProbability
open Arxiv.«2607.27197» Set MeasureTheory
open scoped BigOperators ENNReal

namespace MaxwellProbability

theorem norm_site_le_two {a : PhysicalSpace} (ha : a ∈ physicalCube) :
    ‖a‖ ≤ 2 := by
  have hz : (0 : PhysicalSpace) ∈ physicalCube := by
    intro i _
    simp
  simpa only [sub_zero] using norm_sub_le_two_of_mem_physicalCube ha hz

end MaxwellProbability

end

section
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Arxiv.2607.27197.maxwell_conjecture.variants.polynomial_bound.R2.H2.R2.H2.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Arxiv.2607.27197.maxwell_conjecture.variants.polynomial_bound.R2.H2.R1.H1.lean (via LTS Wiki)
/- The deterministic count is the accepted proof in the Left to Solve pull request #64583. -/

/-!
# A cubic conditioning bound for Coulomb equilibria

Assign every sample point to a regular zero in a nearest-site radius chart.
At most n² charts are needed, with weighted degree linear in the precision
parameter. A pure-power perturbation and interpolation give a cubic root
count per chart.
-/

/-
# Separate local approximation from the algebraic root count

For a prescribed Hessian margin, the nearest-site construction has at most
n² choices of center and active subset. The analytic step assigns a finite
sample to regular zeros of polynomial fields restricted to one radius graph.
The algebraic step bounds any finite set of those regular zeros by perturbing
the three spatial equations with pure powers. The radius equation replaces
the square of the radius variable by a spatial quadratic. With weight two
on the radius and weight one on space all four replacements decrease weight.
-/

namespace OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H1_R1
open Arxiv.«2607.27197»

/-- A conditioned sample is accounted for by regular zeros on at most n²
one-radius polynomial charts. The weighted degree is linear in L+1. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ (n : ℕ), 0 < n → ∀ (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3)),
    Function.Injective a → (∀ j, q j ≠ 0) → ∀ (L : ℕ) (T : Finset (EuclideanSpace ℝ (Fin 3))),
    (∀ x ∈ T, x ∈ equilibria q a) →
    (∀ x ∈ T, let F := fun y : EuclideanSpace ℝ (Fin 3) =>
        ∑ j, (q j / ‖y - a j‖ ^ 3) • (y - a j)
      let A := ∑ j, |q j| / ‖x - a j‖ ^ 2
      ∀ (v : EuclideanSpace ℝ (Fin 3)) (j : Fin n),
        A * ‖v‖ ≤ (2 : ℝ) ^ L * ‖x - a j‖ * ‖fderiv ℝ F x v‖) →
    ∃ (a' : Fin (n^2) → EuclideanSpace ℝ (Fin 3))
      (p' : Fin (n^2) → Fin 3 → MvPolynomial (Fin 1 ⊕ Fin 3) ℝ) (S : Fin (n^2) → Finset (EuclideanSpace ℝ (Fin 3))),
      T.card ≤ ∑ i, (S i).card ∧ ∀ i,
        (∀ k u, u ∈ (p' i k).support →
          Finsupp.weight (Sum.elim (fun _ : Fin 1 => 2) (fun _ : Fin 3 => 1)) u < B*(L+1)) ∧
        (∀ x ∈ S i, let F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun y =>
          WithLp.toLp 2 (fun k => MvPolynomial.eval
            (Sum.elim (fun _ : Fin 1 => ‖y-a' i‖) (fun j => y j)) (p' i k))
        ContDiffAt ℝ 1 F x ∧ F x = 0 ∧ (fderiv ℝ F x).IsInvertible)

/-- The pure-power bound for a finite collection of regular roots on a
single radius graph. Extra singular or positive-dimensional components
elsewhere in the same system are allowed. -/
def H2 : Prop :=
  ∀ (D : ℕ) (a : EuclideanSpace ℝ (Fin 3)) (p : Fin 3 → MvPolynomial (Fin 1 ⊕ Fin 3) ℝ) (S : Finset (EuclideanSpace ℝ (Fin 3))),
    (∀ k u, u ∈ (p k).support →
      Finsupp.weight (Sum.elim (fun _ : Fin 1 => 2) (fun _ : Fin 3 => 1)) u < D) →
    (∀ x ∈ S, let F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun y =>
          WithLp.toLp 2 (fun k => MvPolynomial.eval
            (Sum.elim (fun _ : Fin 1 => ‖y-a‖) (fun j => y j)) (p k))
        ContDiffAt ℝ 1 F x ∧ F x = 0 ∧ (fderiv ℝ F x).IsInvertible) → S.card ≤ 2*D^3

theorem main : H1 → H2 → OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1.H1 := by
  rintro ⟨B, hcharts⟩ hroot
  refine ⟨2*B^3, ?_⟩
  intro n hn q a ha hq L T hT hgood
  obtain ⟨b, p, S, hsum, hs⟩ := hcharts n hn q a ha hq L T hT hgood
  calc
    T.card ≤ ∑ i, (S i).card := hsum
    _ ≤ ∑ _i : Fin (n^2), 2*(B*(L+1))^3 := Finset.sum_le_sum fun i _ =>
      hroot (B*(L+1)) (b i) (p i) (S i) (hs i).1 (hs i).2
    _ = 2*B^3*n^2*(L+1)^3 := by simp [mul_pow]; ring

end OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H1_R1

section

/-
# Conditioned Maxwell equilibria on one-radius charts

Polynomial approximation and a local fixed-point argument move finite
samples of equilibria to regular zeros of polynomial force fields on
nearest-site radius graphs. At most a quadratic number of chart labels
is required. Each chart has weight degree linear in the requested
binary precision.
-/

/- Source component: MaxwellBrouwer. -/
section

/- The finite-dimensional Brouwer theorem, extracted from the licensed project proof. -/

/-
Brouwer and Kakutani fixed-point theorems, adapted from harfe/fixed-point-theorems-lean4,
commit 0684d5803ab318f7c02b0878928bc0cd0d655d9d.

Copyright (c) 2026 harfe

Permission is hereby granted, free of charge, to any person obtaining a copy of this software and associated documentation files (the "Software"), to deal in the Software without restriction, including without limitation the rights to use, copy, modify, merge, publish, distribute, sublicense, and/or sell copies of the Software, and to permit persons to whom the Software is furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.
-/

namespace MaxwellBrouwer

section

open Classical

/-
The Cubical Sperner's Lemma.
We mostly follow Kuhn 1960 "Some Combinatorial Lemmas in Topology"
-/

structure SpernerCube where
  n : ℕ
  p : ℕ
  RL : (Fin n → Fin (p+1)) → ℕ
  rl_proper : ∀ (I: Fin n → Fin (p+1) ), RL I ≤ n ∧
      ∀ (k : Fin n), (I k = 0 → RL I ≠ k.1) ∧ (I k = p → RL I ≤ k.1)

namespace SpernerCube

def G (SC : SpernerCube) := Fin SC.n → Fin (SC.p+1)

instance Gfin (SC : SpernerCube): Fintype SC.G := by {
  exact Pi.instFintype
}

end SpernerCube

variable (SC : SpernerCube)
variable {n1 : ℕ}
variable {hn1 : n1 + 1 = SC.n}

def simplex (m:ℕ ) (I : Fin (m+1)→ SC.G) := Function.Injective I
    ∧ ∀ i < m, ∀ j : Fin SC.n, (I (Fin.ofNat _ i) j).1 ≤ (I (Fin.ofNat _ (i+1)) j).1
    ∧ (I (Fin.last m) j).1 ≤ (I 0 j).1 + 1

def complete_simplex (m:ℕ ) (I : Fin (m+1) → SC.G ) := simplex SC m I
    ∧ Set.range (fun (i:Fin (m+1))↦ SC.RL (I i)) = {j : ℕ | j ≤ m}

def is_face I J :=
    simplex SC n1 I ∧ simplex SC SC.n J ∧ Set.range I ⊆ Set.range J

def is_boundary_face I := ∃! J, @is_face SC n1 I J

def complete_boundary_face I := is_boundary_face SC I ∧ complete_simplex SC n1 I

def case_A (I : Fin (n1 +1) → SC.G) := ∃ j, ∀ k, I k j = 0

def case_B (I : Fin (n1 +1) → SC.G) := ∃ j, ∀ k, I k j = Fin.last SC.p

def case_C (I : Fin (n1 +1) → SC.G) :=
    ∃ j, ∃ (q : Fin (SC.p + 1)), (q ≠ 0 ∧ q ≠ Fin.last SC.p ) ∧ ∀ k, I k j = q

def case_D (I : Fin (n1 +1) → SC.G) := ∀ j, ∀ q, ∃ k,I k j ≠ q

lemma one_of_ABCD (I : Fin (n1 +1) → SC.G) :
    case_A SC I ∨ case_B SC I ∨ case_C SC I ∨ case_D SC I := by {
  by_cases h1 : case_D SC I
  exact Or.inr (Or.inr (Or.inr h1))
  unfold case_D at h1
  push Not at h1
  obtain ⟨j , ⟨ q, h2 ⟩⟩ := h1
  by_cases q0 : q = 0
  {
    apply Or.inl
    use j
    rwa [← q0]
  }
  by_cases qp : q = Fin.last SC.p
  {
    apply Or.inr (Or.inl _)
    use j
    intro k
    rwa [h2 k]
  }
  suffices h3 : case_C SC I by {
    simp only [h3, true_or, or_true]
  }
  use j, q
}

section simplex_properties

lemma monotone_1_of_simplex {m:ℕ } (I : Fin (m+1)→ SC.G) (hs : simplex SC m I) (i1 i2 : Fin (m+1))
    (h1 : i1 ≤ i2) : ∀ j, I i1 j ≤ I i2 j := by {
  intro j
  let f := fun i ↦ I i j
  have h2 := @Fin.monotone_iff_le_succ m _ _ f
  suffices h3 : Monotone f by exact (h3 h1)
  rw [h2]
  clear i1 i2 h1
  intro i1
  have h3 := (hs.2 i1.1 i1.2 j).1
  simp only [Fin.val_fin_le] at h3
  convert h3 <;> ext <;> simp [Fin.ofNat_eq_cast, Nat.mod_eq_of_lt]
}

lemma monotone_2_of_simplex {m:ℕ } (I : Fin (m+1)→ SC.G) (hs : simplex SC m I) (i1 i2 : Fin (m+1)) :
    i1 ≤ i2 ↔ ∀ j, I i1 j ≤ I i2 j := by {
  apply Iff.intro
  {
    intro h1 j
    apply monotone_1_of_simplex _ I hs i1 i2 h1
  }
  {
    intro h1
    by_contra h2
    have h3 : i1 ≠ i2 := ne_of_not_le h2
    apply h3
    apply hs.1
    apply funext
    intro j
    apply le_antisymm (h1 j)
    apply monotone_1_of_simplex _ _ hs i2 i1 (le_of_not_ge h2)
  }
}

lemma last_of_simplex {m: ℕ} I (hs : simplex SC m I) j :
    (I (Fin.last m) j).1 ≤ (I 0 j).1 + 1 := by {
  cases m
  simp only [Fin.last_zero, Fin.isValue, le_add_iff_nonneg_right, zero_le]
  rename_i m
  have h3 : 0 < m + 1 := by omega
  exact (hs.2 0 h3 j).2
}

lemma le_add_one_of_simplex {m: ℕ} I (hs : simplex SC m I) (i1 i2 : Fin (m+1)) j :
    (I i1 j).1 ≤ (I i2 j).1 + 1 := by {
  have h1 := last_of_simplex SC I hs j
  apply le_trans _ (le_trans h1 _)
  apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last i1)
  apply Nat.add_le_add_right
  apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le i2)
}

end simplex_properties

lemma p_ne_zero_of_cube {hn1 : n1 + 1 = SC.n}: Fin.last SC.p ≠ 0 := by {
  simp only [ne_eq, Fin.last_eq_zero_iff]
  intro h1
  let v : Fin SC.n → Fin (SC.p + 1) := fun _ ↦ 0
  have h3 : NeZero SC.n := by {
    rw [←hn1]
    exact instNeZeroNatHAdd_1
  }
  have h4 : v 0 = 0 := by {rfl}
  have h2 := (SC.rl_proper v).2 0
  simp only [Fin.val_zero, ne_eq, h1, Fin.val_eq_zero_iff, nonpos_iff_eq_zero] at h2
  exact h2.1 h4 (h2.2 h4)
}

section simplex_child

def insert_index (j : Fin (SC.n+1)) (a: Fin (n1 +1 )) : Fin (SC.n+1) :=
{ val := if a.val < j.val then a.val else a.val+1,
  isLt := by {
    by_cases hlt : a.val < j.val
    {
      simp only [hlt, ↓reduceIte]
      exact Nat.lt_trans hlt j.2
    }
    {
      simp only [hlt, ↓reduceIte, add_lt_add_iff_right]
      rw [← hn1]
      exact a.2
    }
} }

def delete_vertex (j: Fin (SC.n+1)) (I : Fin (SC.n+1)→ SC.G) : Fin (n1 + 1) → SC.G :=
  fun a ↦ I (@insert_index SC n1 hn1 j a)

lemma insert_index_ne j a : @insert_index SC n1 hn1 j a ≠ j := by {
  apply Fin.ne_of_val_ne
  unfold insert_index
  by_cases hlt : a.val < j.val
  {
    simp only [hlt, ↓reduceIte]
    omega
  }
  {
    simp only [hlt, ↓reduceIte, ne_eq]
    omega
  }
}

lemma almost_surjective_of_insert_index (j : Fin (SC.n+1)) (a : Fin (SC.n+1)) (h : a ≠ j)
    : ∃ k : Fin (n1 + 1) , a = @insert_index SC n1 hn1 j k := by {
  unfold insert_index
  by_cases hlt : a.1 < j.1
  {
    use (Fin.ofNat _ a.1)
    have h2 : a.1 = (Fin.ofNat (n1 + 1) a.1) := by {
      rw [Fin.ofNat_eq_cast, Fin.val_cast_of_lt]
      rw [hn1]
      apply lt_of_lt_of_le hlt
      exact Fin.is_le j
    }
    simp only [← h2, hlt]
    rfl
  }
  {
    have h2 : j.1 < a.1 := by {
      have := Fin.val_ne_of_ne (id (Ne.symm h))
      omega
    }
    let a1 := a.1 - 1
    have h3 : a1 + 1 = a.1 := by {
      show a.1 - 1 + 1 = a.1
      omega
    }
    let a1f := Fin.ofNat (n1 + 1) a1
    use a1f
    ext
    have h4 : a1 < n1 +1 := by {
      have h5 := a.2
      show a.1 - 1 < n1 + 1
      omega
    }
    have h6 : a1f.1 = a1 := by {
      unfold a1f
      simp only [Fin.ofNat_eq_cast, Fin.val_natCast, Nat.mod_succ_eq_iff_lt, Nat.succ_eq_add_one]
      exact h4
    }
    have h5 : ¬ (a1f < j.1) := by {
      simp only [not_lt, h6]
      show j.1 ≤ a.1 - 1
      omega
    }
    simp only [h5, ↓reduceIte]
    rw [← h3, h6]
  }
}

lemma insert_index_strict_mono j : StrictMono (@insert_index SC n1 hn1 j) := by {
  intro a b h1
  have h2 : a.1 < b.1 := by {exact h1}
  have h21 : a.1 < b.1 + 1 := by omega
  unfold insert_index
  by_cases h3 : a.1 < j.1
  {
    by_cases h4 : b.1 < j.1
    repeat {
      simp only [h3, ↓reduceIte, h4, Fin.mk_lt_mk, Fin.val_fin_lt, gt_iff_lt]
      assumption
    }
  }
  {
    by_cases h4 : b.1 < j.1
    {
      simp only [h3, ↓reduceIte, h4, Fin.mk_lt_mk, gt_iff_lt]
      omega
    }
    {
      simp only [h3, ↓reduceIte, h4, Fin.mk_lt_mk, gt_iff_lt]
      omega
    }
  }
}

lemma insert_index_inj j : Function.Injective (@insert_index SC n1 hn1 j) := by {
  apply StrictMono.injective
  apply insert_index_strict_mono
}

lemma delete_vertex_inj J {hs : simplex SC SC.n J} i1 i2
    (h1 : @delete_vertex SC n1 hn1 i1 J = @delete_vertex SC n1 hn1 i2 J ) : i1 = i2 := by {
  by_contra h2
  obtain ⟨k, h3 ⟩ := @almost_surjective_of_insert_index SC n1 hn1 i2 i1 h2
  apply @insert_index_ne SC n1 hn1 i1 k
  apply hs.1
  nth_rewrite 2 [h3]
  exact (congrFun h1) k
}

lemma delete_vertex_simplex J {hs : simplex SC SC.n J} i :
    simplex SC n1 (@delete_vertex SC n1 hn1 i J) := by {
  apply And.intro
  {
    intro k1 k2 h2
    apply insert_index_inj SC i
    apply hs.1 h2
  }
  {
    intro i2 hi2 j
    unfold delete_vertex
    apply And.intro
    {
      apply monotone_1_of_simplex SC J hs
      rw [StrictMono.le_iff_le]
      {
        simp only [Fin.ofNat_eq_cast]
        apply Fin.natCast_mono hi2
        exact Nat.le_add_right i2 1
      }
      apply insert_index_strict_mono
    }
    apply le_add_one_of_simplex SC J hs
  }
}

lemma delete_vertex_is_face J {hs : simplex SC SC.n J} i :
    is_face SC (@delete_vertex SC n1 hn1 i J) J := by {
  apply And.intro
  {
    apply delete_vertex_simplex
    exact hs
  }
  {
    apply And.intro hs
    intro c hc
    obtain ⟨ i2, hi2 ⟩ := hc
    use @insert_index SC n1 hn1 i i2
    exact hi2
  }
}

lemma is_id_of_strict_mono (m: ℕ ) (f : Fin m → Fin m) (hsm : StrictMono f)
    : ∀ k, f k = k := by {
  suffices h1 : ∀ (a : ℕ), ∀ k, k.1 < a → f k = k by {
    intro k
    exact h1 m k k.2
  }
  intro a
  induction' a with a ha
  {
    intro k h1
    omega
  }
  {
    have h1 : Function.Injective f := by {exact StrictMono.injective hsm}
    have h2 : Function.Surjective f := Finite.surjective_of_injective h1
    intro k hk
    have h3 j : j < k → f j = j := by {
      intro hj
      apply ha
      omega
    }
    by_cases h4 : f k < k
    apply h1 (h3 (f k) h4)
    simp only [not_lt] at h4
    apply le_antisymm _ h4
    obtain ⟨l, h9⟩ := h2 k
    suffices h8 : k ≤ l by {rwa [← hsm.le_iff_le, h9] at h8}
    by_contra! h6
    have h7 := h3 l h6
    rw [h9] at h7
    rw [h7] at h6
    exact (lt_self_iff_false l).mp h6
  }
}

lemma is_insert_index_of_strict_mono f (hsm : StrictMono f)
    : ∃ j, f = @insert_index SC n1 hn1 j := by {
  have h31 : Function.Injective f := by {exact hsm.injective}
  have hns : ∃ j, ∀ i, f i ≠ j := by {
    by_contra! h1
    have h2 : Function.Surjective f := by {exact h1 }
    have h5 : Function.Bijective f :=  And.intro h31 h2
    have h4 := Nat.card_eq_of_bijective f h5
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.add_right_cancel_iff] at h4
    rw [h4] at hn1
    simp only [Nat.add_eq_left, one_ne_zero] at hn1
  }
  obtain ⟨ j, hj⟩ := hns
  use j
  have h1 : ∀ k1, ∃ k2, f k1 = @insert_index SC n1 hn1 j k2 := by {
    intro k1
    apply almost_surjective_of_insert_index
    exact hj k1
  }
  obtain ⟨g, hg⟩ := axiomOfChoice h1
  have h2 : StrictMono g := by {
    intro k1 k2
    contrapose!
    intro h4
    rw [←hsm.le_iff_le, hg k1, hg k2]
    have h5 := @insert_index_strict_mono SC n1 hn1 j
    rw [h5.le_iff_le]
    exact h4
  }
  have h3 := is_id_of_strict_mono _ g h2
  ext1 k
  rw [hg k, h3 k]
}

lemma child_simplex_char (I : Fin (n1 +1) → SC.G) J {hs : simplex SC SC.n J}
    : is_face SC I J ↔ ∃ i, I = @delete_vertex SC n1 hn1 i J := by {
  apply Iff.intro
  {
    intro h1
    have h2 : ∃ (f : Fin (n1+1) → Fin (SC.n+1)), ∀ k, I k = J (f k) := by {
      have h2 := h1.2.2
      have h3 : ∀ k, ∃ j, I k = J j := by {
        intro k
        have h4 : I k ∈ Set.range I := by {
          exact Set.mem_range_self k
        }
        have h3 := h2 h4
        obtain ⟨j, hj⟩ := h2 h4
        use j
        exact hj.symm
      }
      apply axiom_of_choice h3
    }
    obtain ⟨f, hf ⟩ := h2
    have h31 : Function.Injective f := by {
      intro k1 k2 h2
      apply h1.1.1
      rw [hf k1, hf k2, h2]
    }
    have h3 : StrictMono f := by {
      apply Monotone.strictMono_of_injective _ h31
      intro k1 k2 h2
      rw [monotone_2_of_simplex SC J hs]
      rw [← hf k1, ← hf k2]
      rwa [←monotone_2_of_simplex SC I h1.1]
    }
    obtain ⟨j, hj⟩ := is_insert_index_of_strict_mono SC f h3
    use j
    ext k
    unfold delete_vertex
    rw [hf k, hj]
  }
  {
    intro h1
    obtain ⟨ i, hi⟩ := h1
    rw [hi]
    apply @delete_vertex_is_face SC _ _ J hs
  }
}

end simplex_child

section cases_ABCD

lemma insert_vertex I (v : SC.G) j :
    ∃ J, I = @delete_vertex SC n1 hn1 j J ∧ J j = v := by {
  have h1 : ∀ j2, ∃ w, (j2 = j → w = v)
      ∧ ∀ i, @insert_index SC n1 hn1 j i = j2 → I i = w := by {
    intro j2
    by_cases h1 : j2 = j
    {
      use v
      simp only [implies_true, true_and]
      intro i
      have h3 : @insert_index SC n1 hn1 j i ≠ j := by {apply insert_index_ne}
      simp only [h1, h3, IsEmpty.forall_iff]
    }
    {
      have h3 : ∃ i, j2 = @insert_index SC n1 hn1 j i := by {
        apply almost_surjective_of_insert_index
        exact h1
      }
      obtain ⟨ i, hi⟩ := h3
      use (I i)
      simp only [h1, IsEmpty.forall_iff, true_and]
      intro i2 h2
      congr!
      apply insert_index_inj SC j
      rw [h2, hi]
    }
  }
  obtain ⟨J, h2⟩ := axiomOfChoice h1
  use J
  apply And.intro
  {
    ext i
    exact (h2 (@insert_index SC n1 hn1 j i)).2 i rfl
  }
  exact (h2 j).1 rfl
}

lemma surround_index (j : Fin (SC.n + 1)) (i : Fin (n1 + 1)) (hij : i.1 + 1 = j.1 )
    (hj1 : j ≠ Fin.last SC.n): ((@insert_index SC n1 hn1 j i).1 + 1 = j.1
    ∧ j.1 + 1 = @insert_index SC n1 hn1 j (i+1)) := by {
  unfold insert_index
  have h2 : i.1 < j.1 := by omega
  have h3 : (i+1).1 = i.1 + 1 := by {
    refine Fin.val_add_one_of_lt ?_
    simp only [Nat.succ_eq_add_one]
    show i.1 < n1
    have h6 := Fin.val_lt_last hj1
    omega
  }
  apply And.intro
  {
    simp only [h2, ↓reduceIte]
    exact hij
  }
  simp only [h3, hij, lt_self_iff_false, ↓reduceIte]
}

lemma parent_injective I (hs : simplex SC n1 I) J j
    (h1 : I = @delete_vertex SC n1 hn1 j J) (h2 : J j ∉ Set.range I)
    : Function.Injective J := by {
  have h5 j3 : j3 ≠ j → ∃ i3, j3 = @insert_index SC n1 hn1 j i3
    := by {apply almost_surjective_of_insert_index}
  intro j1 j2 h4
  have h7 j3 : J j3 = J j → j3 = j := by {
      intro h7
      by_contra h51
      apply h2
      obtain ⟨i3, hi3⟩ := h5 j3 h51
      use i3
      rw [←h7,h1,hi3]
      rfl
  }
  by_cases h8 : j1 = j
  {
    rw [h8, h7 j2]
    rw [←h8,h4]
  }
  by_cases h9 : j2 = j
  {
    rw [h9, h7 j1]
    rw [←h9,h4]
  }
  obtain ⟨i1, hi1⟩ := h5 j1 h8
  obtain ⟨i2, hi2⟩ := h5 j2 h9
  suffices h11 : i1 = i2 by {rw [hi1,hi2,h11] }
  apply hs.1
  rw [h1]
  unfold delete_vertex
  rw [← hi1,← hi2, h4]
}

lemma parent_simplex_case_BC I (hs : simplex SC n1 I) J
    (h1 : I = @delete_vertex SC n1 hn1 0 J) (h2 : J 0 ≠ I 0)
    (h3 : ∀ k, J 0 k ≤ I 0 k ∧ (I (Fin.last n1) k).1 ≤ (J 0 k).1 + 1) : is_face SC I J := by {
  suffices h4 : simplex SC SC.n J by {
    rw [child_simplex_char]
    use 0
    exact h4
  }
  have h4 : J 0 ∉ Set.range I := by {
    intro h5
    obtain ⟨i1, hi1⟩ := h5
    apply h2
    apply funext
    intro k
    apply le_antisymm (h3 k).1
    rw [←hi1]
    apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le i1)
  }
  apply And.intro ( parent_injective SC I hs J 0 h1 h4)
  have h5 j2 : j2 < n1 + 1 →  J (Fin.ofNat _ (j2+1)) = I (Fin.ofNat _ j2) := by {
    rw [h1]
    unfold delete_vertex insert_index
    congr! with h7
    simp only [Fin.ofNat_eq_cast, Fin.val_zero, not_lt_zero, ↓reduceIte]
    rw [Fin.val_cast_of_lt, Fin.val_cast_of_lt h7]
    omega
  }
  intro j1 hj1 k1
  apply And.intro
  {
    rw [←hn1] at hj1
    rw [h5 j1 hj1]
    cases j1
    {
      simp only [Fin.ofNat_eq_cast, Fin.val_fin_le]
      exact (h3 k1).1
    }
    rename_i j2
    rw [h5 j2]
    apply monotone_1_of_simplex SC I hs
    simp only [Fin.ofNat_eq_cast]
    apply Fin.natCast_mono
    exact Nat.le_of_lt_succ hj1
    exact Nat.le_add_right j2 1
    exact Nat.lt_of_succ_lt hj1
  }
  {
    have h6 := h5 n1 (lt_add_one n1)
    have e1 : (Fin.ofNat (SC.n + 1) (n1 + 1) : Fin (SC.n + 1)) = Fin.last SC.n := by
      rw [← hn1]; simp [Fin.ofNat_eq_cast, Fin.natCast_eq_last]
    have e2 : (Fin.ofNat (n1 + 1) n1 : Fin (n1 + 1)) = Fin.last n1 := by
      simp [Fin.ofNat_eq_cast, Fin.natCast_eq_last]
    rw [e1, e2] at h6
    rw [congrFun h6 k1]
    exact (h3 k1).2
  }
}

lemma parent_simplex_case_AC I (hs : simplex SC n1 I) J j (hj : j = Fin.last SC.n)
    (h1 : I = @delete_vertex SC n1 hn1 j J) (h2 : J j ≠ I (Fin.last n1))
    (h3 : ∀ k, I (Fin.last n1) k ≤ J j k ∧ (J j k).1 ≤ (I 0 k).1 + 1) : is_face SC I J := by {
  suffices h4 : simplex SC SC.n J by {
    rw [child_simplex_char]
    use j
    exact h4
  }
  have h4 : J j ∉ Set.range I := by {
    intro h5
    obtain ⟨i1, hi1⟩ := h5
    apply h2
    apply funext
    intro k
    apply le_antisymm _ (h3 k).1
    rw [←hi1]
    apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last i1)
  }
  have h5 j2 : j2 < SC.n → J (Fin.ofNat _ j2) = I (Fin.ofNat _ j2) := by {
    intro h6
    rw [h1,hj]
    unfold delete_vertex insert_index
    congr!
    have h7 : (Fin.ofNat (n1+1) j2).1 < (Fin.last SC.n).1 := by {
      simp only [Fin.ofNat_eq_cast, Fin.val_last]
      rw [Fin.val_cast_of_lt]
      exact h6
      rwa [←hn1] at h6
    }
    simp only [h7,↓reduceIte]
    simp only [Fin.ofNat_eq_cast]
    rw [Fin.val_cast_of_lt, Fin.val_cast_of_lt]
    rwa [←hn1] at h6
    exact Nat.lt_add_right 1 h6
  }
  apply And.intro ( parent_injective SC I hs J j h1 h4)
  intro j1 hj1 k1
  apply And.intro
  {
    rw [h5 _ hj1]
    by_cases h12 : j1 + 1 < SC.n
    {
      rw [h5 _ h12]
      apply monotone_1_of_simplex SC I hs
      simp only [Fin.ofNat_eq_cast]
      apply Fin.natCast_mono
      apply Nat.le_of_lt_add_one
      rwa [hn1]
      exact Nat.le_add_right j1 1
    }
    have h16 : j1+1 = SC.n := by omega
    have h13 : Fin.ofNat _ j1 = Fin.last n1 := by {
      suffices h15 : j1 = n1 by {
        simp only [h15, Fin.ofNat_eq_cast, Fin.natCast_eq_last]
      }
      omega
    }
    have h14 : Fin.ofNat _ (j1+1) = j := by {
      rw [hj]
      simp only [h16, Fin.ofNat_eq_cast, Fin.natCast_eq_last]
    }
    rw [h13,h14]
    exact (h3 k1).1
  }
  {
    have h7 : J 0 = I 0 := by {
      have h6 := h5 0 (Nat.zero_lt_of_lt hj1)
      simp only [Fin.ofNat_eq_cast] at h6
      exact h6
    }
    rw [h7,←hj]
    exact (h3 k1).2
  }
}

lemma parent_simplex_case_D I (hs : simplex SC n1 I) J j i
    (hij : i.1 + 1 = j.1 ) (h1 : I = @delete_vertex SC n1 hn1 j J) (h2 : J j ∉ Set.range I)
    (h3 : ∀ k, I i k ≤ J j k ∧ J j k ≤ I (i+1) k) : is_face SC I J := by {
  suffices h4 : simplex SC SC.n J by {
    rw [child_simplex_char]
    use j
    exact h4
  }
  have h5 j3 : j3 ≠ j → ∃ i3, j3 = @insert_index SC n1 hn1 j i3 := by {
    apply almost_surjective_of_insert_index
  }
  have h6 j3 : j3 ≠ j → ∃ i3, I i3 = J j3 := by {
    intro h7
    obtain ⟨i3, hi3⟩ := h5 j3 h7
    use i3
    rw [h1, hi3]
    rfl
  }
  apply And.intro (parent_injective SC I hs J j h1 h2)
  intro i2 h4 k2
  have h5 := h3 k2
  apply And.intro
  {
    simp only [Fin.ofNat_eq_cast, Fin.val_fin_le]
    rw [h1] at h5
    unfold delete_vertex at h5
    have h6 : (@insert_index SC n1 hn1 j i).1 + 1 = j := by {
      unfold insert_index
      have h7 : i.1 < j.1 := by omega
      simp only [h7, ↓reduceIte]
      exact hij
    }
    by_cases h8 : i2 = j.1
    {
      convert h5.2
      simp only [h8, Fin.cast_val_eq_self]
      have h11 : j ≠ Fin.last SC.n := by {
        suffices h12 : j.1 ≠ SC.n by exact Ne.symm (Fin.ne_of_val_ne (Ne.symm h12))
        rw [←h8]
        exact Nat.ne_of_lt h4
      }
      have h9 := @surround_index SC n1 hn1 j i hij h11
      rw [h8, h9.2]
      exact Fin.cast_val_eq_self (insert_index SC j (i + 1))
    }
    by_cases h9 : i2 + 1 = j.1
    {
      rw [←h9] at h6
      simp only [Nat.add_right_cancel_iff] at h6
      convert h5.1
      rw [←h6]
      simp only [Fin.cast_val_eq_self]
      rw [h9]
      simp only [Fin.cast_val_eq_self]
    }
    have h11 : ∃ i3, (Fin.ofNat _ i2) = @insert_index SC n1 hn1 j i3 := by {
      apply almost_surjective_of_insert_index
      intro h12
      apply h8
      rw [← h12]
      simp only [Fin.ofNat_eq_cast]
      rw [Fin.val_cast_of_lt]
      apply lt_trans h4 (lt_add_one SC.n)
    }
    have h12 : ∃ i3, (Fin.ofNat _ (i2+1)) = @insert_index SC n1 hn1 j i3 := by {
      apply almost_surjective_of_insert_index
      intro h12
      apply h9
      rw [← h12]
      simp only [Fin.ofNat_eq_cast]
      rw [Fin.val_cast_of_lt]
      omega
    }
    simp only [Fin.ofNat_eq_cast] at h11 h12
    obtain ⟨i3, hi3⟩ := h11
    obtain ⟨i4, hi4⟩ := h12
    rw [hi3, hi4]
    suffices h21 : I i3 k2 ≤ I i4 k2 by {rwa [h1] at h21}
    apply monotone_1_of_simplex SC I hs
    have h21 : StrictMono (@insert_index SC n1 hn1 j) := by {
      apply insert_index_strict_mono
    }
    rw [←h21.le_iff_le]
    rw [←hi3, ← hi4]
    refine (Fin.natCast_le_natCast ?_ h4).mpr ?_
    exact Nat.le_of_succ_le h4
    exact Nat.le_succ i2
  }
  {
    have h11 : (J (Fin.last SC.n) k2).1 ≤ (I (Fin.last n1) k2).1 := by {
      simp only [Fin.val_fin_le]
      by_cases h12 : Fin.last SC.n = j
      {
        rw [h12]
        apply le_trans h5.2
        apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last _)
      }
      obtain ⟨ i3, hi3⟩ := h6 _ h12
      rw [←hi3]
      apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last _)
    }
    have h13 := last_of_simplex SC I hs k2
    apply le_trans h11 (le_trans h13 _)
    simp only [add_le_add_iff_right, Fin.val_fin_le]
    by_cases h14 : 0 = j
    {
      rw [h14]
      apply le_trans _ h5.1
      apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le _)
    }
    {
      obtain ⟨i3, hi3⟩ := h6 _ h14
      rw [← hi3]
      apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le _)
    }
  }
}

noncomputable def coord_change_count (v1 v2 : SC.G) := Finset.card {i | v1 i ≠ v2 i}

lemma ccc_add {m} I (hs : simplex SC m I) (i1 i2 i3) (h1 : i1 ≤ i2 ∧ i2 ≤ i3) :
    coord_change_count SC (I i1) (I i3) =
    coord_change_count SC (I i1) (I i2) + coord_change_count SC (I i2) (I i3) := by {
  unfold coord_change_count
  rw [←Finset.card_union_of_disjoint]
  congr
  apply Finset.ext_iff.mpr
  intro k2
  simp only [ne_eq, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  rw [←Decidable.not_and_iff_not_or_not]
  apply Iff.intro
  {
    intro h3 h4
    apply h3
    rw [h4.1, h4.2]
  }
  {
    intro h2 h3
    apply h2
    have h4 := monotone_1_of_simplex SC I hs i1 i2 h1.1 k2
    have h5 := monotone_1_of_simplex SC I hs i2 i3 h1.2 k2
    rw [h3] at h4 ⊢
    suffices h1 : I i3 k2 = I i2 k2 by exact ⟨h1, Eq.symm h1⟩
    exact Fin.le_antisymm h4 h5
  }
  {
    apply Finset.disjoint_filter.mpr
    intro k1 hk1 h2 h3
    apply h3
    have h4 : ∀ k, I i1 k ≤ I i2 k :=  monotone_1_of_simplex SC I hs i1 i2 h1.1
    have h5 : I i1 k1 < I i2 k1 := lt_of_le_of_ne (h4 k1) h2
    have h6 : (I i3 k1).1 ≤ (I i1 k1).1 + 1 := by {
      apply le_add_one_of_simplex _ _ hs
    }
    apply le_antisymm ( monotone_1_of_simplex SC I hs i2 i3 h1.2 k1)
    apply le_trans h6 h5
  }
}

lemma ccc_pos {m} I (hs : simplex SC m I) i1 i2 (h1 : i1 ≠ i2)
    : 0 < coord_change_count SC (I i1) (I i2) := by {
  unfold coord_change_count
  by_contra! h2
  apply h1
  apply hs.1
  simp only [ne_eq, nonpos_iff_eq_zero, Finset.card_eq_zero] at h2
  apply funext
  intro k
  rw [Finset.filter_eq_empty_iff] at h2
  simp only [Finset.mem_univ, Decidable.not_not, forall_const] at h2
  apply h2
}

noncomputable def ccc_fun {m} (I : Fin (m+1)→ SC.G) (i : Fin (m+1)) : Fin (SC.n + 1 )
    := ⟨ coord_change_count SC (I 0) (I i), by {
      refine Nat.lt_succ_of_le ?_
      exact card_finset_fin_le {i_1 | I 0 i_1 ≠ I i i_1}
    } ⟩

lemma ccc_fun_strict_mono {m} I (hs : simplex SC m I) :
    StrictMono (ccc_fun SC I) := by {
  intro i1 i2 h1
  unfold ccc_fun
  simp only [Fin.mk_lt_mk]
  have h3 : 0 ≤ i1 ∧ i1 ≤ i2 := ⟨ (Fin.zero_le i1), (Fin.le_of_lt h1) ⟩
  rw [ccc_add SC I hs 0 i1 i2 h3]
  simp only [lt_add_iff_pos_right, gt_iff_lt]
  apply ccc_pos SC I hs _ _ $ Fin.ne_of_lt h1
}

lemma ccc_fun_is_insert_index I (hs : simplex SC n1 I) :
    ∃ j, ccc_fun SC I = @insert_index SC n1 hn1 j := by {
  apply is_insert_index_of_strict_mono
  apply ccc_fun_strict_mono SC I hs
}

lemma ccc_fun_case_D_iff {m} I (hs : simplex SC m I) :
    case_D SC I ↔ ccc_fun SC I (Fin.last m) = Fin.last SC.n := by {
  have h1 : (ccc_fun SC I (Fin.last m) = Fin.last SC.n) ↔ ∀ k, I 0 k ≠ I (Fin.last m) k  := by {
    unfold ccc_fun coord_change_count
    rw [Fin.ext_iff]
    have h3 : SC.n = Fintype.card (Fin SC.n) := by {exact Eq.symm (Fintype.card_fin SC.n)}
    simp only [ne_eq, Fin.val_last]
    nth_rewrite 7 [h3]
    rw [Finset.card_eq_iff_eq_univ, Finset.eq_univ_iff_forall]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  }
  apply Iff.trans _ h1.symm
  unfold case_D
  apply Iff.intro
  {
    intro h2 k1
    obtain ⟨i2, hi2⟩ := h2 k1 (I 0 k1)
    intro h3
    apply hi2
    apply le_antisymm
    {
      rw [h3]
      apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last i2)
    }
    exact monotone_1_of_simplex SC I hs _ _ (Fin.zero_le i2) k1
  }
  {
    contrapose!
    intro h2
    obtain ⟨k2, ⟨q, hq⟩ ⟩ := h2
    use k2
    rw [hq, hq]
  }
}

lemma last_eq_first_add_one J (hs : simplex SC SC.n J)
    : ∀ k, (J (Fin.last SC.n) k).1 = (J 0 k).1 + 1 := by {
  have h3 : ∀ j3, ccc_fun SC J j3 = j3 := by {
    apply is_id_of_strict_mono
    apply ccc_fun_strict_mono SC J hs
  }
  have h2 := (ccc_fun_case_D_iff SC J hs).mpr (h3 _)
  unfold case_D at h2
  intro k
  apply le_antisymm  (last_of_simplex SC J hs k)
  apply Nat.add_one_le_of_lt
  obtain ⟨j1, hj1⟩ := h2 k (J 0 k)
  have h4 := monotone_1_of_simplex SC J hs _ _ (Fin.le_last j1) k
  apply lt_of_lt_of_le _ h4
  apply lt_of_le_of_ne (monotone_1_of_simplex SC J hs _ _ (Fin.zero_le j1) k) hj1.symm
}

lemma delete_vertex_ccc_fun_match J (hs : simplex SC SC.n J) j1 j2
    ( h1 : ccc_fun SC (@delete_vertex SC n1 hn1 j1 J) = @insert_index SC n1 hn1 j2)
    : (j1 = 0 → j2 = Fin.last SC.n) ∧ (j1 ≠ 0 → j1 = j2) := by {
  let I := @delete_vertex SC n1 hn1 j1 J
  have hsI : simplex SC n1 I := by {
    suffices h2 : is_face SC I J by { exact h2.1}
    rw [@child_simplex_char SC n1 hn1 I J hs]
    use j1
  }
  have scnpos : 0 < SC.n := by omega
  by_cases h4 : j1 = 0
  {
    simp only [h4, forall_const, ne_eq, not_true_eq_false, IsEmpty.forall_iff, and_true]
    have h5 : I 0 = J 1 := by {
      unfold I delete_vertex insert_index
      congr!
      rw [h4]
      simp only [Fin.val_zero, lt_self_iff_false, ↓reduceIte, zero_add]
      simp only [Fin.val_one']
      refine Eq.symm (Nat.mod_eq_of_lt ?_)
      exact Nat.lt_add_of_pos_left scnpos
    }
    symm
    by_contra h6
    obtain ⟨i1, hi1⟩ := @almost_surjective_of_insert_index SC n1 hn1 _ _ h6
    have h8 : (ccc_fun SC I i1).1 = SC.n := by {
      unfold I
      rw [h1, ← hi1]
      simp only [Fin.val_last]
    }
    unfold ccc_fun at h8
    simp only [h5] at h8
    unfold I delete_vertex at h8
    let c2 := coord_change_count SC (J 0) (J 1)
    have c2pos : 0 < c2 := by {
      apply ccc_pos _ _ hs
      simp only [ne_eq, Fin.zero_eq_one_iff, Nat.add_eq_right]
      omega
    }
    let j3 := @insert_index SC n1 hn1 j1 i1
    have h9 : (ccc_fun SC J j3).1 = c2 + SC.n:= by {
      simp only [← h8]
      apply ccc_add SC J hs
      simp only [Fin.zero_le, true_and]
      suffices h9 : j3 ≠ j1 by {
        rw [h4] at h9
        exact Fin.one_le_of_ne_zero h9
      }
      apply insert_index_ne
    }
    have h10 : c2 + SC.n ≤ SC.n := by {
      rw [←h9]
      exact Fin.is_le (ccc_fun SC J j3)
    }
    simp only [add_le_iff_nonpos_left, nonpos_iff_eq_zero] at h10
    omega
  }
  simp only [h4, IsEmpty.forall_iff, ne_eq, not_false_eq_true, forall_const, true_and]
  have h2 : I 0 = J 0 := by {
    unfold I delete_vertex
    congr!
    unfold insert_index
    simpa only [Fin.val_zero, Fin.val_pos_iff, zero_add, Fin.mk_eq_zero,
        ite_eq_left_iff, not_lt,Fin.le_zero_iff, one_ne_zero, imp_false]
  }
  have h3 : ∀ j3, ccc_fun SC J j3 = j3 := by {
    apply is_id_of_strict_mono
    apply ccc_fun_strict_mono SC J hs
  }
  symm
  by_contra h5
  obtain ⟨i1, hi1⟩ := @almost_surjective_of_insert_index SC n1 hn1 _ _ h5
  have h6 : ccc_fun SC I i1 = ccc_fun SC J j2 := by {
    unfold ccc_fun
    simp [h2]
    congr
    rw [hi1]
    rfl
  }
  rw [h1, h3 j2] at h6
  contrapose h6
  apply insert_index_ne
}

lemma case_D_iff_not_end_1 I (hs : simplex SC n1 I) j
    (h1 : ccc_fun SC I = @insert_index SC n1 hn1 j) :
    case_D SC I ↔ j ≠ 0 ∧ j ≠ Fin.last SC.n := by {
  rw [ccc_fun_case_D_iff SC I hs, h1]
  have h2 : j ≠ 0 := by {
    intro h3
    apply @insert_index_ne SC n1 hn1 j 0
    rw [←h1, h3]
    unfold ccc_fun coord_change_count
    simp only [ne_eq, not_true_eq_false, Finset.filter_false, Finset.card_empty, Fin.zero_eta]
  }
  simp only [ne_eq, h2, not_false_eq_true, true_and]
  apply Iff.intro
  {
    intro h3 h4
    apply @insert_index_ne SC n1 hn1 j (Fin.last n1)
    rw [h3,h4]
  }
  {
    intro h3
    have h32 : Fin.last SC.n ≠ j := fun a ↦ h3 (Eq.symm a)
    obtain ⟨i2, hi2⟩  := @almost_surjective_of_insert_index SC n1 hn1 j (Fin.last SC.n) h32
    apply le_antisymm
    exact Fin.le_last (insert_index SC j (Fin.last n1))
    rw [hi2]
    have h4 := @insert_index_strict_mono SC n1 hn1 j
    rw [h4.le_iff_le]
    exact Fin.le_last i2
  }
}

lemma case_D_iff_not_end_2 J (hs : simplex SC SC.n J) j :
    case_D SC (@delete_vertex SC n1 hn1 j J) ↔ j ≠ 0 ∧ j ≠ Fin.last SC.n := by {
  let I := @delete_vertex SC n1 hn1 j J
  have hsI : simplex SC n1 I := by {
    suffices h2 : is_face SC I J by exact h2.1
    rw [@child_simplex_char SC n1 hn1 I J hs]
    use j
  }
  obtain ⟨j2, hj2⟩ := @ccc_fun_is_insert_index SC n1 hn1 I hsI
  have h1 := @delete_vertex_ccc_fun_match SC n1 hn1 J hs j j2 hj2
  by_cases h2 : j = 0
  {
    rw [ccc_fun_case_D_iff SC I hsI]
    simp only [h2, ne_eq, not_true_eq_false, Fin.zero_eq_last_iff, false_and, iff_false]
    rw [←h1.1 h2, hj2]
    apply insert_index_ne
  }
  rw [@case_D_iff_not_end_1 SC n1 hn1 I hsI]
  rw [hj2, ← h1.2 h2]
}

lemma same_delete_index_eq_iff J1 J2 j
    (h1 : @delete_vertex SC n1 hn1 j J1 = @delete_vertex SC n1 hn1 j J2)
    : J1 = J2 ↔ J1 j = J2 j := by {
  apply Iff.intro (fun a ↦ congrFun a j)
  intro h2
  ext j2
  by_cases h3 : j2 = j
  rw [h3,h2]
  obtain ⟨i1, hi1⟩ := @almost_surjective_of_insert_index SC n1 hn1 j j2 h3
  rw [hi1]
  exact congrFun h1 i1
}

lemma case_D_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h1 : case_D SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 2 := by {
  obtain ⟨ j1, hj1 ⟩ := @ccc_fun_is_insert_index SC n1 hn1 I hs
  have h2 : j1 ≠ 0 ∧ j1 ≠ Fin.last SC.n := by {
    rw [←case_D_iff_not_end_1 SC I hs j1 hj1]
    exact h1
  }
  have h3 : ∃ (i1: Fin (n1 + 1)), i1.1 + 1 = j1.1 := by {
    obtain ⟨a, ha⟩ := Fin.exists_succ_eq_of_ne_zero h2.1
    rw [← ha]
    simp only [Fin.val_succ, Nat.add_right_cancel_iff]
    use ⟨ a.1, by {rw [hn1]; exact a.2}⟩
  }
  obtain ⟨ i1, hi1⟩ := h3
  have h32 : i1 ≤ i1 + 1 := by {
    refine Fin.le_of_lt ?_
    refine Fin.lt_add_one_iff.mpr ?_
    show i1.1 < n1
    have h3 := Fin.val_lt_last h2.2
    omega
  }
  have h11 := @surround_index SC n1 hn1 j1 i1 hi1 h2.2
  have h12 : @insert_index SC n1 hn1 j1 i1 ≤ j1 ∧ j1 ≤ @insert_index SC n1 hn1 j1 (i1+1) := by {
    rw [Fin.le_def, Fin.le_def, ←h11.2]
    apply And.intro
    rw [←h11.1]
    apply Nat.le_add_right
    apply Nat.le_add_right
  }
  have h3 : coord_change_count SC (I i1) (I (i1+1)) = 2 := by {
    have h3 : (@insert_index SC n1 hn1 j1 i1).1 + 2
        = (@insert_index SC n1 hn1 j1 (i1 +1)).1 := by {
      rw [← h11.2, ←h11.1]
    }
    have h4 : (ccc_fun SC I (i1+1)).1 = (ccc_fun SC I i1).1
        + coord_change_count SC (I i1) (I (i1 + 1)) := by {
      apply ccc_add SC I hs
      simp only [Fin.zero_le, true_and, h32]
    }
    rw [← hj1, h4 ] at h3
    simp only [Nat.add_left_cancel_iff] at h3
    exact h3.symm
  }
  have h4 : ∃ k1, ∃ k2, k1 ≠ k2 ∧ {k | I i1 k ≠ I (i1 +1) k} = {k1, k2} := by {
    unfold coord_change_count at h3
    rw [Finset.card_eq_two] at h3
    convert h3
    simp only [ne_eq]
    rw [←Finset.coe_eq_pair]
    simp only [Finset.coe_filter, Finset.mem_univ, true_and]
  }
  obtain ⟨k1, ⟨k2, h4⟩ ⟩ := h4
  have hk1 : I i1 k1 ≠ I (i1+1) k1 := by {
    have h5 := Set.mem_insert k1 {k2}
    rwa [←h4.2] at h5
  }
  have hk2 : I i1 k2 ≠ I (i1+1) k2 := by {
    have h5 : k2 ∈ ({k1, k2} : Set _) := Set.mem_insert_of_mem k1 rfl
    rwa [←h4.2] at h5
  }
  have h5 k3 : I i1 k3 ≠ I (i1+1) k3 → ∃ J3,
      I = @delete_vertex SC n1 hn1 j1 J3 ∧ is_face SC I J3 ∧ J3 j1 k3 ≠ I i1 k3 := by {
    intro h21
    let ins : SC.G := fun k ↦ if k = k3 then I (i1 + 1) k else I i1 k
    obtain ⟨J3, hJ3⟩ := @insert_vertex SC n1 hn1 I ins j1
    have h6 : ∀ k, I i1 k ≤ ins k ∧ ins k ≤ I (i1+1) k := by {
      intro k
      unfold ins
      have h13 : I i1 k3 ≤ I (i1+1) k3 := monotone_1_of_simplex SC I hs _ _ h32 k3
      by_cases h12 : k = k3
      simp only [h12, ↓reduceIte, le_refl, and_true, ge_iff_le]
      exact monotone_1_of_simplex SC I hs _ _ h32 k3
      simp only [h12, ↓reduceIte, le_refl, true_and, ge_iff_le]
      exact monotone_1_of_simplex SC I hs _ _ h32 k
    }
    have h22 : J3 j1 k3 ≠ I i1 k3 := by {
      rw [hJ3.2]
      unfold ins
      simp only [↓reduceIte, ne_eq]
      exact h21.symm
    }
    have h23 : ∃ k4, k3 ≠ k4 ∧ I i1 k4 ≠ I (i1+1) k4 := by {
      by_cases h24 : k3 = k1
      use k2
      rw [h24]
      apply And.intro h4.1 hk2
      use k1
    }
    have h7 : ins ∉ Set.range I := by {
      intro h9
      obtain ⟨i2,hi2⟩ := h9
      rw [forall_and, ← hi2] at h6
      rw [← monotone_2_of_simplex _ _ hs,← monotone_2_of_simplex _ _ hs] at h6
      have h13 : i2 = i1 ∨ i2 = i1 + 1 := by {
        refine (WCovBy.le_and_le_iff ?_).mp h6
        apply And.intro h32
        intro i3 h33
        simp only [not_lt]
        exact Fin.add_one_le_of_lt h33
      }
      cases' h13 with h13 h13
      apply h22
      rw [hJ3.2, ←hi2, h13]
      obtain ⟨k4, hk4⟩ := h23
      apply hk4.2
      rw [←h13, hi2]
      unfold ins
      simp only [right_eq_ite_iff]
      intro h33
      exact False.elim $ hk4.1 h33.symm
    }
    use J3
    apply And.intro hJ3.1 (And.intro _ h22)
    apply @parent_simplex_case_D SC n1 hn1 I hs J3 _ _ hi1 hJ3.1
    rwa [hJ3.2]
    rwa [hJ3.2]
  }
  obtain ⟨J1, hJ1⟩ := h5 k1 hk1
  obtain ⟨J2, hJ2⟩ := h5 k2 hk2
  have h6 J3 : I = @delete_vertex SC n1 hn1 j1 J3 → is_face SC I J3
    → ∀ k, I i1 k ≤ J3 j1 k ∧ J3 j1 k ≤ I (i1+1) k := by {
    intro h14 h13 k3
    rw [h14]
    apply And.intro
    apply monotone_1_of_simplex SC J3 h13.2.1 _ _ h12.1
    apply monotone_1_of_simplex SC J3 h13.2.1 _ _ h12.2
  }
  have h7 J3 k3 : I = @delete_vertex SC n1 hn1 j1 J3 ∧ is_face SC I J3 ∧ J3 j1 k3 ≠ I i1 k3
      → J3 j1 k3 = I (i1+1) k3 ∧ ∀ k4, k3 ≠ k4 → J3 j1 k4 = I i1 k4 := by {
    intro h9
    have h6 := h6 J3 h9.1 h9.2.1
    have h31 := h3
    rw [h9.1] at h31
    have h21 := ccc_add SC J3 h9.2.1.2.1 _ _ _ h12
    unfold delete_vertex at h31
    rw [h31] at h21
    have h22 c1 c2 : 2 = c1 + c2 → 0 < c2 → c1 ≤ 1 := by omega
    have h23 : coord_change_count SC (I i1) (J3 j1) ≤ 1 := by {
      rw [h9.1]
      apply h22 _ _ h21
      apply ccc_pos SC
      exact h9.2.1.2.1
      symm
      apply insert_index_ne
    }
    apply And.intro
    {
      apply le_antisymm (h6 k3).2
      rw [Fin.le_def]
      have h24 := le_add_one_of_simplex SC I hs (i1+1) i1 k3
      apply le_trans h24
      apply Fin.val_add_one_le_of_lt (lt_of_le_of_ne (h6 k3).1 h9.2.2.symm)
    }
    intro k4 hk4
    contrapose! h23
    refine Finset.one_lt_card_iff.mpr ?_
    use k3, k4
    simp only [ne_eq, Finset.mem_filter, Finset.mem_univ, true_and]
    exact And.intro h9.2.2.symm ( And.intro h23.symm hk4)
  }
  refine Finset.card_eq_two.mpr ?_
  use J1, J2
  apply And.intro
  {
    have h71 := (h7 J1 k1 hJ1).2 k2 h4.1
    intro h9
    apply hJ2.2.2
    rw [←h9, h71]
  }
  apply subset_antisymm
  {
    intro J3
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    intro hJ3
    have h14 := (@child_simplex_char SC n1 hn1 I J3 hJ3.2.1).mp hJ3
    obtain ⟨j2, hj2⟩ := h14
    rw [hj2] at hj1
    have h13 := @delete_vertex_ccc_fun_match SC n1 hn1 J3 hJ3.2.1 j2 j1 hj1
    have h15 := @case_D_iff_not_end_2 SC n1 hn1 J3 hJ3.2.1 j2
    rw [←hj2] at h15
    have h16 : j2 = j1 := h13.2 (h15.mp h1).1
    rw [h16] at hj2
    rw [same_delete_index_eq_iff SC J3 J1 j1, same_delete_index_eq_iff SC J3 J2 j1]
    have h71 := h7 J1 k1 hJ1
    have h72 := h7 J2 k2 hJ2
    have h18 : ∃ k5, J3 j1 k5 ≠ I i1 k5 := by {
      suffices h19 : J3 j1 ≠ I i1 by exact Function.ne_iff.mp h19
      intro h19
      apply @insert_index_ne SC n1 hn1 j1 i1
      apply hJ3.2.1.1
      rw [h19, hj2]
      rfl
    }
    obtain ⟨k5, hk5⟩ := h18
    have h73 := h7 J3 k5 ⟨hj2, ⟨ hJ3, hk5⟩ ⟩
    clear h15 h13
    have h19 : k5 = k1 ∨ k5 = k2 := by {
      have h21 : I i1 k5 ≠ I (i1+1) k5 := by {
        rw [←h73.1]
        exact hk5.symm
      }
      exact h4.2.subset h21
    }
    have h20 (J4 : _ → SC.G) : (J4 j1 k5 = I (i1+1) k5 ∧ ∀ k4, k5 ≠ k4 → J4 j1 k4 = I i1 k4)
        → J3 j1 = J4 j1:= by {
      intro h21
      apply funext
      intro k6
      by_cases h22 : k5 = k6
      rw [←h22,h21.1,h73.1]
      rw [h21.2 k6 h22, h73.2 k6 h22]
    }
    cases h19
    left
    rename_i h21
    apply h20
    rwa [h21]
    right
    rename_i h21
    apply h20
    rwa [h21]
    rw [←hJ2.1, ←hj2]
    any_goals exact hn1
    rw [←hJ1.1, ←hj2]
  }
  {
    refine Finset.insert_subset ?_ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hJ1.2.1
    simp only [Finset.singleton_subset_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hJ2.2.1
  }
}

lemma unique_const_ABC {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) k1 q1
    (h1 : ∀ i, I i k1 = q1): ∀ k2, k1 ≠ k2 → I 0 k2 ≠ I (Fin.last n1) k2 := by {
  intro k2 h3 h2
  let s : Finset (Fin SC.n) := {i | I 0 i ≠ I (Fin.last n1) i}
  have h4 : n1 ≤ s.card := by {
    obtain ⟨j, hj⟩ := @ccc_fun_is_insert_index SC n1 hn1 I hs
    show n1 ≤ (ccc_fun SC I (Fin.last n1)).1
    rw [hj]
    unfold insert_index
    simp only [Fin.val_last]
    by_cases h11 : n1 < j.1
    simp only [h11, ↓reduceIte, le_refl]
    simp only [h11, ↓reduceIte, le_add_iff_nonneg_right, zero_le]
  }
  have h6 : 2 ≤ sᶜ.card := by {
    show 1 < sᶜ.card
    rw [Finset.one_lt_card]
    use k2
    unfold s
    simp only [ne_eq, Finset.compl_filter, Decidable.not_not, Finset.mem_filter,
        Finset.mem_univ,h2, and_self, true_and]
    use k1
    apply And.intro _ h3.symm
    rw [h1,h1]
  }
  have h7 := add_le_add h4 h6
  simp only [Finset.card_add_card_compl, Fintype.card_fin] at h7
  rw [←hn1,add_le_add_iff_left] at h7
  simp only [Nat.not_ofNat_le_one] at h7
}

lemma case_AC_ex_unique I (hs : simplex SC n1 I) k1 q
    (hABC : ∀ i, I i k1 = q) (hAC : q ≠ Fin.last SC.p)
    : ∃! J, I = @delete_vertex SC n1 hn1 (Fin.last SC.n) J ∧ is_face SC I J := by {
  have h1 k2 : I 0 k2 ≠ Fin.last SC.p := by {
    intro h11
    have h12 : k1 ≠ k2 := by {
      intro h13
      apply hAC
      rw [←hABC 0,h13,h11]
    }
    apply @unique_const_ABC SC n1 hn1 I hs k1 q hABC k2 h12
    apply le_antisymm
    apply monotone_1_of_simplex SC I hs
    exact Fin.zero_le (Fin.last n1)
    rw [h11]
    exact Fin.le_last (I (Fin.last n1) k2)
  }
  let ins2 : SC.G := fun k ↦ (I 0 k) + 1
  have h2 k : (ins2 k).1 = (I 0 k).1 + 1 := by {
    apply Fin.val_add_one_of_lt
    rw [Fin.lt_last_iff_ne_last]
    exact h1 k
  }
  obtain ⟨J1, hJ1⟩ := @insert_vertex SC n1 hn1 I ins2 (Fin.last SC.n)
  have h3 : J1 (Fin.last SC.n) ≠ I (Fin.last n1) := by {
    intro h12
    have h11 : I 0 k1 = I 0 k1 + 1 := by {
      show I 0 k1 = ins2 k1
      rw [←hJ1.2, h12,hABC,hABC]
    }
    simp only [left_eq_add, Fin.one_eq_zero_iff, Nat.add_eq_right] at h11
    apply @p_ne_zero_of_cube SC n1 hn1
    simp only [Fin.last_eq_zero_iff, h11]
  }
  have h4 : is_face SC I J1 := by {
    apply parent_simplex_case_AC SC I hs J1 (Fin.last SC.n) rfl hJ1.1 h3
    intro k2
    rw [hJ1.2]
    apply And.intro
    {
      rw [Fin.le_def, h2 k2]
      apply le_add_one_of_simplex SC I hs
    }
    rw [h2 k2]
  }
  use J1
  simp only
  apply And.intro (And.intro hJ1.1 h4)
  intro J2 hJ2
  rw [@same_delete_index_eq_iff SC n1 hn1 _ _ _ (hJ2.1.symm.trans hJ1.1)]
  rw [hJ1.2]
  apply funext
  intro k1
  ext
  have h5 := last_eq_first_add_one SC J2 hJ2.2.2.1 k1
  rw [h5, h2 k1]
  suffices h6 : I 0 = J2 0 by {rw [h6]}
  rw [hJ2.1]
  unfold delete_vertex insert_index
  congr!
  simp only [Fin.val_zero, Fin.val_last, zero_add, ite_eq_left_iff,
    not_lt, nonpos_iff_eq_zero,one_ne_zero, imp_false]
  rw [←hn1]
  omega
}

lemma case_B_not_last I (h1 : case_B SC I) J
    (h2 : I = @delete_vertex SC n1 hn1 (Fin.last SC.n) J ∧ is_face SC I J) : False := by {
  have h3 := last_eq_first_add_one SC J h2.2.2.1
  obtain ⟨k1, hk1⟩ := h1
  have h4 : I 0 = J 0 := by {
    rw [h2.1]
    unfold delete_vertex insert_index
    congr!
    simp only [Fin.val_zero, Fin.val_last, zero_add, ite_eq_left_iff,
        not_lt, nonpos_iff_eq_zero,one_ne_zero, imp_false]
    rw [←hn1]
    omega
  }
  have h5 := (J (Fin.last SC.n) k1).is_le
  rw [h3 k1,←h4,hk1 0] at h5
  contrapose! h5
  exact lt_add_one SC.p
}

lemma case_BC_ex_unique I (hs : simplex SC n1 I) k1 q
    (hABC : ∀ i, I i k1 = q) (hBC : q ≠ 0)
    : ∃! J, I = @delete_vertex SC n1 hn1 0 J ∧ is_face SC I J := by {
  have h1 k2 : I (Fin.last n1) k2 ≠ 0 := by {
    intro h11
    have h12 : k1 ≠ k2 := by {
      intro h13
      apply hBC
      rw [←hABC (Fin.last n1),h13,h11]
    }
    apply @unique_const_ABC SC n1 hn1 I hs k1 q hABC k2 h12
    apply le_antisymm
    apply monotone_1_of_simplex SC I hs
    exact Fin.zero_le (Fin.last n1)
    rw [h11]
    exact Fin.zero_le (I 0 k2)
  }
  let ins2 : SC.G := fun k ↦ (I (Fin.last n1) k) - 1
  have h22 k := Fin.val_sub_one_of_ne_zero (h1 k)
  have h21 k : (ins2 k).1 + 1 = (I (Fin.last n1) k).1  := by {
    rw [h22]
    apply Nat.sub_one_add_one ( Fin.val_ne_zero_iff.mpr (h1 k))
  }
  obtain ⟨J1, hJ1⟩ := @insert_vertex SC n1 hn1 I ins2 0
  have h3 : J1 0 ≠ I 0 := by {
    intro h12
    have h11 : (ins2 k1).1 + 1 = ins2 k1 := by {
      rw [h21 k1, hABC, ←hJ1.2,h12,hABC]
    }
    simp only [Nat.add_eq_left, one_ne_zero] at h11
  }
  have h4 : is_face SC I J1 := by {
    apply parent_simplex_case_BC SC I hs J1 hJ1.1 h3
    intro k2
    rw [hJ1.2]
    apply And.intro
    rw [Fin.le_def, ←add_le_add_iff_right 1, h21 k2]
    exact le_add_one_of_simplex SC I hs (Fin.last n1) 0 k2
    rw [h21 k2]
  }
  use J1
  simp only
  apply And.intro (And.intro hJ1.1 h4)
  intro J2 hJ2
  rw [@same_delete_index_eq_iff SC n1 hn1 _ _ _ (hJ2.1.symm.trans hJ1.1), hJ1.2]
  apply funext
  intro k1
  ext
  have h5 := last_eq_first_add_one SC J2 hJ2.2.2.1 k1
  have h6 : I (Fin.last n1) = J2 (Fin.last SC.n) := by {
    rw [hJ2.1]
    unfold delete_vertex insert_index
    simp only [Fin.val_last, Fin.val_zero, not_lt_zero, ↓reduceIte]
    congr!
  }
  rw [←h6, ←h21 k1] at h5
  omega
}

lemma zero_ne_last {hn1 : n1 + 1 = SC.n} : 0 ≠ Fin.last SC.n := by {
  simp only [ne_eq, Fin.zero_eq_last_iff]
  rw [←hn1]
  omega
}

lemma case_A_not_zero I (h1 : case_A SC I) J
    (h2 : I = @delete_vertex SC n1 hn1 0 J ∧ is_face SC I J) : False := by {
  have h3 := last_eq_first_add_one SC J h2.2.2.1
  obtain ⟨k1, hk1⟩ := h1
  have h4 : I (Fin.last n1) = J (Fin.last SC.n) := by {
    rw [h2.1]
    unfold delete_vertex insert_index
    simp only [Fin.val_last, Fin.val_zero, not_lt_zero, ↓reduceIte]
    congr!
  }
  apply Nat.zero_ne_add_one (J 0 k1).1
  rw [←h3 k1,← h4,hk1]
  rfl
}

lemma case_ABC_count_disj {hn1 : n1 + 1 = SC.n} I k1 q
    (hABC : ∀ i, I i k1 = q) : Finset.card { J | is_face SC I J}
    = Finset.card {J | I = @delete_vertex SC n1 hn1 0 J ∧ is_face SC I J}
    + Finset.card {J | I = @delete_vertex SC n1 hn1 (Fin.last SC.n) J ∧ is_face SC I J} := by {
  have hnd : ¬ case_D SC I := by {
    contrapose! hABC
    exact hABC k1 q
  }
  rw [←Finset.card_union_of_disjoint]
  congr
  ext J
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  apply Iff.intro
  {
    intro h1
    simp only [h1, and_true]
    rw [child_simplex_char] at h1
    obtain ⟨j1, hj1⟩ := h1
    have h2 := @case_D_iff_not_end_2 SC n1 hn1 J h1.2.1 j1
    rw [hj1,h2] at hnd
    have h3 := Decidable.or_iff_not_not_and_not.mpr hnd
    cases' h3 with h3 h3
    rw [hj1,h3]
    exact Or.inl rfl
    rw [hj1,h3]
    exact Or.inr rfl
    · exact hn1
    · exact h1.2.1
  }
  {
    intro h1
    rw [←or_and_right] at h1
    exact h1.2
  }
  apply Finset.disjoint_filter.mpr
  intro J h1 h2 h3
  apply @zero_ne_last SC n1 hn1
  apply @delete_vertex_inj SC n1 hn1 J h2.2.2.1
  rw [←h2.1,←h3.1]
}

lemma case_C_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h1 : case_C SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 2 := by {
  obtain ⟨k1,q, h1⟩  := h1
  have h2 := @case_AC_ex_unique SC n1 hn1 I hs k1 q h1.2 h1.1.2
  have h3 := @case_BC_ex_unique SC n1 hn1 I hs k1 q h1.2 h1.1.1
  rw [Fintype.existsUnique_iff_card_one] at h2 h3
  rw [case_ABC_count_disj SC I k1 q h1.2,h2,h3]
  exact hn1
}

lemma case_B_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h2 : case_B SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 1 := by {
  obtain ⟨k1, h1⟩  := id h2
  have h4 : Fin.last SC.p ≠ 0 := @p_ne_zero_of_cube SC n1 hn1
  have h3 := @case_BC_ex_unique SC n1 hn1 I hs k1 _ h1 h4
  rw [Fintype.existsUnique_iff_card_one] at h3
  rw [case_ABC_count_disj SC I k1 (Fin.last SC.p) h1, h3]
  simp only [Nat.add_eq_left]
  apply Finset.card_filter_eq_zero_iff.mpr
  intro J h5
  apply case_B_not_last SC I h2
  exact hn1
}

lemma case_A_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h2 : case_A SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 1 := by {
  obtain ⟨k1, h1⟩  := id h2
  have h4 : Fin.last SC.p ≠ 0 := @p_ne_zero_of_cube SC n1 hn1
  have h3 := @case_AC_ex_unique SC n1 hn1 I hs k1 _ h1 h4.symm
  rw [Fintype.existsUnique_iff_card_one] at h3
  rw [case_ABC_count_disj SC I k1 0 h1, h3]
  simp only [Nat.add_eq_right]
  apply Finset.card_filter_eq_zero_iff.mpr
  intro J h5
  apply case_A_not_zero SC I h2
  exact hn1
}

end cases_ABCD

-- used in other file
lemma boundary_is_A_or_B {hn1 : n1 + 1 = SC.n} I (hbf : @is_boundary_face SC n1 I)
    : case_A SC I ∨ case_B SC I := by {
  have hs : simplex SC n1 I := by {
    obtain ⟨J,hJ⟩ := hbf
    exact hJ.1.1
  }
  unfold is_boundary_face at hbf
  rw [Fintype.existsUnique_iff_card_one] at hbf
  have h1 := one_of_ABCD SC I
  rw [←or_assoc] at h1
  cases' h1 with h1 h1
  assumption
  cases' h1 with h1 h1
  rw [@case_C_parent_count SC n1 hn1 I hs h1] at hbf
  simp only [OfNat.ofNat_ne_one] at hbf
  rw [@case_D_parent_count SC n1 hn1 I hs h1] at hbf
  simp only [OfNat.ofNat_ne_one] at hbf
}

-- used in other file
lemma case_B_boundary {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I)
    (h1 : case_B SC I) : is_boundary_face SC I :=
  (Fintype.existsUnique_iff_card_one _).mpr (@case_B_parent_count SC n1 hn1 I hs h1)

-- used in other file
lemma parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) :
    Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} ∈ {c | c = 1 ∨ c = 2} := by {
  simp only [Set.mem_ofPred_eq]
  have h1 := one_of_ABCD SC I
  rw [←or_assoc] at h1
  cases' h1 with h1 h1
  left
  cases' h1 with h2 h2
  exact @case_A_parent_count SC n1 hn1 I hs h2
  exact @case_B_parent_count SC n1 hn1 I hs h2
  right
  cases' h1 with h2 h2
  exact @case_C_parent_count SC n1 hn1 I hs h2
  exact @case_D_parent_count SC n1 hn1 I hs h2
}

end

section

open Classical

section completeness

lemma complete_simplex_iff {SC} m I(hs : simplex SC m I) :
    complete_simplex SC m I ↔ ∀ c, c ≤ m → ∃ i, SC.RL (I i) = c := by {
  apply Iff.intro
  {
    intro h1 c hc
    rwa [← Set.mem_range, h1.2, Set.mem_ofPred_eq]
  }
  {
    intro c1
    apply And.intro hs
    refine Set.toFinset_inj.mp ?_
    refine (Finset.eq_iff_card_ge_of_superset ?_).mp ?_
    {
      simp only [Set.toFinset_range, Set.toFinset_subset, Finset.coe_image, Finset.coe_univ,
        Set.image_univ]
      intro c hc
      simp only [Set.mem_range, c1 c hc]
    }
    let f1 := fun (j : ℕ ) ↦ SC.RL (I (Fin.ofNat _ j))
    apply Finset.card_le_card_of_surjOn f1
    intro j h1
    simp only [Set.toFinset_range, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_range] at h1
    obtain ⟨ i, hi⟩ := h1
    use i
    simp only [Set.coe_toFinset, Set.mem_ofPred_eq]
    apply And.intro (Fin.is_le i)
    unfold f1
    rw [← hi]
    simp only [Fin.ofNat_eq_cast, Fin.cast_val_eq_self]
  }
}

lemma rl_inj_of_complete {SC} m I (hcs : complete_simplex SC m I):
    ∀ i1 i2, SC.RL (I i1) = SC.RL (I i2) → i1 = i2 := by {
  let f1 : Fin (m+1) → Fin (m+1) := fun j ↦ Fin.ofNat _ (SC.RL (I j))
  suffices h1 : Function.Injective f1 by {
    intro i1 i2 h2
    apply h1
    unfold f1
    rw [h2]
  }
  have h2 := hcs.2
  apply Function.Surjective.injective_of_finite
  rfl
  rw [complete_simplex_iff _ _ hcs.1] at hcs
  intro c
  obtain ⟨a, ha⟩ := hcs c (Fin.is_le c)
  use a
  unfold f1
  rw [ha]
  exact Fin.cast_val_eq_self c
}

lemma char_complete_face {SC n1 hn1} I J (hs : simplex SC SC.n J) :
    complete_simplex SC n1 I ∧ is_face SC I J
    ↔ ∃ i, I = @delete_vertex SC n1 hn1 i J
    ∧ ∀ (c:ℕ ), c ≤ n1 → ∃ i2, i2 ≠ i ∧ SC.RL (J i2) = c := by {
  apply Iff.intro
  {
    rw [child_simplex_char]
    intro h1
    obtain ⟨i, hi1 ⟩ := h1.2
    use i
    apply And.intro hi1
    intro c hc
    have h2 := (complete_simplex_iff n1 I h1.1.1).mp h1.1 c hc
    obtain ⟨j, hj⟩ := h2
    rw [← hj, hi1]
    unfold delete_vertex
    use @insert_index SC n1 hn1 i j
    apply And.intro _ rfl
    apply insert_index_ne
    exact hn1
    exact hs
  }
  {
    intro h1
    obtain ⟨i, hi1 ⟩ := h1
    have hface : is_face SC I J := by {
      rw [child_simplex_char]
      use i
      exact hi1.1
      exact hs
    }
    apply And.intro _ hface
    rw [complete_simplex_iff n1 I hface.1]
    intro c hc
    obtain ⟨i2, hi2⟩ := hi1.2 c hc
    have h3 := @almost_surjective_of_insert_index SC n1 hn1 i i2 hi2.1
    obtain ⟨j, hj⟩ := h3
    use j
    rw [hi1.1, ← hi2.2, hj]
    rfl
  }
}

lemma complete_child_uniq {SC n1} {hn1 : n1 + 1 = SC.n} J (hcs : complete_simplex SC SC.n J) :
    ∃! (I : Fin (n1+1) → SC.G), complete_simplex SC n1 I ∧ is_face SC I J := by {
  have h4 : ∃ i, SC.RL (J i) = SC.n := by {
    rw [← Set.mem_range, hcs.2]
    simp only [Set.mem_ofPred_eq, le_refl]
  }
  obtain ⟨ i, hi⟩ := h4
  let I := @delete_vertex SC n1 hn1 i J
  have hs2 : simplex SC n1 I := by {
    apply delete_vertex_simplex
    exact hcs.1
  }
  use I
  have h1 : complete_simplex SC n1 I ∧ is_face SC I J := by
  {
    rw [@char_complete_face SC n1 hn1 _ _ hcs.1]
    use i
    apply And.intro rfl
    rw [complete_simplex_iff] at hcs
    {
      intro c hc
      have h3 : c ≤ SC.n := by omega
      obtain ⟨i2, hi2 ⟩ := hcs c h3
      use i2
      apply And.intro _ hi2
      intro h4
      rw [h4, hi, ← hn1] at hi2
      rw [← hi2] at hc
      revert hc
      simp only [add_le_iff_nonpos_right, nonpos_iff_eq_zero, one_ne_zero, imp_self]
    }
    {
      exact hcs.1
    }
  }
  simp only
  apply And.intro h1
  intro I2 h2
  rw [@char_complete_face SC n1 hn1 _ _ hcs.1] at h2
  obtain ⟨ i2, hi2 ⟩ := h2
  have h2 : SC.RL (J i2) = SC.n := by {
    let c2 := SC.RL (J i2)
    suffices h3 : ¬ (c2 ≤ n1) by {
      apply le_antisymm (SC.rl_proper (J i2)).1
      omega
    }
    intro h2
    obtain ⟨i3, hi3⟩ := hi2.2 c2 h2
    apply hi3.1
    apply rl_inj_of_complete SC.n J hcs
    exact hi3.2
  }
  suffices h3 : i2 = i by {
    rw [hi2.1, h3]
  }
  apply rl_inj_of_complete SC.n J hcs
  rw [h2]
  exact (Eq.symm hi)
}

lemma incomplete_childs {SC n1} {hn1 : n1 + 1 = SC.n} J (hs : simplex SC SC.n J)
    (hnc : ¬ complete_simplex SC SC.n J):
    Even (Finset.card { I : Fin (n1 + 1) → SC.G | complete_simplex SC n1 I ∧ is_face SC I J}) := by {
  let S : Finset _:= { I : Fin (n1 + 1) → SC.G | complete_simplex SC n1 I ∧ is_face SC I J}
  let c := S.card
  suffices h1 : c > 0 → c = 2 by {
    suffices h2 : Even c by {exact h2}
    by_cases h3 : c > 0
    rw [h1 h3]
    exact even_two
    use 0
    omega
  }
  intro cpos
  have h1 : Finset.Nonempty S := by {
    apply Finset.card_ne_zero.mp
    omega
  }
  obtain ⟨I1, h1 ⟩ := h1
  have hI1S := h1
  unfold S at h1
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1
  obtain ⟨i1, hi1 ⟩ := (@char_complete_face SC n1 hn1 I1 J hs).mp h1
  apply Finset.card_eq_two.mpr
  have h2 : SC.RL (J i1) ≤ n1 := by {
    by_contra h3
    apply hnc
    rw [complete_simplex_iff _ _ hs]
    intro c hc
    by_cases h4 : c ≤ n1
    {
      obtain ⟨i2, hi2 ⟩ := hi1.2 c h4
      use i2
      exact hi2.2
    }
    {
      use i1
      have h6 : c = SC.n := le_antisymm hc (le_of_eq_of_le hn1.symm (not_le.mp h4))
      rw [h6]
      apply le_antisymm (SC.rl_proper (J i1)).1
      exact le_of_eq_of_le hn1.symm (not_le.mp h3)
    }
  }
  obtain ⟨i2, hi2⟩ := hi1.2 (SC.RL (J i1)) h2
  let I2 := @delete_vertex SC n1 hn1 i2 J
  have hI2S : I2 ∈ S := by {
    unfold S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [@char_complete_face SC n1 hn1 I2 J hs]
    use i2
    apply And.intro rfl
    intro c hc
    obtain ⟨i3, hi3⟩ := hi1.2 c hc
    by_cases h4 : i3 = i2
    {
      use i1
      rw [← hi3.2,h4, hi2.2]
      exact And.intro hi2.1.symm rfl
    }
    {
      use i3
      exact And.imp_left (fun a ↦ h4) hi3
    }
  }
  use I1, I2
  apply And.intro
  {
    intro h3
    apply hi2.1
    apply @delete_vertex_inj SC n1 hn1 J hs
    rw [← hi1.1, h3]
  }
  ext I3
  simp only [Finset.mem_insert, Finset.mem_singleton]
  apply Iff.intro
  {
    intro h3
    unfold S at h3
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h3
    have h31 := h3
    rw [@char_complete_face SC n1 hn1 I3 J hs] at h3
    obtain ⟨ i3, hi3 ⟩ := h3
    by_contra h4
    simp only [not_or] at h4
    rw [hi1.1] at h4
    have h7 : ∀ i4, ¬ (I3 = @delete_vertex SC n1 hn1 i4 J) → i4 ≠ i3 := by {
      intro i4 h8 h9
      apply h8
      rw [hi3.1, h9]
    }
    have h5 := @almost_surjective_of_insert_index SC n1 hn1 i3
    obtain ⟨ k1, hk1 ⟩ := h5 i1 (h7 i1 h4.1)
    obtain ⟨ k2, hk2 ⟩ := h5 i2 (h7 i2 h4.2)
    apply hi2.1
    suffices h7 : k1 = k2 by {
      rw [hk1, hk2, h7]
    }
    apply rl_inj_of_complete n1 I3 h31.1
    rw [hi3.1]
    unfold delete_vertex
    rw [← hk1, ← hk2]
    exact hi2.2.symm
  }
  {
    intro h5
    cases h5
    rename_i h9
    rwa [h9]
    rename_i h9
    rwa [h9]
  }
}

lemma complete_boundary_face_last {SC n1} {hn1 : n1 + 1 = SC.n} (I : Fin (n1 + 1) → SC.G)
    (hcbf : complete_boundary_face SC I) :
    ∀ i, ∀ j, j.1 + 1 = SC.n →  (I i j).1 = SC.p := by {
  intro i j hj
  revert i
  have h3 := @boundary_is_A_or_B SC n1 hn1 I hcbf.1
  have h1 : j.1 = n1 := by omega
  have h4 : ∀ n2, n2 ≤ n1 → ∃ i, SC.RL (I i) = n2 := by {
    intro n2 hn2
    rw [← Set.mem_range, hcbf.2.2]
    simp only [Set.mem_ofPred_eq, hn2]
  }
  have h6 (j2 : Fin SC.n) : j2.1 ≤ n1 := by omega
  cases h3
  {
    rename_i h1
    obtain ⟨ j2, hj2⟩ := h1
    exfalso
    obtain ⟨i, hi⟩ := h4 j2.1 (h6 j2)
    have h5 := ((SC.rl_proper (I i)).2 j2).1 (hj2 i)
    exact h5 hi
  }
  {
    rename_i h1
    obtain ⟨ j2, hj2⟩ := h1
    have hj3 i : (I i j2).1 = SC.p := by {
      rw [hj2 i]
      exact Fin.val_last SC.p
    }
    suffices h3 : j = j2 by {
      intro i
      rw [h3, hj3 i]
    }
    have h3 := SC.rl_proper
    obtain ⟨i, hi⟩ := h4 n1 (Nat.le_refl n1)
    have h5 := ((SC.rl_proper (I i)).2 j2).2 (hj3 i)
    rw [hi] at h5
    ext
    rw [h1]
    exact Nat.le_antisymm h5 (h6 j2)
  }
}

end completeness

section handshake

variable {A B : Type*}
variable [Fintype A] [Fintype B]

lemma handshake_3 (r : A → B → Prop) (c : A → Prop)
    (h1 : ∀ a, c a ↔ Odd (Finset.card {b | r a b}))
    : Odd (Finset.card {a | c a}) ↔ Odd (∑ a, Finset.card {b | r a b}) := by {
  rw [Finset.odd_sum_iff_odd_card_odd]
  rw [iff_eq_eq]
  congr
  ext a
  exact h1 a
}

lemma handshake_2 (r : A → B → Prop)
    (c : A → Prop) (d : B → Prop)
    (h1 : ∀ a, c a ↔ Odd (Finset.card {b | r a b}))
    (h2 : ∀ b, d b ↔ Odd (Finset.card {a | r a b})) :
    Odd (Finset.card {a | c a}) → Odd (Finset.card {b | d b}) := by {
  intro h3
  have h5 : ∑ a, Finset.card {b | r a b} = ∑ b, Finset.card {a | r a b} := by {
    apply Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
  }
  let r2 b a := r a b
  rw [handshake_3 r2 d h2, ←h5]
  rwa [←handshake_3 r c h1]
}

lemma handshake_1 (r : A → B → Prop)
    (c1 c2 c3: A → Prop) (d1 d2: B → Prop)
    (h1 : ∀ b, d1 b → ∃! a, c2 a ∧ r a b)
    (h2 : ∀ b, d2 b → ¬ d1 b → Even (Finset.card { a | c2 a ∧ r a b}))
    (h3 : ∀ a, c3 a → Finset.card { b | r a b} ∈ {c | c = 1 ∨ c = 2})
    (h5 : ∀ a, c1 a ↔ (∃! b, r a b) ∧ c2 a)
    (h6 : ∀ a, c2 a → c3 a) (h7 : ∀ b, ∀ a, r a b → d2 b)
    : Odd (Finset.card {a : A | c1 a}) → Odd (Finset.card {b : B | d1 b}) := by {
  let r2 a b := c2 a ∧ r a b
  apply handshake_2 r2
  {
    intro a
    rw [h5]
    by_cases p1 : c2 a
    unfold r2
    simp only [p1, and_true, true_and]
    rw [Fintype.existsUnique_iff_card_one]
    apply Iff.intro
    {
      intro p2
      use 0
      rwa [mul_zero, zero_add]
    }
    {
      intro p2
      have p3 := h3 a (h6 a p1)
      simp only [Set.mem_ofPred_eq] at p3
      cases p3
      rename_i p4
      exact p4
      rename_i p4
      rw [p4] at p2
      exfalso
      revert p2
      simp only [imp_false, Nat.not_odd_iff_even, even_two]
    }
    {
      unfold r2
      simp only [p1, and_false, false_and, Finset.filter_false, Finset.card_empty, Nat.not_odd_zero]
    }
  }
  {
    intro b
    by_cases p1 : d1 b
    {
      simp only [p1, true_iff]
      use 0
      rw [mul_zero, zero_add]
      rw [← Fintype.existsUnique_iff_card_one]
      exact h1 b p1
    }
    {
      simp only [p1, false_iff]
      intro p2
      have p5 : Finset.Nonempty {a | r2 a b} := by {
        have p3 : Odd (Finset.card { a | r2 a b}) := by {
          convert p2
        }
        apply Finset.card_ne_zero.mp
        intro p4
        revert p3
        rw [p4]
        simp only [Nat.not_odd_zero, imp_self]
      }
      have p3 : d2 b := by {
        obtain ⟨a, p6⟩ := p5
        apply h7 b a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at p6
        exact p6.2
      }
      revert p2
      have p4 := h2 b p3 p1
      simp only [imp_false, Nat.not_odd_iff_even]
      convert p4
    }
  }
}

end handshake

lemma odd_of_boundary_faces SC {n1} {hn1 : n1 + 1 = SC.n}:
    Odd (Finset.card { I : Fin (n1 + 1) → SC.G | complete_boundary_face SC I})
    → Odd (Finset.card { I | complete_simplex SC SC.n I}) := by {
  apply handshake_1 (is_face SC)
  apply @complete_child_uniq SC n1 hn1
  apply @incomplete_childs SC n1 hn1
  apply @parent_count SC n1 hn1
  {
    intro I
    rfl
  }
  exact fun _ h1 ↦ h1.1
  exact fun _ _ h1 ↦ h1.2.1
}

section induction_step

variable (SC : SpernerCube)
variable {n1 : ℕ}

def child_map (v : Fin n1 → Fin (SC.p+1) ) : SC.G := fun i ↦
  match n1 with
  | 0 => Fin.last SC.p
  | Nat.succ _ => if i.1 + 1 = SC.n then Fin.last SC.p else v (Fin.ofNat _ i.1)

lemma child_map_last (v : Fin n1 → Fin (SC.p +1 ))
    : ∀ j, j.1 + 1 = SC.n → child_map SC v j = SC.p := by {
  intro j hj
  unfold child_map
  cases n1
  rfl
  simp only [hj, ↓reduceIte, Fin.val_last]
}

lemma child_map_applied [NeZero SC.n] {hn1 : n1 + 1 = SC.n} (v : Fin n1 → Fin (SC.p + 1))
    : ∀ (i : Fin n1), child_map SC v (Fin.ofNat _ i.1) = v i := by {
  intro i
  dsimp only [child_map]
  cases n1
  exact Fin.elim0 i
  rename_i n2
  simp only [Nat.succ_eq_add_one]
  have h5 : i.1 + 1 < SC.n := by omega
  have h2 : i.1 < SC.n := by omega
  have h3 := Fin.val_cast_of_lt h2
  rw [Fin.ofNat_eq_cast, h3]
  have h6 : i.1 + 1 ≠ SC.n := by omega
  simp only [h6, ↓reduceIte, Fin.ofNat_eq_cast, Fin.cast_val_eq_self]
}

lemma child_map_inj {hn1 : n1 + 1 = SC.n }: Function.Injective (@child_map SC n1) := by {
  intro v1 v2 h1
  ext i
  have h0 : NeZero SC.n := by {
    rw [← hn1]
    exact instNeZeroNatHAdd_1
  }
  rw [← child_map_applied SC v1]
  rw [← child_map_applied SC v2]
  rwa [h1]
  exact hn1
}

lemma child_map_surj_on {hn1 : n1 + 1 = SC.n} w
    (h1 : ∀ j, j.1 + 1 = SC.n → w j = SC.p)
    : ∃ v, @child_map SC n1 v = w := by {
  have h0 : NeZero SC.n := by {
    rw [← hn1]
    exact instNeZeroNatHAdd_1
  }
  let v2 : Fin n1 → Fin (SC.p +1) := fun i ↦ w (Fin.ofNat _ i.1)
  use v2
  apply funext
  intro i
  unfold child_map
  cases n1
  {
    simp only
    have h2 := h1 0
    simp only [Fin.val_zero, zero_add] at h2 hn1
    have h3 : i = 0 := by {
      have h4 := i.2
      simp only [← hn1] at h4
      ext
      simp only [Fin.val_zero]
      exact Nat.lt_one_iff.mp h4
    }
    rw [h3]
    exact Fin.eq_of_val_eq (id (Eq.symm (h2 hn1)))
  }
  {
    rename_i n2
    have h2 := h1 i
    by_cases h3 : i.1 +1 = SC.n
    {
      simp only [h3, ↓reduceIte]
      exact Eq.symm (Fin.eq_of_val_eq (h1 i h3))
    }
    simp only [h3, ↓reduceIte, Nat.succ_eq_add_one]
    unfold v2
    congr
    simp only [Fin.ofNat_eq_cast]
    rw [Fin.val_cast_of_lt]
    exact Fin.cast_val_eq_self i
    have h4 := i.2
    simp only [← hn1] at h3 h4
    omega
  }
}

def child_cube {hn1 : n1 + 1 = SC.n}: SpernerCube where
  n := n1
  p := SC.p
  RL := fun v ↦ SC.RL (child_map SC v)
  rl_proper := by {
    intro v
    have h0 : NeZero SC.n := by {
      rw [← hn1]
      exact instNeZeroNatHAdd_1
    }
    have h1 := child_map_last SC v
    have h2 := SC.rl_proper (child_map SC v)
    apply And.intro
    {
      have h3 := (h2.2 (Fin.ofNat _ n1)).2
      have h4 : n1 < SC.n := by omega
      simp only [Fin.ofNat_eq_cast] at h3
      rw [Fin.val_cast_of_lt h4] at h3
      apply h3
      apply child_map_last
      rw [Fin.val_cast_of_lt h4]
      exact hn1
    }
    intro i
    have h3 := h2.2 (Fin.ofNat _ i.1)
    rw [child_map_applied] at h3
    have h4 : (Fin.ofNat SC.n i.1).1 = i.1 := by {
      apply Fin.val_cast_of_lt
      omega
    }
    rwa [h4] at h3
    exact hn1
  }

end induction_step

lemma induction_start (SC : SpernerCube) (h0 : 0 = SC.n)
    : Odd (Finset.card { I | complete_simplex SC SC.n I}) := by {
  use 0
  simp only [mul_zero, zero_add]
  rw [←Fintype.existsUnique_iff_card_one]
  let b : SC.G := fun _ ↦ 0
  let a : Fin (SC.n + 1) → SC.G := fun _ ↦ b
  use a
  simp only
  have h1 (x : Fin (SC.n+1)) : x = 0 := by {
    ext
    simp only [Fin.val_zero]
    rw [← Nat.lt_one_iff]
    apply Fin.val_lt_of_le x
    rw [←h0]
  }
  have hf (j : Fin SC.n) : False := by {
    apply Fin.elim0
    rwa [h0]
  }
  apply And.intro
  apply And.intro
  apply And.intro
  {
    intro x1 x2 _
    rw [h1 x1, h1 x2]
  }
  {
    intro i hi j
    exact False.elim ( hf j )
  }
  {
    ext i
    simp only [← h0]
    simp only [Set.mem_range, nonpos_iff_eq_zero, Set.ofPred_eq_eq_singleton, Set.mem_singleton_iff]
    have h3 : ∀ c, SC.RL (a c) = 0 := by {
      intro c
      have h2 := (SC.rl_proper (a c)).1
      simp only [← h0] at h2
      omega
    }
    apply Iff.intro
    {
      intro h2
      cases h2
      rename_i c hc
      rw [h3 c] at hc
      exact (Eq.symm hc)
    }
    {
      intro hi0
      use 0
      rw [hi0]
      exact h3 0
    }
  }
  {
    intro a2 h2
    ext i
    apply funext
    intro j
    exact False.elim ( hf j )
  }
}

theorem strong_cubical_sperner (k: ℕ ) : ∀ (SC : SpernerCube), k = SC.n →
    Odd (Finset.card { I | complete_simplex SC SC.n I}) := by {
  induction' k with k hind
  {
    intro SC hk
    exact induction_start SC hk
  }
  {
    intro SC1 hk1
    apply @odd_of_boundary_faces SC1 k hk1
    let SC2 := @child_cube SC1 k hk1
    have hnz : NeZero SC1.n := by {
      rw [← hk1]
      exact instNeZeroNatHAdd_1
    }
    have h2 : Odd (Finset.card { I : Fin (k+1) → SC2.G | complete_simplex SC2 SC2.n I}) :=
      hind SC2 rfl
    apply Eq.mpr _ h2
    apply congrArg
    let f1 : SC2.G → SC1.G := child_map SC1
    let f2 : (Fin (k+1)→ SC2.G) → (Fin (k+1)→ SC1.G) := fun a ↦ fun b ↦ f1 (a b)
    have hf1inj : Function.Injective f1 := by {
      apply child_map_inj SC1
      rw [← hk1]
      rfl
    }
    symm
    have hcomp I : complete_boundary_face SC1 (f2 I) ↔ complete_simplex SC2 SC2.n I := by {
      unfold complete_boundary_face complete_simplex
      have h_last j k: j.1 + 1 = SC1.n → f2 I k j = SC1.p := by {
        apply child_map_last
      }
      have h_bf : simplex SC1 k (f2 I) ↔ is_boundary_face SC1 (f2 I) ∧ simplex SC1 k (f2 I):= by {
        simp only [iff_and_self]
        intro hs
        apply @case_B_boundary SC1 k hk1
        exact hs
        use (Fin.ofNat _ k)
        intro i
        ext
        apply h_last
        simp [← hk1]
      }
      rw [← and_assoc, ←h_bf]
      have h3 : SC2.n = k := rfl
      apply and_congr
      apply and_congr
      {
        apply Iff.intro
        {
          intro h4 i1 i2 h5
          exact h4 (congrArg f1 h5)
        }
        {
          intro h4 i1 i2 h5
          apply h4
          apply hf1inj h5
        }
      }
      {
        simp only [h3]
        apply forall₂_congr
        intro i hi1
        apply Iff.intro
        {
          intro h4 j
          have h6 k : (f2 I k (Fin.ofNat _ j.1)) = (I k j) := by {
            unfold f2
            apply child_map_applied
            rw [← hk1]
            rfl
          }
          have h7 := h4 (Fin.ofNat _ j.1)
          rw [h6, h6, h6, h6] at h7
          exact h7
        }
        {
          intro h4 j
          by_cases h5 : j.1 + 1 = SC1.n
          {
            rw [h_last, h_last, h_last, h_last]
            simp only [le_refl, le_add_iff_nonneg_right, zero_le,
              and_self]
            repeat' exact h5
          }
          {
            have h7 : j.1 < SC2.n := by {
              rw [h3]
              have h6 := j.2
              simp only [← hk1] at h5 h6
              omega
            }
            have hn02 : NeZero SC2.n := by {
              exact NeZero.of_gt hi1
            }
            let j2 : Fin SC2.n := (Fin.ofNat _ j.1)
            have h8 : j = (Fin.ofNat _ j2.1) := by {
              unfold j2
              simp only [Fin.ofNat_eq_cast,]
              rw [Fin.val_cast_of_lt]
              exact Eq.symm (Fin.cast_val_eq_self j)
              exact h7
            }
            have h6 k : (f2 I k j) = (I k j2) := by {
              unfold f2
              rw [h8]
              apply child_map_applied
              exact hk1
            }
            rw [h6, h6, h6, h6]
            exact h4 j2
          }
        }
      }
      exact Eq.congr_right rfl
    }
    apply Finset.card_nbij f2
    {
      intro I hI
      have hI' : complete_simplex SC2 SC2.n I :=
        (Finset.mem_filter.mp (Finset.mem_coe.mp hI)).2
      exact Finset.mem_coe.mpr
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcomp I).mpr hI'⟩)
    }
    {
      intro I1 h41 I2 h42 h5
      ext i
      apply hf1inj
      exact congrFun h5 i
    }
    {
      simp only [Finset.coe_filter, Finset.mem_univ, true_and]
      intro J
      simp only [Set.mem_ofPred_eq, Set.mem_image]
      intro h3
      have h4 : ∃ I, f2 I = J := by {
        suffices h6 : ∀ i, ∃ ii, f1 ii = J i by {
          obtain ⟨I, h5⟩  := axiomOfChoice h6
          use I
          ext i
          exact h5 i
        }
        intro i
        have h5 := @child_map_surj_on SC1 k hk1
        apply h5
        exact @complete_boundary_face_last SC1 k hk1 J h3 i
      }
      obtain ⟨I, h4⟩ := h4
      use I
      simp only [h4, and_true]
      exact Set.mem_ofPred.mpr ((hcomp I).mp (h4 ▸ h3))
    }
  }

}

theorem weaker_cubical_sperner SC : ∃ I, complete_simplex SC SC.n I := by {
  have h1 := strong_cubical_sperner SC.n SC rfl
  obtain ⟨k1, hk1⟩ := h1
  have h2 : 0 < 2 * k1 + 1 := by omega
  rw [←hk1, Finset.card_pos] at h2
  obtain ⟨I, hI1⟩ := h2
  use I
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI1
  exact hI1
}

end

section

open Classical

/-
shows the fixed-point theorem for the unit cube
by applying the cubical sperner's lemma
-/

variable {n : ℕ}

def unit_cube := { v : Fin n → ℝ | 0 ≤ v ∧ v ≤ 1 }

noncomputable def rl_point {f : @unit_cube n → @unit_cube n} (x : @unit_cube n) : ℕ :=
  match (Finset.min { i | (f x).1 i < x.1 i ∨ x.1 i = 1}) with
    | some k => k.1
    | none => n

lemma reduced_label_props_1 (f : @unit_cube n → @unit_cube n) (x : @unit_cube n)
    : @rl_point n f x ≤ n ∧ ∀ k,
    (@rl_point n f x = k.1 → (f x).1 k < x.1 k ∨ x.1 k = 1)
    ∧ ((f x).1 k < x.1 k ∨ x.1 k = 1 → @rl_point n f x ≤ k.1) := by {
  let s : Finset (Fin n) := {i | (f x).1 i < x.1 i ∨ x.1 i = 1}
  let minval := Finset.min s
  let rlp := match minval with
    | some k => k.1
    | none => n
  by_cases he : s = ∅
  {
    have h1 : @rl_point n f x = n := by {
      show rlp = n
      unfold rlp minval
      rw [he]
      simp only [Finset.min_empty]
    }
    rw [h1]
    simp only [le_refl, true_and]
    intro k
    have h2 : n ≠ k.1 := by omega
    simp only [h2, IsEmpty.forall_iff, true_and]
    intro h3
    have h4 : k ∈ s := by {
      unfold s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact h3
    }
    rw [he] at h4
    simp only [Finset.notMem_empty] at h4
  }
  have hne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr he
  obtain ⟨m, hm⟩ := Finset.min_of_nonempty hne
  have h1 : @rl_point n f x = m.1 := by {
    show rlp = m.1
    unfold rlp minval
    rw [hm]
  }
  rw [h1]
  simp only [Fin.is_le', Fin.val_fin_le, true_and]
  intro k1
  apply And.intro
  {
    intro h2
    suffices h3 : k1 ∈ s by {
      unfold s at h3
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h3
      exact h3
    }
    apply Finset.mem_of_min
    rw [hm]
    simp only [WithTop.coe_eq_coe]
    ext
    exact h2
  }
  {
    intro h2
    have h3 : k1 ∈ s := by {
      unfold s
      simp only [Finset.mem_filter, Finset.mem_univ, h2, and_self]
    }
    exact Finset.min_le_of_eq h3 hm
  }
}

lemma reduced_label_props_2 (f : @unit_cube n → @unit_cube n) (x : @unit_cube n)
    : @rl_point n f x ≤ n ∧
    ∀ k, (x.1 k = 0 → @rl_point n f x ≠ k.1) ∧ (x.1 k = 1 → @rl_point n f x ≤ k.1):= by {
  have h1 := reduced_label_props_1 f x
  apply And.intro h1.1
  intro k
  apply And.intro
  {
    intro h2 h3
    have h4 := (h1.2 k).1 h3
    rw [h2] at h4
    simp only [zero_ne_one, or_false] at h4
    contrapose! h4
    exact (f x).2.1 k
  }
  {
    intro h2
    apply (h1.2 k).2
    exact Or.inr h2
  }
}

lemma reduced_label_props_3 (f : @unit_cube n → @unit_cube n) (x : @unit_cube n) (k : Fin n)
    : (@rl_point n f x = k → (f x).1 k ≤ x.1 k) ∧ (@rl_point n f x > k → (f x).1 k ≥ x.1 k) := by {
  have h1 := (reduced_label_props_1 f x).2 k
  apply And.intro
  {
    intro h2
    cases h1.1 h2
    (expose_names; exact le_of_lt h)
    rename_i h3
    rw [h3]
    exact (f x).2.2 k
  }
  {
    contrapose!
    intro h2
    apply h1.2
    exact Or.inl h2
  }
}

noncomputable def discrete_map (p : ℕ ) (v : Fin n → Fin (p+1)) : @unit_cube n :=
  ⟨ fun i ↦ ((v i).1 : ℝ ) / p , by {
    unfold unit_cube
    simp only [Set.mem_ofPred_eq]
    rw [Pi.le_def, Pi.le_def, ←forall_and]
    intro i
    simp only [Pi.zero_apply, Pi.one_apply]
    apply And.intro
    exact div_nonneg (Nat.cast_nonneg' ↑(v i)) (Nat.cast_nonneg' p)
    apply div_le_one_of_le₀ ?_ (Nat.cast_nonneg' p)
    simp only [Nat.cast_le]
    exact Fin.is_le (v i)
  }⟩

noncomputable def sperner_cube_of_function (f : @unit_cube n → @unit_cube n)
  (p : ℕ ) {ppos : 0 < p} : SpernerCube where
  n := n
  p := p
  RL := fun v ↦ @rl_point _ f (discrete_map p v)
  rl_proper := by {
    intro v
    let x := discrete_map p v
    have h1 := reduced_label_props_2 f x
    apply And.intro h1.1
    intro k
    apply And.intro
    {
      intro h2
      apply (h1.2 k).1
      unfold x discrete_map
      simp only [div_eq_zero_iff, Nat.cast_eq_zero, Fin.val_eq_zero_iff]
      exact Or.inl h2
    }
    {
      intro h2
      apply (h1.2 k).2
      unfold x discrete_map
      simp only [h2]
      refine (div_eq_one_iff_eq ?_).mpr rfl
      simp only [ne_eq, Nat.cast_eq_zero]
      omega
    }
  }

lemma dist_discrete_map p (ppos: 0 < p) (v1 v2 : Fin n → Fin (p+1))
    (h1 : ∀ k, (v1 k).1 ≤ (v2 k).1 + 1 ∧ (v2 k).1 ≤ (v1 k).1 + 1) :
    dist (discrete_map p v1) (discrete_map p v2) ≤ 1 / p := by {
  let x1 := (discrete_map p v1).1
  let x2 := (discrete_map p v2).1
  show dist x1 x2 ≤ 1 / p
  refine (dist_pi_le_iff ?_).mpr ?_
  simp only [one_div, inv_nonneg, Nat.cast_nonneg]
  intro k
  have hx1 : x1 k = (v1 k).1 / p := by {rfl}
  have hx2 : x2 k = (v2 k).1 / p := by {rfl}
  rw [hx1, hx2]
  rw [Real.dist_eq, abs_sub_le_iff]
  have h1k := (h1 k).1
  have h2k := (h1 k).2
  apply And.intro
  repeat {
    rw [sub_le_iff_le_add', ← add_div]
    have ppos2 : 0 < (p : ℝ) := Nat.cast_pos'.mpr ppos
    rwa [div_le_div_iff_of_pos_right ppos2, ←Nat.cast_add_one, Nat.cast_le]
  }
}

lemma nearby_points (f : @unit_cube n → @unit_cube n) (p0:ℕ):
    ∃ x0 : @unit_cube n, ∀ k, (f x0).1 k ≥ x0.1 k ∧
    ∃ xk : @unit_cube n, dist x0 xk ≤ 1 / ↑(p0 +1) ∧ (f xk).1 k ≤ xk.1 k := by {
  let p := p0 + 1
  have ppos : 0 < p := by omega
  let SC := @sperner_cube_of_function n f p ppos
  obtain ⟨I, h3⟩ := weaker_cubical_sperner SC
  have h4 j : j ≤ n → ∃ i, SC.RL (I i) = j := by {
    intro h4
    exact h3.2.symm.subset h4
  }
  obtain ⟨i0, hi0⟩ := h4 n (Nat.le_refl n)
  let x0 := discrete_map SC.p (I i0)
  use x0
  intro k
  apply And.intro
  {
    apply (reduced_label_props_3 f x0 k).2
    have h6 : @rl_point _ f x0 = n := by exact hi0
    rw [h6]
    simp only [gt_iff_lt, Fin.is_lt]
  }
  obtain ⟨ik, hik⟩ := h4 k.1 k.is_le'
  let xk := discrete_map SC.p (I ik)
  use xk
  apply And.intro _ $ (reduced_label_props_3 f xk k).1 hik
  unfold x0 xk
  apply dist_discrete_map p ppos
  have h5 := le_add_one_of_simplex SC I h3.1
  intro k
  exact ⟨h5 i0 ik k, h5 ik i0 k⟩
}

theorem fixed_point_unit_cube (f : C(@unit_cube n, @unit_cube n)) : ∃ x, f x = x := by {
  obtain ⟨x0s, hx0⟩ := axiomOfChoice (nearby_points f)
  have hc1 : ∃ xx : @unit_cube n, ∃ (φ:ℕ → ℕ ), StrictMono φ ∧
      Filter.Tendsto (x0s ∘ φ ) Filter.atTop (nhds xx) := by {
    have hc1 : IsCompact (@unit_cube n) := isCompact_Icc
    let x0 : ℕ → Fin n → ℝ := fun i ↦ (x0s i).1
    have h2 : ∀ i, x0 i ∈ unit_cube := fun i ↦ (x0s i).2
    obtain ⟨a, ⟨ha, ⟨φ,h3⟩ ⟩ ⟩ := hc1.isSeqCompact h2
    use ⟨a, ha⟩
    use φ
    exact And.intro h3.1 $ tendsto_subtype_rng.mpr h3.2
  }
  obtain ⟨xxx, ⟨φ, h2⟩ ⟩ := hc1
  let y0 := x0s ∘ φ
  let g : Fin n → @unit_cube n → ℝ := fun k x ↦ x.1 k
  have hc2 k : Continuous (g k) := by {
    exact (continuous_apply k).comp continuous_subtype_val
  }
  have h3 k : xxx.1 k ≤ (f xxx).1 k := by {
    show g k xxx ≤ g k (f xxx)
    have h6 :=  (hc2 k).seqContinuous h2.2
    have h7 := (hc2 k).seqContinuous $ f.2.seqContinuous h2.2
    apply le_of_tendsto_of_tendsto' h6 h7
    exact fun i ↦ (hx0 (φ i) k).1
  }
  have h4 k : (f xxx).1 k ≤ xxx.1 k := by {
    show g k (f xxx) ≤ g k xxx
    have h5 n:= (hx0 (φ n) k).2
    obtain ⟨yk, h6⟩ := axiomOfChoice h5
    have h4 : Filter.Tendsto yk Filter.atTop (nhds xxx) := by {
      apply tendsto_of_tendsto_of_dist h2.2
      have h7 := @tendsto_one_div_add_atTop_nhds_zero_nat ℝ _ _ _ _
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h7 _
      {
        intro i
        apply le_trans (h6 i).1
        simp only [Nat.cast_add, Nat.cast_one, one_div]
        apply inv_anti₀ (Nat.cast_add_one_pos i)
        simp only [add_le_add_iff_right, Nat.cast_le, h2.1.le_apply]
      }
      exact fun _ ↦ dist_nonneg
    }
    have h7 := (hc2 k).seqContinuous h4
    have h8 := (hc2 k).seqContinuous $ f.2.seqContinuous h4
    apply le_of_tendsto_of_tendsto' h8 h7
    exact fun i ↦ (h6 i).2
  }
  use xxx
  ext k
  apply le_antisymm (h4 k) (h3 k)
}

/-- The cubical fixed-point theorem stated with mathlib's `Function.IsFixedPt` vocabulary. -/
theorem fixed_point_unit_cube_isFixedPt (f : C(@unit_cube n, @unit_cube n)) :
    ∃ x, Function.IsFixedPt f x := by
  simpa [Function.IsFixedPt] using fixed_point_unit_cube f

end

section

/-
some helper lemmas involving homeomorphisms.
-/

lemma homeo_unit_ball {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (s: Set V) (hcvx : Convex ℝ s) (hcmpct : IsCompact s)
    (hni : (interior s).Nonempty):
    Nonempty (s ≃ₜ Metric.closedBall (0: V) 1) := by {
  have h1 := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hcvx hni
  have h2 : Bornology.IsBounded s := IsCompact.isBounded hcmpct
  cases (h1 h2)
  rename_i e he
  have h4 := closure_eq_iff_isClosed.mpr (IsCompact.isClosed hcmpct)
  have e2 := Homeomorph.image e s
  rw [h4] at he
  rw [he.2.1] at e2
  exact Nonempty.intro e2
}

theorem homeo_of_finrank_eq {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (hreq : Module.finrank ℝ V = Module.finrank ℝ W) :
    Nonempty (Metric.closedBall (0: V) 1 ≃ₜ Metric.closedBall (0: W) 1) := by {
  have L := ContinuousLinearEquiv.ofFinrankEq hreq
  let pL := L ⁻¹' (Metric.closedBall (0:W) 1)
  have hpL : pL = L.toHomeomorph ⁻¹' (Metric.closedBall (0:W) 1) := rfl
  have h4 : Convex ℝ pL := Convex.linear_preimage (convex_closedBall 0 1) L.toLinearMap
  have h5 : IsCompact pL := by {
    rw [hpL,Homeomorph.isCompact_preimage]
    exact isCompact_closedBall 0 1
  }
  have h6 : (interior pL).Nonempty := by {
    rw [hpL, ← Homeomorph.preimage_interior]
    refine (Function.Surjective.nonempty_preimage ?_).mpr ?_
    exact Homeomorph.surjective L.toHomeomorph
    use 0
    rw [interior_closedBall]
    {simp only [Metric.mem_ball, dist_self, zero_lt_one]}
    {exact Ne.symm (zero_ne_one' ℝ)}
  }
  have e1 : pL ≃ₜ Metric.closedBall (0:W) 1 := by {
    rw [hpL]
    exact L.toHomeomorph.sets hpL
  }
  have h7 := homeo_unit_ball _ h4 h5 h6
  cases h7
  rename_i e2
  apply Nonempty.intro
  exact e2.symm.trans e1
}

lemma unit_cube_homeo_unit_ball {n}
    : Nonempty (Set.Icc (0 : Fin n → ℝ) 1 ≃ₜ Metric.closedBall (0 : Fin n → ℝ) 1 ) := by
  apply homeo_unit_ball _ (convex_Icc 0 1) isCompact_Icc
  have h1 : Set.Icc (0 : Fin n → ℝ) 1 = Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1) := by
    ext x; simp [Set.mem_Icc, Pi.le_def]
  rw [h1, interior_pi_set Set.finite_univ]
  exact Set.univ_pi_nonempty_iff.mpr fun _ => by
    rw [interior_Icc]; exact ⟨1/2, by norm_num, by norm_num⟩

lemma homeo_unit_cube_of_convex_compact {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (s: Set V) (hcvx : Convex ℝ s) (hcmpct : IsCompact s) (hne : s.Nonempty)
    : ∃ k, Nonempty (s ≃ₜ Set.Icc (0 : Fin k → ℝ) 1) := by {
  have := hne.coe_sort
  let W := affineSpan ℝ s
  obtain ⟨ps, hps⟩ := hne
  let pss : W := ⟨ps, mem_affineSpan ℝ hps⟩
  let g2 := AffineIsometryEquiv.constVSub ℝ pss
  let g1 : W → V := fun x ↦ x.1
  let s2 := g1 ⁻¹' s
  let s3 := g2.symm ⁻¹' s2
  have h32 : Convex ℝ s3 := by {
    exact hcvx.affine_preimage
      ((affineSpan ℝ s).subtype.comp
      (AffineIsometryEquiv.constVSub ℝ pss).symm.toAffineMap)
  }
  have h34 : (interior s3).Nonempty := by {
    refine (Convex.interior_nonempty_iff_affineSpan_eq_top h32).mpr ?_
    unfold s3
    rw [←AffineIsometryEquiv.coe_toAffineEquiv]
    rw [← AffineSubspace.comap_span]
    rw [affineSpan_coe_preimage_eq_top]
    rfl
  }
  let g3 := g1.comp g2.symm
  have h4 : Topology.IsEmbedding g3 := by {
    apply Topology.IsEmbedding.subtypeVal.comp g2.symm.toHomeomorph.isEmbedding
  }
  have h5 : Set.MapsTo g3 s3 s := by {
    intro w h1
    unfold s3 s2 at h1
    rwa [Set.mem_preimage, Set.mem_preimage] at h1
  }
  have h6 : Function.Surjective (Set.MapsTo.restrict g3 s3 s h5) := by {
    refine (Set.MapsTo.restrict_surjective_iff h5).mpr ?_
    refine Set.SurjOn.comp_right ?_ ?_
    exact AffineIsometryEquiv.surjective g2.symm
    intro v h1
    refine (Set.mem_image g1 (g1 ⁻¹' s) v).mpr ?_
    have h11 : v ∈ affineSpan ℝ s := mem_affineSpan ℝ h1
    use ⟨v, h11⟩
    simp only [Set.mem_preimage]
    apply And.intro h1 rfl
  }
  let e1 := (h4.restrict h5).toHomeomorphOfSurjective h6
  have h31 : IsCompact s3 := by {
    have h51 : _ → IsCompact Set.univ := (Homeomorph.isCompact_image e1).mp
    simp only [Set.image_univ, EquivLike.range_eq_univ] at h51
    apply isCompact_iff_isCompact_univ.mpr
    apply h51 $ isCompact_iff_isCompact_univ.mp hcmpct
  }
  obtain ⟨e2⟩ := homeo_unit_ball s3 h32 h31 h34
  let k := Module.finrank ℝ W.direction
  obtain ⟨e3⟩ := @unit_cube_homeo_unit_ball k
  have h2 : k = Module.finrank ℝ (Fin k → ℝ) := (Module.finrank_fin_fun ℝ).symm
  obtain ⟨e4⟩ := homeo_of_finrank_eq h2
  let e5 := (e1.symm.trans e2).trans (e4.trans e3.symm)
  use k
  exact Nonempty.intro e5
}

end

section

/- Brouwer fixed-point theorem:
Every continuous function mapping a nonempty compact convex set to itself has a fixed point
(the set should be a subset of a finite dimensional vector space).

https://en.wikipedia.org/wiki/Brouwer_fixed-point_theorem
-/

theorem brouwer_fixed_point {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    : ∀ (s : Set V), Convex ℝ s → IsCompact s → Set.Nonempty s →
    ∀ (f : C(s, s)), ∃ x, f x = x := by {
  intro s hcvx hcmpct hne f
  obtain ⟨k, ⟨e⟩ ⟩ := homeo_unit_cube_of_convex_compact s hcvx hcmpct hne
  let g := (toContinuousMap e).comp (f.comp (toContinuousMap e.symm))
  obtain ⟨y, hy⟩ := @fixed_point_unit_cube k g
  use (toContinuousMap e.symm) y
  have h1 : e.symm (e (f (e.symm y))) = e.symm y := congrArg e.symm hy
  rwa [e.symm_apply_apply] at h1
}

end

end MaxwellBrouwer

end

/- Source component: MaxwellRegular. -/
section

/-
The source-position coordinate and regular-value argument generalize the
merged proof of the Morse Maxwell counterexample from four fixed charges
to any finite family of signed charges.
-/

namespace OMA.MaxwellTransfer

open Arxiv.«2607.27197» Filter InnerProductSpace MeasureTheory
open scoped Topology Gradient RealInnerProductSpace

abbrev E := EuclideanSpace ℝ (Fin 3)

abbrev Dual := E →L[ℝ] ℝ

lemma grad_zero {V : E → ℝ} {x} :
    ∇ V x = 0 ↔ fderiv ℝ V x = 0 := by
  rw [← toDual_gradient]
  exact (toDual ℝ _).map_eq_zero_iff.symm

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
noncomputable def equivOfInj (L : E →L[ℝ] E) (h : Function.Injective L) : E ≃L[ℝ] E :=
  ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr h)
    (LinearMap.range_eq_top.mpr ((LinearMap.injective_iff_surjective (f := L.toLinearMap)).mp h))
end OMA.MaxwellTransfer

end

/- Source component: MaxwellSignPolynomials. -/
section

/- Polynomial equations for signed distances and the perturbed coordinate force. -/

namespace OMA.MaxwellTransfer

open MvPolynomial
open scoped Pointwise

abbrev ChartVars (n : ℕ) := Fin n ⊕ Fin 3

def chartWeight {n : ℕ} : ChartVars n → ℕ :=
  Sum.elim (fun _ => 2) (fun _ => 1)

end OMA.MaxwellTransfer
namespace OMA.MaxwellTransfer
open MvPolynomial
abbrev OneRadiusVars := ChartVars 1

noncomputable def radiusLift (a x : E) : OneRadiusVars → ℝ :=
  Sum.elim (fun _ => ‖x - a‖) (fun k => x k)

noncomputable def radiusField (a : E) (p : Fin 3 → MvPolynomial OneRadiusVars ℝ) (x : E) : E :=
  WithLp.toLp 2 (fun k => eval (radiusLift a x) (p k))
end OMA.MaxwellTransfer

end

/- Source component: MaxwellInverseApprox. -/
section

/- Polynomial approximation of the inverse cube of a radius on a fixed positive interval. -/

open scoped BigOperators NNReal ENNReal
open Polynomial

namespace MaxwellInverseApprox

/-- The cubic inverse radius is approximable on the normalization interval with degree linear in
the number of requested binary accuracy levels. -/
theorem inverseCube_approx :
    ∃ D : ℕ, ∀ k : ℕ, ∃ P : ℝ[X], P.natDegree ≤ D * (k + 1) ∧
      ∀ z : ℝ, (1 / 8 : ℝ) ≤ z → z ≤ 12 →
        |P.eval z - 1 / (Real.sqrt z) ^ 3| ≤ (1 / 4 : ℝ) ^ k / 1000 := by
  let c : ℕ → ℝ := fun i => Ring.choose ((3 / 2 : ℝ) + i - 1) i
  let f : ℝ → ℝ := fun y => 1 / (1 - y) ^ (3 / 2 : ℝ)
  have hseries : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℝ c) 0 1 :=
    Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (3 / 2)
  have hr : ((191 / 192 : ℝ≥0) : ℝ≥0∞) < 1 := by
    change ((191 / 192 : ℝ≥0) : ℝ≥0∞) < ((1 : ℝ≥0) : ℝ≥0∞)
    apply ENNReal.coe_lt_coe.mpr
    apply NNReal.coe_lt_coe.mp
    norm_num
  obtain ⟨a, ha, C₀, hC₀, happrox⟩ := hseries.uniform_geometric_approx hr
  obtain ⟨D, hD⟩ := exists_pow_lt_of_lt_one
    (show 0 < min (1 / 4 : ℝ) (1 / (1000 * C₀)) by positivity) ha.2
  have hD₁ : a ^ D ≤ (1 / 4 : ℝ) := hD.le.trans (min_le_left _ _)
  have hD₂ : C₀ * a ^ D ≤ (1 / 1000 : ℝ) := by
    calc
      C₀ * a ^ D ≤ C₀ * (1 / (1000 * C₀)) :=
        mul_le_mul_of_nonneg_left (hD.le.trans (min_le_right _ _)) hC₀.le
      _ = 1 / 1000 := by field_simp
  refine ⟨D, fun k => ?_⟩
  let L := D * (k + 1)
  let B : ℝ[X] := 1 - C (1 / 12 : ℝ) * X
  let s : ℝ := 1 / (Real.sqrt 12) ^ 3
  let P : ℝ[X] := C s * ∑ i ∈ Finset.range L, C (c i) * B ^ i
  have hB : B.natDegree ≤ 1 := by
    unfold B
    have hX : (C (1 / 12 : ℝ) * X).natDegree ≤ 1 :=
      (natDegree_C_mul_le (1 / 12 : ℝ) (X : ℝ[X])).trans_eq natDegree_X
    simpa using natDegree_sub_le_of_le (show (1 : ℝ[X]).natDegree ≤ 1 by simp) hX
  refine ⟨P, ?_, fun z hz hz' => ?_⟩
  · refine (natDegree_C_mul_le _ _).trans (natDegree_sum_le_of_forall_le _ _ ?_)
    intro i hi
    refine (natDegree_C_mul_le _ _).trans ((natDegree_pow_le_of_le i hB).trans ?_)
    simpa using (Finset.mem_range.mp hi).le
  let y : ℝ := 1 - z / 12
  have hy : y ∈ Metric.ball (0 : ℝ) (191 / 192 : ℝ≥0) := by
    have hnonneg : 0 ≤ y := by dsimp [y]; linarith
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
    norm_num
    dsimp [y]
    linarith
  have hys : 1 - y = z / 12 := by dsimp [y]; ring
  have hpos : 0 ≤ 1 - y := by rw [hys]; positivity
  have hpow : (1 - y) ^ (3 / 2 : ℝ) = (Real.sqrt (1 - y)) ^ 3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hpos]
    norm_num
  have hscale : 1 / (Real.sqrt z) ^ 3 = s * f y := by
    have hsqrt : Real.sqrt z = Real.sqrt 12 * Real.sqrt (1 - y) := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 12), hys]
      congr 1
      ring
    rw [hsqrt, mul_pow]
    simp [s, f, hpow, one_div, _root_.mul_inv_rev, mul_comm]
  have hs₀ : 0 ≤ s := by dsimp [s]; positivity
  have hs₁ : s ≤ 1 := by
    have h : 1 ≤ Real.sqrt 12 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    exact div_le_one_of_le₀ (one_le_pow₀ h) (by positivity)
  have hBeval : B.eval z = y := by
    simp only [B, eval_sub, eval_one, eval_mul, eval_C, eval_X]
    dsimp [y]
    ring
  have hPeval : P.eval z = s * (FormalMultilinearSeries.ofScalars ℝ c).partialSum L y := by
    simp only [P, eval_mul, eval_C, eval_finsetSum, eval_pow, hBeval,
      FormalMultilinearSeries.partialSum, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  have hLK : C₀ * a ^ L ≤ (1 / 4 : ℝ) ^ k / 1000 := by
    have hD₀ : 0 ≤ a ^ D := pow_nonneg ha.1.le _
    calc
      C₀ * a ^ L = (C₀ * a ^ D) * (a ^ D) ^ k := by
        rw [show L = D * (k + 1) by rfl, pow_mul, pow_succ]
        ring
      _ ≤ (1 / 1000 : ℝ) * (1 / 4 : ℝ) ^ k :=
        mul_le_mul hD₂ (pow_le_pow_left₀ hD₀ hD₁ _) (pow_nonneg hD₀ _) (by norm_num)
      _ = (1 / 4 : ℝ) ^ k / 1000 := by ring
  rw [hPeval, hscale, ← mul_sub, abs_mul, abs_of_nonneg hs₀]
  apply (mul_le_of_le_one_left (abs_nonneg _) hs₁).trans
  have h := happrox y hy L
  rw [zero_add, Real.norm_eq_abs, abs_sub_comm] at h
  exact h.trans hLK

/-- The same bound in relative-error form, useful for sums of Coulomb forces. -/
theorem inverseCube_relApprox :
    ∃ D : ℕ, ∀ k : ℕ, ∃ P : ℝ[X], P.natDegree ≤ D * (k + 1) ∧
      ∀ z : ℝ, (1 / 8 : ℝ) ≤ z → z ≤ 12 →
        |(Real.sqrt z) ^ 3 * P.eval z - 1| ≤ (1 / 4 : ℝ) ^ k / 1000 := by
  obtain ⟨D, hD⟩ := inverseCube_approx
  refine ⟨4 * D, fun k => ?_⟩
  obtain ⟨P, hdeg, hP⟩ := hD (k + 3)
  have hNat : k + 3 + 1 ≤ 4 * (k + 1) := by omega
  refine ⟨P, hdeg.trans ?_, fun z hz hz' => ?_⟩
  · calc
      D * (k + 3 + 1) ≤ D * (4 * (k + 1)) := Nat.mul_le_mul_left D hNat
      _ = (4 * D) * (k + 1) := by ac_rfl
  have hz₀ : 0 < z := by linarith
  let r := Real.sqrt z
  have hr₀ : 0 < r := Real.sqrt_pos.mpr hz₀
  have hr₄ : r ≤ 4 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have hr₆₄ : r ^ 3 ≤ 64 := by
    have h := pow_le_pow_left₀ hr₀.le hr₄ 3
    norm_num at h
    exact h
  have hmul : r ^ 3 * P.eval z - 1 = r ^ 3 * (P.eval z - 1 / r ^ 3) := by
    field_simp [hr₀.ne']
  change |r ^ 3 * P.eval z - 1| ≤ _
  rw [hmul, abs_mul, abs_of_nonneg (pow_nonneg hr₀.le _)]
  calc
    _ ≤ 64 * ((1 / 4 : ℝ) ^ (k + 3) / 1000) :=
      mul_le_mul hr₆₄ (hP z hz hz') (abs_nonneg _) (by norm_num)
    _ = (1 / 4 : ℝ) ^ k / 1000 := by
      rw [pow_add]
      ring

end MaxwellInverseApprox

end

/- Source component: MaxwellConditionChart. -/
section

/- Uniform positive distance scalings on a nearest-site chart. -/

namespace OMA.MaxwellCondition

variable {E : Type*} [PseudoMetricSpace E]

/-- Freeze which sites use the moving distance, using the center x of the chart. -/
noncomputable def chartScale {n : ℕ} (a : Fin n → E) (i j : Fin n) (x y : E) : ℝ :=
  if dist (a i) (a j) ≤ dist x (a i) then dist y (a i) else dist (a i) (a j)

lemma chartScale_bounds {n : ℕ} (a : Fin n → E) (i : Fin n) {x y : E}
    (hr : 0 < dist x (a i)) (hi : ∀ j, dist x (a i) ≤ dist x (a j))
    (hxy : dist x y ≤ dist x (a i) / 4) (j : Fin n) :
    0 < chartScale a i j x y ∧
      (3 / 8 : ℝ) ≤ dist y (a j) / chartScale a i j x y ∧
      dist y (a j) / chartScale a i j x y ≤ 10 / 3 := by
  let r := dist x (a i)
  let d := dist (a i) (a j)
  let u := dist y (a i)
  let v := dist y (a j)
  have hu₁ : 3 * r / 4 ≤ u := by
    have h := dist_triangle x y (a i)
    dsimp [r, u] at *
    linarith
  have hu₂ : u ≤ 5 * r / 4 := by
    have h := dist_triangle y x (a i)
    rw [dist_comm y x] at h
    dsimp [r, u] at *
    linarith
  have hv₁ : 3 * r / 4 ≤ v := by
    have h := dist_triangle x y (a j)
    dsimp [r, v] at *
    linarith [hi j]
  have hv₂ : d - 5 * r / 4 ≤ v := by
    have h := dist_triangle (a i) y (a j)
    rw [dist_comm (a i) y] at h
    dsimp [d, u, v] at *
    linarith
  have hv₃ : v ≤ 5 * r / 4 + d := by
    have h := dist_triangle y (a i) (a j)
    dsimp [d, u, v] at *
    linarith
  have hre : 0 < r := hr
  by_cases hd : d ≤ r
  · have hu : 0 < u := by linarith
    have hs : chartScale a i j x y = u := if_pos hd
    rw [hs]
    refine ⟨hu, (le_div_iff₀ hu).2 ?_, (div_le_iff₀ hu).2 ?_⟩
    · linarith
    · linarith
  · have hd' : r < d := lt_of_not_ge hd
    have hdp : 0 < d := hre.trans hd'
    have hs : chartScale a i j x y = d := if_neg hd
    rw [hs]
    refine ⟨hdp, (le_div_iff₀ hdp).2 ?_, (div_le_iff₀ hdp).2 ?_⟩
    · linarith
    · linarith

lemma chartScale_sq_bounds {n : ℕ} (a : Fin n → E) (i : Fin n) {x y : E}
    (hr : 0 < dist x (a i)) (hi : ∀ j, dist x (a i) ≤ dist x (a j))
    (hxy : dist x y ≤ dist x (a i) / 4) (j : Fin n) :
    (dist y (a j) / chartScale a i j x y) ^ 2 ∈ Set.Icc (1 / 8 : ℝ) 12 := by
  obtain ⟨_, hlo, hhi⟩ := chartScale_bounds a i hr hi hxy j
  have hp : 0 ≤ dist y (a j) / chartScale a i j x y := (by norm_num : (0 : ℝ) ≤ 3 / 8).trans hlo
  constructor
  · have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 8) hlo 2
    exact (by norm_num : (1 / 8 : ℝ) ≤ (3 / 8) ^ 2).trans h
  · have h := pow_le_pow_left₀ hp hhi 2
    exact h.trans (by norm_num)

/-- The active sites are the prefix cut out by a distance threshold. -/
noncomputable def nearSites {n : ℕ} (a : Fin n → E) (i : Fin n) (r : ℝ) : Finset (Fin n) :=
  Finset.univ.filter (fun j => dist (a i) (a j) ≤ r)

private lemma nearSites_mono {n : ℕ} (a : Fin n → E) (i : Fin n) :
    Monotone (nearSites a i) := by
  intro r s hrs j hj
  simp only [nearSites, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact hj.trans hrs

private lemma nearSites_card_pos {n : ℕ} (a : Fin n → E) (i : Fin n) {r : ℝ} (hr : 0 ≤ r) :
    0 < (nearSites a i r).card := by
  apply Finset.card_pos.mpr
  exact ⟨i, by simp [nearSites, hr]⟩

/-- Every active set contains the nearest site, and the chain of active sets
has at most one set of each nonzero cardinality. -/
lemma nearSites_encard_le {n : ℕ} (a : Fin n → E) (i : Fin n) :
    (nearSites a i '' Set.Ici (0 : ℝ)).encard ≤ (n : ℕ∞) := by
  rw [← Set.Nat.encard_range n]
  refine Set.encard_le_encard_of_injOn (f := fun s : Finset (Fin n) => s.card - 1) ?_ ?_
  · rintro s ⟨r, hr, rfl⟩
    have hpos := nearSites_card_pos a i hr
    have hle := Finset.card_le_univ (nearSites a i r)
    rw [Fintype.card_fin] at hle
    change (nearSites a i r).card - 1 < n
    omega
  · rintro s ⟨r, hr, rfl⟩ t ⟨u, hu, rfl⟩ h
    have hrpos := nearSites_card_pos a i hr
    have hupos := nearSites_card_pos a i hu
    have hcard : (nearSites a i r).card = (nearSites a i u).card := by
      change (nearSites a i r).card - 1 = (nearSites a i u).card - 1 at h
      omega
    rcases le_total r u with hru | hur
    · exact Finset.eq_of_subset_of_card_le (nearSites_mono a i hru) hcard.ge
    · exact (Finset.eq_of_subset_of_card_le (nearSites_mono a i hur) hcard.le).symm

end OMA.MaxwellCondition

end

/- Source component: MaxwellConditionLabels. -/
section

/- Partition a finite set by nearest site and active distance prefix. -/
namespace OMA.MaxwellCondition
open scoped BigOperators
variable {E : Type*} [PseudoMetricSpace E]

theorem chartLabels {n : ℕ} (hn : 0 < n) (a : Fin n → E) :
    ∃ (site : Fin (n^2) → Fin n) (active : Fin (n^2) → Finset (Fin n)) (tag : E → Fin (n^2)),
      ∀ x, (∀ j, dist x (a (site (tag x))) ≤ dist x (a j)) ∧
        active (tag x) = nearSites a (site (tag x)) (dist x (a (site (tag x)))) := by
  classical
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have ex (x : E) : ∃ i, ∀ j, dist x (a i) ≤ dist x (a j) := by
    obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ (fun j => dist x (a j)) Finset.univ_nonempty
    exact ⟨i,fun j => hi j (Finset.mem_univ j)⟩
  choose i hi using ex
  let near (x : E) := nearSites a (i x) (dist x (a (i x)))
  have hpos (x : E) : 0 < (near x).card :=
    Finset.card_pos.mpr ⟨i x,by simp [near,nearSites,dist_nonneg]⟩
  let rank (x : E) : Fin n := ⟨(near x).card - 1, by
    have h := Finset.card_le_univ (near x)
    rw [Fintype.card_fin] at h
    have := hpos x
    omega⟩
  let e : (Fin n × Fin n) ≃ Fin (n^2) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_prod, pow_two])
  let tag (x : E) := e (i x, rank x)
  let rep (b : Fin (n^2)) := if h : ∃ x, tag x = b then near h.choose else ∅
  refine ⟨fun b => (e.symm b).1, rep, tag, ?_⟩
  intro x
  simp only [tag, Equiv.symm_apply_apply]
  refine ⟨hi x,?_⟩
  have hx : ∃ z, tag z = tag x := ⟨x,rfl⟩
  change rep (tag x) = near x
  rw [show rep (tag x) = near hx.choose by simp [rep,hx]]
  have he := e.injective hx.choose_spec
  have hsite : i hx.choose = i x := congrArg Prod.fst he
  have hsame : (near hx.choose).card - 1 = (near x).card - 1 :=
    congrArg (fun z : Fin n × Fin n => z.2.val) he
  have hcard : (near hx.choose).card = (near x).card := by
    have := hpos hx.choose
    have := hpos x
    omega
  have hmono (j : Fin n) : Monotone (nearSites a j) := by
    intro r t h k hk
    simp only [nearSites, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact hk.trans h
  rcases le_total (dist hx.choose (a (i x))) (dist x (a (i x))) with h | h
  · apply Finset.eq_of_subset_of_card_le _ hcard.ge
    simpa [near,hsite] using hmono (i x) h
  · symm
    apply Finset.eq_of_subset_of_card_le _ hcard.le
    simpa [near,hsite] using hmono (i x) h

end OMA.MaxwellCondition

end

/- Source component: MaxwellConditionChartPolynomial. -/
section

/- Weighted spatial polynomials for the nearest-site approximation chart. -/

namespace OMA.MaxwellCondition

open MvPolynomial
open OMA.MaxwellTransfer (ChartVars chartWeight)
open scoped Polynomial Pointwise

abbrev ConditionVars := ChartVars 1
abbrev ConditionPolynomial := MvPolynomial ConditionVars ℝ

private noncomputable def radiusVar : ConditionPolynomial := X (.inl 0)

private noncomputable def displacement (a : Fin 3 → ℝ) (k : Fin 3) : ConditionPolynomial :=
  X (.inr k) - C (a k)

private noncomputable def squaredDisplacement (a : Fin 3 → ℝ) : ConditionPolynomial :=
  ∑ k, displacement a k ^ 2

private noncomputable def activePolynomial (P : ℝ[X]) (L : ℕ) (a : Fin 3 → ℝ) :
    ConditionPolynomial :=
  ∑ l ∈ Finset.range (L + 1),
    C (P.coeff l) * squaredDisplacement a ^ l * radiusVar ^ (2 * L - 2 * l)

private noncomputable def inactivePolynomial (P : ℝ[X]) (L : ℕ) (d : ℝ)
    (a : Fin 3 → ℝ) : ConditionPolynomial :=
  C ((d ^ 3)⁻¹) * radiusVar ^ (2 * L + 3) *
    ∑ l ∈ Finset.range (L + 1), C (P.coeff l) * (squaredDisplacement a * C ((d ^ 2)⁻¹)) ^ l

/-- The spatial coordinate numerator after multiplying by the moving radius to power 2L+3. -/
noncomputable def chartPolynomial {n : ℕ} (a : Fin n → Fin 3 → ℝ) (q d : Fin n → ℝ)
    (near : Finset (Fin n)) (P : ℝ[X]) (L : ℕ) (k : Fin 3) : ConditionPolynomial :=
  ∑ j, C (q j) * displacement (a j) k *
    if j ∈ near then activePolynomial P L (a j) else inactivePolynomial P L (d j) (a j)

private def ConditionWeightLE {ι : Type*} (w : ι → ℕ) (p : MvPolynomial ι ℝ) (N : ℕ) : Prop :=
  ∀ d ∈ p.support, Finsupp.weight w d ≤ N

private lemma conditionWeightLE_C {ι : Type*} (w : ι → ℕ) (c : ℝ) :
    ConditionWeightLE w (C c) 0 := by
  classical
  intro d hd
  have he : d = 0 := Finset.mem_singleton.mp (support_monomial_subset hd)
  simp [he]

private lemma conditionWeightLE_X {ι : Type*} (w : ι → ℕ) (i : ι) :
    ConditionWeightLE w (X i) (w i) := by
  intro d hd
  rw [support_X, Finset.mem_singleton] at hd
  simp [hd, Finsupp.weight_single]

private lemma conditionWeightLE_sub {ι : Type*} (w : ι → ℕ) {p q : MvPolynomial ι ℝ} {N : ℕ}
    (hp : ConditionWeightLE w p N) (hq : ConditionWeightLE w q N) : ConditionWeightLE w (p - q) N := by
  classical
  intro d hd
  rcases Finset.mem_union.mp (support_sub ι p q hd) with h | h
  · exact hp _ h
  · exact hq _ h

private lemma conditionWeightLE_mul {ι : Type*} (w : ι → ℕ) {p q : MvPolynomial ι ℝ} {M N : ℕ}
    (hp : ConditionWeightLE w p M) (hq : ConditionWeightLE w q N) : ConditionWeightLE w (p * q) (M + N) := by
  classical
  intro d hd
  obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (support_mul p q hd)
  rw [map_add]
  exact Nat.add_le_add (hp _ hu) (hq _ hv)

private lemma conditionWeightLE_pow {ι : Type*} (w : ι → ℕ) {p : MvPolynomial ι ℝ} {N : ℕ}
    (hp : ConditionWeightLE w p N) (k : ℕ) : ConditionWeightLE w (p ^ k) (k * N) := by
  induction k with
  | zero => simpa using conditionWeightLE_C w 1
  | succ k ih => simpa [pow_succ, Nat.succ_mul] using conditionWeightLE_mul w ih hp

private lemma conditionWeightLE_sum {ι α : Type*} (w : ι → ℕ) {s : Finset α}
    {f : α → MvPolynomial ι ℝ} {N : ℕ} (hf : ∀ j ∈ s, ConditionWeightLE w (f j) N) :
    ConditionWeightLE w (∑ j ∈ s, f j) N := by
  classical
  intro d hd
  obtain ⟨j, hj, hdj⟩ := Finset.mem_biUnion.mp (support_sum hd)
  exact hf j hj d hdj

private lemma weightLE_weaken {p : ConditionPolynomial} {M N : ℕ}
    (hp : ConditionWeightLE chartWeight p M) (hle : M ≤ N) :
    ConditionWeightLE chartWeight p N :=
  fun d hd => (hp d hd).trans hle

private lemma radius_weight : ConditionWeightLE chartWeight radiusVar 2 :=
  conditionWeightLE_X chartWeight (.inl 0)

private lemma displacement_weight (a : Fin 3 → ℝ) (k : Fin 3) :
    ConditionWeightLE chartWeight (displacement a k) 1 := by
  apply conditionWeightLE_sub
  · exact conditionWeightLE_X chartWeight (.inr k)
  · exact weightLE_weaken (conditionWeightLE_C chartWeight _) (by decide)

private lemma squaredDisplacement_weight (a : Fin 3 → ℝ) :
    ConditionWeightLE chartWeight (squaredDisplacement a) 2 := by
  apply conditionWeightLE_sum
  intro k _
  exact conditionWeightLE_pow chartWeight (displacement_weight a k) 2

private lemma activePolynomial_weight (P : ℝ[X]) (L : ℕ) (a : Fin 3 → ℝ) :
    ConditionWeightLE chartWeight (activePolynomial P L a) (6 * L + 6) := by
  apply conditionWeightLE_sum
  intro l hl
  have hle : l ≤ L := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
  apply weightLE_weaken
    (conditionWeightLE_mul chartWeight
      (conditionWeightLE_mul chartWeight (conditionWeightLE_C chartWeight _)
        (conditionWeightLE_pow chartWeight (squaredDisplacement_weight a) l))
      (conditionWeightLE_pow chartWeight radius_weight (2 * L - 2 * l)))
  omega

private lemma inactivePolynomial_weight (P : ℝ[X]) (L : ℕ) (d : ℝ) (a : Fin 3 → ℝ) :
    ConditionWeightLE chartWeight (inactivePolynomial P L d a) (6 * L + 6) := by
  have hinner : ConditionWeightLE chartWeight
      (∑ l ∈ Finset.range (L + 1), C (P.coeff l) *
        (squaredDisplacement a * C ((d ^ 2)⁻¹)) ^ l) (2 * L) := by
    apply conditionWeightLE_sum
    intro l hl
    have hle : l ≤ L := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
    apply weightLE_weaken
      (conditionWeightLE_mul chartWeight (conditionWeightLE_C chartWeight _)
        (conditionWeightLE_pow chartWeight
          (conditionWeightLE_mul chartWeight (squaredDisplacement_weight a)
            (conditionWeightLE_C chartWeight _)) l))
    omega
  apply weightLE_weaken
    (conditionWeightLE_mul chartWeight
      (conditionWeightLE_mul chartWeight (conditionWeightLE_C chartWeight _)
        (conditionWeightLE_pow chartWeight radius_weight (2 * L + 3))) hinner)
  omega

theorem chartPolynomial_weight_le {n : ℕ} (a : Fin n → Fin 3 → ℝ) (q d : Fin n → ℝ)
    (near : Finset (Fin n)) (P : ℝ[X]) (L : ℕ) (k : Fin 3)
    {e : ConditionVars →₀ ℕ} (he : e ∈ (chartPolynomial a q d near P L k).support) :
    Finsupp.weight chartWeight e ≤ 6 * L + 7 := by
  refine (conditionWeightLE_sum chartWeight (s := Finset.univ) ?_) e he
  intro j _
  have hf : ConditionWeightLE chartWeight
      (if j ∈ near then activePolynomial P L (a j) else inactivePolynomial P L (d j) (a j))
      (6 * L + 6) := by
    split
    · exact activePolynomial_weight P L (a j)
    · exact inactivePolynomial_weight P L (d j) (a j)
  apply weightLE_weaken
    (conditionWeightLE_mul chartWeight
      (conditionWeightLE_mul chartWeight (conditionWeightLE_C chartWeight _)
        (displacement_weight (a j) k)) hf)
  omega

private lemma eval_displacement (u : ℝ) (x a : Fin 3 → ℝ) (k : Fin 3) :
    eval (Sum.elim (fun _ : Fin 1 => u) x) (displacement a k) = x k - a k := by
  simp [displacement]

private lemma eval_squaredDisplacement (u : ℝ) (x a : Fin 3 → ℝ) :
    eval (Sum.elim (fun _ : Fin 1 => u) x) (squaredDisplacement a) =
      ∑ k, (x k - a k) ^ 2 := by
  simp [squaredDisplacement, eval_displacement]

private lemma eval_activePolynomial (P : ℝ[X]) (L : ℕ) (hP : P.natDegree ≤ L)
    (u : ℝ) (hu : u ≠ 0) (x a : Fin 3 → ℝ) :
    eval (Sum.elim (fun _ : Fin 1 => u) x) (activePolynomial P L a) =
      (u ^ (2 * L + 3) * (u ^ 3)⁻¹) *
        P.eval ((∑ k, (x k - a k) ^ 2) / u ^ 2) := by
  have hpow : u ^ (2 * L + 3) * (u ^ 3)⁻¹ = u ^ (2 * L) := by
    rw [pow_add, mul_assoc, mul_inv_cancel₀ (pow_ne_zero 3 hu), mul_one]
  rw [hpow, Polynomial.eval_eq_sum_range' (Nat.lt_succ_iff.mpr hP), Finset.mul_sum]
  simp only [activePolynomial, map_sum, map_mul, eval_C, map_pow, eval_squaredDisplacement,
    radiusVar, eval_X, Sum.elim_inl]
  apply Finset.sum_congr rfl
  intro l hl
  have hle : l ≤ L := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
  rw [pow_sub₀ u hu (by omega : 2 * l ≤ 2 * L), div_pow, ← pow_mul, div_eq_mul_inv]
  ring

private lemma eval_inactivePolynomial (P : ℝ[X]) (L : ℕ) (hP : P.natDegree ≤ L)
    (u d : ℝ) (x a : Fin 3 → ℝ) :
    eval (Sum.elim (fun _ : Fin 1 => u) x) (inactivePolynomial P L d a) =
      ((d ^ 3)⁻¹ * u ^ (2 * L + 3)) *
        P.eval ((∑ k, (x k - a k) ^ 2) / d ^ 2) := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_iff.mpr hP)]
  simp [inactivePolynomial, radiusVar, eval_squaredDisplacement, div_eq_mul_inv]

theorem eval_chartPolynomial {n : ℕ} (a : Fin n → Fin 3 → ℝ) (q d : Fin n → ℝ)
    (near : Finset (Fin n)) (P : ℝ[X]) (L : ℕ) (hP : P.natDegree ≤ L)
    (u : ℝ) (hu : u ≠ 0) (x : Fin 3 → ℝ) (k : Fin 3) :
    eval (Sum.elim (fun _ : Fin 1 => u) x) (chartPolynomial a q d near P L k) =
      u ^ (2 * L + 3) * ∑ j,
        let s := if j ∈ near then u else d j
        (q j * (s ^ 3)⁻¹ * P.eval ((∑ l, (x l - a j l) ^ 2) / s ^ 2)) *
          (x k - a j k) := by
  rw [Finset.mul_sum]
  simp only [chartPolynomial, map_sum, map_mul, eval_C, eval_displacement]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j ∈ near
  · simp only [hj, if_true, eval_activePolynomial P L hP u hu]
    ring
  · simp only [hj, if_false, eval_inactivePolynomial P L hP]
    ring

end OMA.MaxwellCondition

end

/- Source component: MaxwellConditionApproxField. -/
section

/- Uniform approximation of the Coulomb force on a frozen nearest-site chart. -/

namespace OMA.MaxwellCondition

open OMA.MaxwellTransfer (E force coulomb)
open scoped Polynomial

noncomputable def absoluteForceScale {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (x : E) : ℝ :=
  ∑ j, |q j| / dist x (a j) ^ 2

/-- Replace the inverse cube on each frozen chart scale by a polynomial
in the squared normalized distance. -/
noncomputable def approxForce {n : ℕ} (P : ℝ[X]) (q : Fin n → ℝ) (a : Fin n → E)
    (i : Fin n) (x y : E) : E :=
  ∑ j, (q j * (chartScale a i j x y ^ 3)⁻¹ *
    P.eval ((dist y (a j) / chartScale a i j x y) ^ 2)) • (y - a j)

private lemma termFactor_bound {d t s : ℝ} (hd : 0 < d) (ht : 3 * d / 4 ≤ t)
    (hs : 0 < s) (hlo : (3 / 8 : ℝ) ≤ t / s) (hhi : t / s ≤ 10 / 3) :
    (s ^ 3)⁻¹ * t ≤ 128 / d ^ 2 := by
  have htpos : 0 < t := by linarith
  have hratio : 0 ≤ t / s := (by norm_num : (0 : ℝ) ≤ 3 / 8).trans hlo
  have hpow : (t / s) ^ 3 ≤ 4 ^ 3 :=
    pow_le_pow_left₀ hratio (hhi.trans (by norm_num)) 3
  have hdist : (3 * d / 4) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by positivity) ht 2
  calc
    (s ^ 3)⁻¹ * t = (t / s) ^ 3 / t ^ 2 := by
      field_simp [hs.ne', htpos.ne']
    _ ≤ 4 ^ 3 / t ^ 2 := div_le_div_of_nonneg_right hpow (sq_nonneg _)
    _ ≤ 128 / d ^ 2 := by
      apply (div_le_div_iff₀ (by positivity : 0 < t ^ 2) (by positivity : 0 < d ^ 2)).2
      nlinarith

theorem approxForce_error_le {n : ℕ} (P : ℝ[X]) (q : Fin n → ℝ) (a : Fin n → E)
    (i : Fin n) {x y : E} (hr : 0 < dist x (a i))
    (hi : ∀ j, dist x (a i) ≤ dist x (a j))
    (hxy : dist x y ≤ dist x (a i) / 4)
    {ε : ℝ}
    (hP : ∀ z ∈ Set.Icc (1 / 8 : ℝ) 12, |P.eval z - (Real.sqrt z ^ 3)⁻¹| ≤ ε) :
    ‖approxForce P q a i x y - force q a y‖ ≤ 128 * ε * absoluteForceScale q a x := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hP 1 (by norm_num))
  rw [approxForce, force, ← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  rw [absoluteForceScale, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  let s := chartScale a i j x y
  let t := dist y (a j)
  let d := dist x (a j)
  let z := (t / s) ^ 2
  obtain ⟨hs, hlo, hhi⟩ := chartScale_bounds a i hr hi hxy j
  have hzd : z ∈ Set.Icc (1 / 8 : ℝ) 12 := chartScale_sq_bounds a i hr hi hxy j
  have hd : 0 < d := hr.trans_le (hi j)
  have htd : 3 * d / 4 ≤ t := by
    have ht := dist_triangle x y (a j)
    dsimp [d, t] at *
    linarith [hi j]
  have ht : 0 < t := by linarith
  have hzsqrt : Real.sqrt z = t / s := Real.sqrt_sq (div_nonneg ht.le hs.le)
  have hscale : (s ^ 3)⁻¹ * (Real.sqrt z ^ 3)⁻¹ = (t ^ 3)⁻¹ := by
    rw [hzsqrt, div_pow, inv_div, div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 3 hs.ne'), one_mul]
  have hnorm : ‖y - a j‖ = t := (dist_eq_norm _ _).symm
  have heq :
      (q j * (s ^ 3)⁻¹ * P.eval z) • (y - a j) - q j • coulomb (y - a j) =
        (q j * (s ^ 3)⁻¹ * (P.eval z - (Real.sqrt z ^ 3)⁻¹)) • (y - a j) := by
    rw [coulomb, hnorm, smul_smul, ← sub_smul]
    congr 1
    rw [mul_sub, mul_assoc (q j) (s ^ 3)⁻¹ (Real.sqrt z ^ 3)⁻¹, hscale]
  change ‖(q j * (s ^ 3)⁻¹ * P.eval z) • (y - a j) - q j • coulomb (y - a j)‖ ≤
    128 * ε * (|q j| / d ^ 2)
  rw [heq, norm_smul, hnorm, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_pos (by positivity : 0 < (s ^ 3)⁻¹)]
  have hfac : (s ^ 3)⁻¹ * t ≤ 128 / d ^ 2 := termFactor_bound hd htd hs hlo hhi
  calc
    |q j| * (s ^ 3)⁻¹ * |P.eval z - (Real.sqrt z ^ 3)⁻¹| * t =
        (|q j| * |P.eval z - (Real.sqrt z ^ 3)⁻¹|) * ((s ^ 3)⁻¹ * t) := by ring
    _ ≤ (|q j| * ε) * (128 / d ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hP z hzd) (abs_nonneg _)) hfac
        (by positivity) (by positivity)
    _ = 128 * ε * (|q j| / d ^ 2) := by ring

section CoordinateLink

open MvPolynomial

theorem eval_chartPolynomial_eq_approxForce {n : ℕ} (P : ℝ[X]) (q : Fin n → ℝ) (a : Fin n → E)
    (i : Fin n) (x y : E) (L : ℕ) (hP : P.natDegree ≤ L) (hu : dist y (a i) ≠ 0)
    (k : Fin 3) :
    eval (Sum.elim (fun _ : Fin 1 => dist y (a i)) (fun l => y l))
      (chartPolynomial (fun j l => a j l) q (fun j => dist (a i) (a j))
        (nearSites a i (dist x (a i))) P L k) =
      dist y (a i) ^ (2 * L + 3) * (approxForce P q a i x y) k := by
  rw [eval_chartPolynomial _ _ _ _ P L hP _ hu]
  congr 1
  change _ = (WithLp.ofLp (approxForce P q a i x y)) k
  simp only [approxForce, WithLp.ofLp_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  have hs : (if j ∈ nearSites a i (dist x (a i)) then dist y (a i) else dist (a i) (a j)) =
      chartScale a i j x y := by
    simp [nearSites, chartScale]
  have hdist : (∑ l, (y l - a j l) ^ 2) = dist y (a j) ^ 2 := by
    simp only [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply]
  simp only [hs, hdist, ← div_pow, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul, WithLp.ofLp_sub, Pi.sub_apply]

end CoordinateLink

end OMA.MaxwellCondition

end

/- Source component: MaxwellConditionSmooth. -/
section

/- Smooth dependence of polynomial evaluations along a single radius graph. -/
open scoped Topology
namespace OMA.MaxwellCondition
open MvPolynomial OMA.MaxwellTransfer

lemma eval_contDiffAt {ι : Type*} (p : MvPolynomial ι ℝ) (z : E → ι → ℝ) (x : E)
    (hz : ∀ i, ContDiffAt ℝ 1 (fun y => z y i) x) :
    ContDiffAt ℝ 1 (fun y => eval (z y) p) x := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa only [eval_C] using (contDiffAt_const : ContDiffAt ℝ 1 (fun _ : E => c) x)
  | add p q hp hq => simpa only [eval_add] using hp.add hq
  | mul_X p i hp => simpa only [eval_mul, eval_X] using hp.mul (hz i)

lemma radius_field_smooth (a : E) (p : Fin 3 → MvPolynomial OneRadiusVars ℝ)
    {x : E} (hx : x ≠ a) :
    ContDiffAt ℝ 1 (fun y : E => WithLp.toLp 2 (fun k => eval
      (Sum.elim (fun _ : Fin 1 => ‖y-a‖) (fun k => y k)) (p k))) x := by
  apply (contDiffAt_piLp 2).2
  intro k
  apply eval_contDiffAt (p k) (fun y => Sum.elim (fun _ : Fin 1 => ‖y-a‖) (fun k => y k)) x
  intro i
  cases i with
  | inl i => exact (contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.mpr hx)
  | inr j => exact (contDiff_piLp_apply 2).contDiffAt

end OMA.MaxwellCondition

end

/- Source component: MaxwellConditionSard. -/
section

/- Regular right-hand sides for a field on the smooth part of a chart. -/
open Filter MeasureTheory
open scoped Topology
namespace OMA.MaxwellCondition
open OMA.MaxwellTransfer (E)

theorem regularValueNear (f : E → E) (s : Set E)
    (hs : ∀ x ∈ s, DifferentiableAt ℝ f x) {b : E} {U : Set E} (hU : U ∈ 𝓝 b) :
    ∃ c ∈ U, ∀ x ∈ s, f x = c → (fderiv ℝ f x).IsInvertible := by
  let bad := {x ∈ s | ¬ Function.Injective (fderiv ℝ f x)}
  have hnull : volume (f '' bad) = 0 := by
    apply MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (f' := fun x => fderiv ℝ f x)
    · exact fun x hx => (hs x hx.1).hasFDerivAt.hasFDerivWithinAt
    · intro x hx
      exact LinearMap.det_eq_zero_iff_ker_ne_bot.mpr (fun hk => hx.2 (LinearMap.ker_eq_bot.mp hk))
  have hsub : ¬ U ⊆ f '' bad := fun h =>
    (Measure.measure_pos_of_mem_nhds volume hU).not_ge (hnull ▸ measure_mono h)
  obtain ⟨c,hc,hn⟩ := Set.not_subset.mp hsub
  refine ⟨c,hc,?_⟩
  intro x hx he
  have hi : Function.Injective (fderiv ℝ f x) := by
    by_contra h
    exact hn ⟨x,⟨hx,h⟩,he⟩
  let L := fderiv ℝ f x
  have hsur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := L.toLinearMap) rfl).mp hi
  exact ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr hsur), rfl⟩

end OMA.MaxwellCondition

end

/- Source component: MaxwellConditionFiniteChart. -/
section

/- A common regular translation of a field retains a finite family of disjoint witnesses. -/
open Filter
open scoped Topology
namespace OMA.MaxwellCondition
open OMA.MaxwellTransfer (E)

theorem regularZerosForCells {ι : Type*} [Fintype ι] (f : E → E) (s : Set E)
    (B : ι → Set E) (hs : ∀ x ∈ s, DifferentiableAt ℝ f x)
    (hsub : ∀ i, B i ⊆ s) (hsep : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (hpre : ∀ i, ∀ᶠ c in 𝓝 (0 : E), ∃ y ∈ B i, f y = c) :
    ∃ (c : E) (T : Finset E), Fintype.card ι = T.card ∧
      ∀ y ∈ T, y ∈ s ∧ f y = c ∧ (fderiv ℝ f y).IsInvertible := by
  classical
  have hall := eventually_all.mpr hpre
  obtain ⟨c,hc,hregular⟩ := regularValueNear f s hs hall
  choose z hz he using hc
  have hzi : Function.Injective z := by
    intro i j hij
    by_contra h
    exact Set.disjoint_left.mp (hsep i j h) (hz i) (hij.symm ▸ hz j)
  refine ⟨c,Finset.univ.image z,?_,?_⟩
  · simp [Finset.card_image_of_injective _ hzi]
  · intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨hsub i (hz i), he i, hregular _ (hsub i (hz i)) (he i)⟩

end OMA.MaxwellCondition

end

/- Source component: MaxwellConditionLocalZero. -/
section

/- A local zero from a uniform approximation by an invertible affine map. -/

namespace MaxwellConditionLocalZero

/-- An invertible-linear residual bound gives a zero on the closed ball by Brouwer. -/
theorem exists_zero_of_residual {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (A : V ≃L[ℝ] V) (f : V → V) (x : V) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hf : ContinuousOn f (Metric.closedBall x ρ))
    (hclose : ∀ y ∈ Metric.closedBall x ρ, ‖A.symm (f y - A (y - x))‖ ≤ ρ) :
    ∃ y ∈ Metric.closedBall x ρ, f y = 0 := by
  let S := Metric.closedBall x ρ
  let g : V → V := fun y => x - A.symm (f y - A (y - x))
  have hcont : ContinuousOn g S := by
    have hlin : Continuous (fun y : V => A (y - x)) :=
      A.continuous.comp (continuous_id.sub continuous_const)
    exact continuousOn_const.sub (A.symm.continuous.comp_continuousOn (hf.sub hlin.continuousOn))
  have hmaps : Set.MapsTo g S S := by
    intro y hy
    change dist (g y) x ≤ ρ
    rw [dist_eq_norm]
    have he : g y - x = -(A.symm (f y - A (y - x))) := by unfold g; abel
    rw [he, norm_neg]
    exact hclose y hy
  let G : C(S, S) := ⟨hmaps.restrict g S S, hcont.mapsToRestrict hmaps⟩
  obtain ⟨y, hy⟩ := MaxwellBrouwer.brouwer_fixed_point S (convex_closedBall x ρ)
    (isCompact_closedBall x ρ) ⟨x, Metric.mem_closedBall_self hρ⟩ G
  refine ⟨y.val, y.property, ?_⟩
  have hfix : g y.val = y.val := congrArg Subtype.val hy
  have hEq : A.symm (f y.val - A (y.val - x)) = -(y.val - x) := by
    calc
      _ = x - g y.val := by unfold g; abel
      _ = -(y.val - x) := by rw [hfix]; abel
  have hEq' := congrArg (fun v => A v) hEq
  simp only [A.apply_symm_apply, map_neg] at hEq'
  calc
    f y.val = (f y.val - A (y.val - x)) + A (y.val - x) := by abel
    _ = 0 := by rw [hEq']; simp

end MaxwellConditionLocalZero

end

/- Source component: MaxwellConditionShift. -/
section

/- Move a small regular value to zero by changing only constant coefficients. -/
namespace OMA.MaxwellCondition
open MvPolynomial OMA.MaxwellTransfer

lemma shift_weight {D : ℕ} (hD : 0 < D) (p : MvPolynomial OneRadiusVars ℝ) (c : ℝ)
    (hp : ∀ u ∈ p.support, Finsupp.weight chartWeight u < D) :
    ∀ u ∈ (p - C c).support, Finsupp.weight chartWeight u < D := by
  classical
  intro u hu
  by_cases hz : u = 0
  · simpa [hz] using hD
  · apply hp
    apply mem_support_iff.mpr
    simpa only [coeff_sub,coeff_C_of_ne_zero hz,sub_zero] using mem_support_iff.mp hu

lemma radiusField_shift (a c : E) (p : Fin 3 → MvPolynomial OneRadiusVars ℝ) :
    radiusField a (fun k => p k - C (c k)) = fun x => radiusField a p x - c := by
  funext x
  ext k
  change eval (radiusLift a x) (p k - C (c k)) = eval (radiusLift a x) (p k) - c k
  simp

lemma shifted_regular (a c x : E) (p : Fin 3 → MvPolynomial OneRadiusVars ℝ)
    (hs : ContDiffAt ℝ 1 (radiusField a p) x) (hz : radiusField a p x = c)
    (hi : (fderiv ℝ (radiusField a p) x).IsInvertible) :
    let f := radiusField a (fun k => p k - C (c k))
    ContDiffAt ℝ 1 f x ∧ f x = 0 ∧ (fderiv ℝ f x).IsInvertible := by
  dsimp only
  rw [radiusField_shift]
  exact ⟨hs.sub contDiffAt_const, sub_eq_zero.mpr hz, by simpa only [fderiv_sub_const] using hi⟩

end OMA.MaxwellCondition

end

/- Source component: MaxwellConditionChartCover. -/
section

/- Regularize all occupied charts while preserving the cardinality of a finite sample. -/
open Filter
open scoped Topology
namespace OMA.MaxwellCondition
open OMA.MaxwellTransfer (E)

theorem regularize_charts {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Finset E) (tag : E → ι) (F : ι → E → E) (U : ι → Set E)
    (balls : E → Set E) (hs : ∀ i x, x ∈ U i → DifferentiableAt ℝ (F i) x)
    (hsub : ∀ x ∈ T, balls x ⊆ U (tag x))
    (hsep : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → tag x = tag y → Disjoint (balls x) (balls y))
    (hnear : ∀ x ∈ T, ∀ᶠ c in 𝓝 (0 : E), ∃ y ∈ balls x, F (tag x) y = c) :
    ∃ (c : ι → E) (S : ι → Finset E), T.card = ∑ i, (S i).card ∧
      ∀ i y, y ∈ S i → y ∈ U i ∧ F i y = c i ∧ (fderiv ℝ (F i) y).IsInvertible := by
  classical
  let fiber (i : ι) := T.filter (fun x => tag x = i)
  have mem (i : ι) (x : fiber i) : x.val ∈ T ∧ tag x.val = i :=
    Finset.mem_filter.mp x.property
  have step (i : ι) := regularZerosForCells (F i) (U i) (fun x : fiber i => balls x.val)
    (hs i)
    (fun x => by simpa only [(mem i x).2] using hsub x.val (mem i x).1)
    (fun x y h => hsep x (mem i x).1 y (mem i y).1
      (fun e => h (Subtype.ext e)) ((mem i x).2.trans (mem i y).2.symm))
    (fun x => by simpa only [(mem i x).2] using hnear x.val (mem i x).1)
  choose c S hcard hS using step
  refine ⟨c,S,?_,hS⟩
  calc
    T.card = ∑ i, (fiber i).card :=
      Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ (tag x))
    _ = _ := Finset.sum_congr rfl fun i _ => by simpa using hcard i

end OMA.MaxwellCondition

end

/- Source component: MaxwellConditionAssembleCharts. -/
section

/- Assemble a finite sample into regular polynomial chart roots. -/

namespace OMA.MaxwellCondition

open Filter MvPolynomial
open OMA.MaxwellTransfer (E OneRadiusVars chartWeight radiusField)
open scoped Topology Polynomial BigOperators

noncomputable def spatialChartPolynomials {n : ℕ} (a : Fin n → E) (q : Fin n → ℝ)
    (P : ℝ[X]) (L : ℕ) (i : Fin n) (near : Finset (Fin n)) :
    Fin 3 → MvPolynomial OneRadiusVars ℝ :=
  chartPolynomial (fun j k => a j k) q (fun j => dist (a i) (a j)) near P L

noncomputable def spatialChart {n : ℕ} (a : Fin n → E) (q : Fin n → ℝ)
    (P : ℝ[X]) (L : ℕ) (i : Fin n) (near : Finset (Fin n)) : E → E :=
  radiusField (a i) (spatialChartPolynomials a q P L i near)

/-- Assign each sample point to a regular zero of one of at most n²
shifted polynomial charts, retaining its cardinality. -/
theorem regular_chart_certificate {n : ℕ} (hn : 0 < n) (a : Fin n → E) (q : Fin n → ℝ)
    (P : ℝ[X]) (L D : ℕ) (hD : 6 * L + 7 < D)
    (T : Finset E) (balls : E → Set E)
    (hsub : ∀ x ∈ T, ∀ i, (∀ j, dist x (a i) ≤ dist x (a j)) → balls x ⊆ {y | y ≠ a i})
    (hsep : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → Disjoint (balls x) (balls y))
    (hnear : ∀ x ∈ T, ∀ i, (∀ j, dist x (a i) ≤ dist x (a j)) →
      ∀ᶠ c in 𝓝 (0 : E), ∃ y ∈ balls x,
        spatialChart a q P L i (nearSites a i (dist x (a i))) y = c) :
    ∃ (b : Fin (n^2) → E) (p : Fin (n^2) → Fin 3 → MvPolynomial OneRadiusVars ℝ)
      (S : Fin (n^2) → Finset E), T.card = ∑ i, (S i).card ∧
      ∀ i, (∀ k u, u ∈ (p i k).support → Finsupp.weight chartWeight u < D) ∧
        ∀ x ∈ S i, ContDiffAt ℝ 1 (radiusField (b i) (p i)) x ∧
          radiusField (b i) (p i) x = 0 ∧
          (fderiv ℝ (radiusField (b i) (p i)) x).IsInvertible := by
  classical
  obtain ⟨site, active, tag, htag⟩ := chartLabels hn a
  let b (i : Fin (n^2)) := a (site i)
  let p (i : Fin (n^2)) := spatialChartPolynomials a q P L (site i) (active i)
  let U (i : Fin (n^2)) := {y : E | y ≠ b i}
  let F (i : Fin (n^2)) := radiusField (b i) (p i)
  have hs (i : Fin (n^2)) (y : E) (hy : y ∈ U i) : ContDiffAt ℝ 1 (F i) y :=
    radius_field_smooth (b i) (p i) hy
  have hu (x : E) (hx : x ∈ T) : balls x ⊆ U (tag x) :=
    hsub x hx (site (tag x)) (htag x).1
  have hcover (x : E) (hx : x ∈ T) :
      ∀ᶠ c in 𝓝 (0 : E), ∃ y ∈ balls x, F (tag x) y = c := by
    have h := hnear x hx (site (tag x)) (htag x).1
    simpa only [F, b, p, spatialChart, (htag x).2] using h
  obtain ⟨c, S, hcard, hS⟩ := regularize_charts T tag F U balls
    (fun i y hy => (hs i y hy).differentiableAt one_ne_zero)
    hu (fun x hx y hy hxy _ => hsep x hx y hy hxy) hcover
  refine ⟨b, fun i k => p i k - C (c i k), S, hcard, ?_⟩
  intro i
  constructor
  · intro k
    have hDpos : 0 < D := (Nat.zero_le _).trans_lt hD
    apply shift_weight hDpos
    intro u hu
    exact (chartPolynomial_weight_le (fun j l => a j l) q
      (fun j => dist (a (site i)) (a j)) (active i) P L k hu).trans_lt hD
  · intro y hy
    obtain ⟨hyU, hyF, hyD⟩ := hS i y hy
    exact shifted_regular (b i) (c i) y (p i) (hs i y hyU) hyF hyD

end OMA.MaxwellCondition

end

/- Source component: MaxwellConditionPerturbBall. -/
section

/- The image of a chart contains a neighborhood of zero under a residual estimate. -/
open Filter
open scoped Topology
namespace OMA.MaxwellCondition

theorem near_zero_in_scaled_image {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (A : V ≃L[ℝ] V) (g : V → V) (d : V → ℝ) (x : V) (r K : ℝ) (hr : 0 < r)
    (hg : ContinuousOn g (Metric.closedBall x r))
    (hd : ContinuousOn d (Metric.closedBall x r))
    (hn : ∀ y ∈ Metric.closedBall x r, d y ≠ 0)
    (hK : ∀ y ∈ Metric.closedBall x r, ‖(d y)⁻¹‖ ≤ K)
    (hclose : ∀ y ∈ Metric.closedBall x r, ‖A.symm (g y - A (y-x))‖ ≤ r/2) :
    ∀ᶠ c in 𝓝 (0 : V), ∃ y ∈ Metric.closedBall x r, d y • g y = c := by
  have ht : ContinuousAt (fun c : V => ‖(A.symm : V →L[ℝ] V)‖ * K * ‖c‖) 0 := by fun_prop
  have hsmall : ∀ᶠ c in 𝓝 (0 : V), ‖(A.symm : V →L[ℝ] V)‖ * K * ‖c‖ < r/2 :=
    ht.eventually_lt continuousAt_const (by simpa using half_pos hr)
  filter_upwards [hsmall] with c hc
  let f : V → V := fun y => g y - (d y)⁻¹ • c
  have hf : ContinuousOn f (Metric.closedBall x r) := hg.sub ((hd.inv₀ hn).smul continuousOn_const)
  obtain ⟨y,hy,he⟩ := MaxwellConditionLocalZero.exists_zero_of_residual A f x r hr.le hf (by
    intro y hy
    have hh : f y - A (y-x) = (g y - A (y-x)) - (d y)⁻¹ • c := by dsimp [f]; abel
    rw [hh, map_sub]
    refine (norm_sub_le _ _).trans ?_
    have hb := (A.symm : V →L[ℝ] V).le_opNorm ((d y)⁻¹ • c)
    rw [norm_smul] at hb
    have hb' : ‖A.symm ((d y)⁻¹ • c)‖ ≤ ‖(A.symm : V →L[ℝ] V)‖ * K * ‖c‖ := by
      rw [mul_assoc]
      exact hb.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hK y hy) (norm_nonneg _)) (norm_nonneg _))
    linarith [hclose y hy, hb'])
  refine ⟨y,hy,?_⟩
  have hh : g y = (d y)⁻¹ • c := sub_eq_zero.mp he
  rw [hh,smul_smul,mul_inv_cancel₀ (hn y hy),one_smul]

end OMA.MaxwellCondition

end

/- Source component: MaxwellConditionBallBudget. -/
section

/- Bounds for the chart radius and its inverse-derivative residual. -/
namespace OMA.MaxwellCondition
open OMA.MaxwellTransfer (E)

/-- Normalize the two independent errors by the derivative lower bound. -/
theorem inverse_residual (J : E ≃L[ℝ] E) (F g : E → E) (x y : E) (m ρ : ℝ)
    (hm : 0 < m) (hl : ∀ v, m * ‖v‖ ≤ ‖J v‖)
    (hF : ‖F y - J (y-x)‖ ≤ m * ρ / 4)
    (hg : ‖g y - F y‖ ≤ m * ρ / 4) :
    ‖J.symm (g y - J (y-x))‖ ≤ ρ / 2 := by
  have h := hl (J.symm (g y - J (y-x)))
  rw [J.apply_symm_apply] at h
  have hsum : ‖g y - J (y-x)‖ ≤ ‖g y - F y‖ + ‖F y - J (y-x)‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le (g y - F y) (F y - J (y-x))
  apply (le_of_mul_le_mul_left _ hm)
  linarith

/-- A single radius simultaneously controls local disjointness and quadratic error. -/
theorem local_budget (r A B N t : ℝ) (hr : 0 < r) (hA : 0 < A)
    (hB : 1 ≤ B) (hN : 1 ≤ N) (ht : 0 ≤ t) (ht' : t ≤ r/(8*B*N)) :
    B * A * (t / r)^2 ≤ (A/(N*r)) * (r/(8*B*N)) / 4 ∧
    2*(r/(8*B*N)) ≤ r/4 := by
  have hBp : 0 < B := by linarith
  have hNp : 0 < N := by linarith
  have hn : 1 ≤ B*N := one_le_mul_of_one_le_of_one_le hB hN
  constructor
  · have htr : t/r ≤ 1/(8*B*N) := by
      apply (div_le_iff₀ hr).mpr
      calc
        t ≤ r/(8*B*N) := ht'
        _ = _ := by ring
    have hs := pow_le_pow_left₀ (div_nonneg ht hr.le) htr 2
    calc
      _ ≤ B*A*(1/(8*B*N))^2 := mul_le_mul_of_nonneg_left hs (by positivity)
      _ ≤ _ := by field_simp; nlinarith [mul_pos (mul_pos hBp hA) hr]
  · apply (le_div_iff₀ (by norm_num : (0:ℝ)<4)).mpr
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hn hr.le]
end OMA.MaxwellCondition

end

/- Source component: MaxwellConditionLocalChart. -/
section

/- The cleared polynomial chart contains a neighborhood of zero around each labeled ball. -/
namespace OMA.MaxwellCondition
open OMA.MaxwellTransfer
open Filter
open scoped Topology

theorem chart_covers_values (a x : E) (p : Fin 3 → MvPolynomial OneRadiusVars ℝ)
    (F g : E → E) (J : E ≃L[ℝ] E) (N : ℕ) (ρ m : ℝ)
    (hρ : 0 < ρ) (hm : 0 < m) (hr : 2*ρ ≤ dist x a)
    (hlower : ∀ v, m * ‖v‖ ≤ ‖J v‖)
    (hlin : ∀ y ∈ Metric.closedBall x ρ, ‖F y - J (y-x)‖ ≤ m*ρ/4)
    (herr : ∀ y ∈ Metric.closedBall x ρ, ‖g y - F y‖ ≤ m*ρ/4)
    (hid : ∀ y ∈ Metric.closedBall x ρ, radiusField a p y = (dist y a)^N • g y) :
    ∀ᶠ c in 𝓝 (0 : E), ∃ y ∈ Metric.closedBall x ρ, radiusField a p y = c := by
  let B := Metric.closedBall x ρ
  let d (y : E) := dist y a ^ N
  have hdist (y : E) (hy : y ∈ B) : ρ ≤ dist y a := by
    have ht := dist_triangle x y a
    have hy' : dist y x ≤ ρ := hy
    rw [dist_comm x y] at ht
    linarith
  have hn (y : E) (hy : y ∈ B) : d y ≠ 0 :=
    pow_ne_zero _ (hρ.trans_le (hdist y hy)).ne'
  have hd : ContinuousOn d B := ((continuous_id.dist continuous_const).pow _).continuousOn
  have hH : ContinuousOn (radiusField a p) B := by
    intro y hy
    exact (radius_field_smooth a p (dist_pos.mp (hρ.trans_le (hdist y hy)))).continuousAt.continuousWithinAt
  have hg : ContinuousOn g B := by
    apply ((hd.inv₀ hn).smul hH).congr
    intro y hy
    change g y = (d y)⁻¹ • radiusField a p y
    rw [hid y hy]
    change g y = (d y)⁻¹ • (d y • g y)
    rw [smul_smul,inv_mul_cancel₀ (hn y hy),one_smul]
  have hK (y : E) (hy : y ∈ B) : ‖(d y)⁻¹‖ ≤ (ρ^N)⁻¹ := by
    rw [Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (pow_nonneg dist_nonneg _))]
    exact inv_anti₀ (pow_pos hρ _) (pow_le_pow_left₀ hρ.le (hdist y hy) _)
  have h := near_zero_in_scaled_image J g d x ρ (ρ^N)⁻¹ hρ hg hd hn hK
    (fun y hy => inverse_residual J F g x y m ρ hm hlower (hlin y hy) (herr y hy))
  filter_upwards [h] with c hc
  obtain ⟨y,hy,he⟩ := hc
  exact ⟨y,hy,(hid y hy).trans he⟩

end OMA.MaxwellCondition

end

/- Source component: MaxwellConditionIsolation. -/
section

/- A lower derivative bound and a quadratic remainder exclude a second zero. -/
namespace OMA.MaxwellCondition
open OMA.MaxwellTransfer (E)

theorem zero_exclusion (F : E → E) (J : E →L[ℝ] E) {x y : E} {m C : ℝ}
    (hx : F x = 0) (hy : F y = 0)
    (hlower : ∀ v, m * ‖v‖ ≤ ‖J v‖)
    (htaylor : ‖F y - F x - J (y-x)‖ ≤ C * ‖y-x‖^2)
    (hsmall : C * dist y x < m) : y = x := by
  by_contra hn
  have hpos := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  rw [hx,hy,sub_self,zero_sub,norm_neg] at htaylor
  rw [dist_eq_norm] at hsmall
  have hlt := mul_lt_mul_of_pos_right hsmall hpos
  nlinarith [hlower (y-x)]

theorem closedBalls_disjoint_of_exclusion {ι : Type*} (c : ι → E) (r : ι → ℝ)
    (h : ∀ i j, i ≠ j → 2*r i < dist (c i) (c j)) {i j : ι} (hne : i ≠ j) :
    Disjoint (Metric.closedBall (c i) (r i)) (Metric.closedBall (c j) (r j)) := by
  apply Set.disjoint_left.mpr
  intro z hz hw
  have h1 : dist z (c i) ≤ r i := hz
  have h2 : dist z (c j) ≤ r j := hw
  have h3 := dist_triangle_left (c i) (c j) z
  have h4 := h i j hne
  have h5 := h j i (Ne.symm hne)
  rw [dist_comm (c j) (c i)] at h5
  linarith

end OMA.MaxwellCondition

end

/- Source component: MaxwellConditionSampleBall. -/
section

/- Produce a ball of polynomial-chart roots at a prescribed conditioned equilibrium. -/
namespace OMA.MaxwellCondition
open OMA.MaxwellTransfer
open Filter
open scoped Topology Polynomial

theorem sample_ball {n : ℕ} (a : Fin n → E) (q : Fin n → ℝ) (P : ℝ[X])
    (M : ℕ) (hM : P.natDegree ≤ M) (x : E) (i : Fin n) (B N : ℝ)
    (hB : 1 ≤ B) (hN : 1 ≤ N) (hr : 0 < dist x (a i))
    (hA : 0 < absoluteForceScale q a x) (hmin : ∀ j, dist x (a i) ≤ dist x (a j))
    (hz : force q a x = 0)
    (hJ : ∀ v, absoluteForceScale q a x * ‖v‖ ≤ N * dist x (a i) * ‖fderiv ℝ (force q a) x v‖)
    (hTaylor : ∀ y, dist y x ≤ dist x (a i)/4 →
      ‖force q a y - force q a x - fderiv ℝ (force q a) x (y-x)‖ ≤
        B * absoluteForceScale q a x * (dist y x / dist x (a i))^2)
    (he : ∀ z ∈ Set.Icc (1/8 : ℝ) 12, |P.eval z - (Real.sqrt z ^ 3)⁻¹| ≤ 1/(4096*B*N^2)) :
    let r := dist x (a i)
    let ρ := r/(8*B*N)
    let p := chartPolynomial (fun j k => a j k) q (fun j => dist (a i) (a j)) (nearSites a i r) P M
    (∀ᶠ c in 𝓝 (0 : E), ∃ y ∈ Metric.closedBall x ρ, radiusField (a i) p y = c) ∧
      (∀ y, force q a y = 0 → y ≠ x → 2*ρ < dist y x) ∧
      (Metric.closedBall x ρ ⊆ {y | y ≠ a i}) := by
  let r := dist x (a i)
  let ρ := r/(8*B*N)
  let A := absoluteForceScale q a x
  let m := A/(N*r)
  let J := fderiv ℝ (force q a) x
  have hrp : 0 < r := hr
  have hAp : 0 < A := hA
  have hBp : 0 < B := by linarith
  have hNp : 0 < N := by linarith
  have hρ : 0 < ρ := div_pos hr (by positivity)
  have hm : 0 < m := div_pos hA (mul_pos hNp hr)
  have hJ' (v : E) : m * ‖v‖ ≤ ‖J v‖ := by
    change A / (N*r) * ‖v‖ ≤ _
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (mul_pos hNp hrp)).mpr
    calc
      _ ≤ (N*r)*‖J v‖ := hJ v
      _ = _ := mul_comm _ _
  have hjinj : Function.Injective J := by
    intro v w heq
    by_contra h
    have ht := hJ' (v-w)
    rw [map_sub, heq, sub_self, norm_zero] at ht
    exact (not_lt_of_ge ht) (mul_pos hm (norm_pos_iff.mpr (sub_ne_zero.mpr h)))
  let e := equivOfInj J hjinj
  have hb := local_budget r A B N 0 hr hA hB hN le_rfl hρ.le
  have hwide : 2*ρ ≤ r/4 := hb.2
  refine ⟨?_,?_,?_⟩
  · apply chart_covers_values (a i) x _ (force q a) (approxForce P q a i x) e (2*M+3) ρ m
      hρ hm (by change 2*ρ ≤ r; linarith) hJ'
    · intro y hy
      have ht : dist y x ≤ ρ := hy
      have hh := hTaylor y (by change dist y x ≤ r/4; linarith)
      rw [hz,sub_zero] at hh
      exact hh.trans (local_budget r A B N _ hr hA hB hN dist_nonneg ht).1
    · intro y hy
      have ht : dist y x ≤ ρ := hy
      have hh := approxForce_error_le P q a i hr hmin (y := y)
        (by rw [dist_comm]; change dist y x ≤ r/4; linarith) he
      apply hh.trans
      change 128*(1/(4096*B*N^2))*A ≤ (A/(N*r))*(r/(8*B*N))/4
      apply le_of_eq
      field_simp [hrp.ne',hBp.ne',hNp.ne'] <;> ring
    · intro y hy
      have ht : dist y x ≤ ρ := hy
      have hn : 0 < dist y (a i) := by
        have h := dist_triangle x y (a i)
        rw [dist_comm x y] at h
        change r ≤ _ at h
        linarith
      ext k
      simpa [radiusField,radiusLift,← dist_eq_norm, PiLp.smul_apply, smul_eq_mul] using
        eval_chartPolynomial_eq_approxForce P q a i x y M hM hn.ne' k
  · intro y hy hne
    by_contra! ht
    apply hne
    apply zero_exclusion (force q a) J hz hy hJ' (C := B*A/r^2)
    · apply (hTaylor y (ht.trans hwide)).trans
      rw [dist_eq_norm]
      apply le_of_eq; ring
    · apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left ht (by positivity))
      change B*A/r^2*(2*(r/(8*B*N))) < A/(N*r)
      calc
        _ = (A/(N*r))/4 := by field_simp [hrp.ne',hBp.ne',hNp.ne'] <;> ring
        _ < _ := by change m/4 < m; linarith
  · intro y hy heq
    have ht : dist y x ≤ ρ := hy
    rw [heq, dist_comm] at ht
    change r ≤ ρ at ht
    linarith

end OMA.MaxwellCondition

end

/- Source component: MaxwellConditionAccuracy. -/
section

/- Fix the polynomial precision once for all sites, roots and sample sizes. -/
namespace OMA.MaxwellCondition
open scoped Polynomial

theorem chart_accuracy (B : ℝ) (hB : 0 < B) :
    ∃ D : ℕ, ∀ L : ℕ, ∃ P : ℝ[X], P.natDegree ≤ D * (L+1) ∧
      ∀ z ∈ Set.Icc (1/8 : ℝ) 12, |P.eval z - (Real.sqrt z ^ 3)⁻¹| ≤
        1/(4096*B*((2:ℝ)^L)^2) := by
  obtain ⟨d,hd⟩ := MaxwellInverseApprox.inverseCube_approx
  obtain ⟨h,hh⟩ := exists_pow_lt_of_lt_one (show 0 < 1/(4096*B) by positivity)
    (show (1/4 : ℝ) < 1 by norm_num)
  refine ⟨d*(h+1),fun L => ?_⟩
  obtain ⟨p,hdeg,hp⟩ := hd (L+h)
  refine ⟨p,hdeg.trans ?_,?_⟩
  · calc
      d*(L+h+1) ≤ d*((h+1)*(L+1)) := Nat.mul_le_mul_left _ (by nlinarith [Nat.zero_le (h*L)])
      _ = _ := by ring
  · intro z hz
    have hs := hp z hz.1 hz.2
    rw [one_div] at hs
    apply hs.trans
    have hpow : (1/4 : ℝ)^L = (((2:ℝ)^L)^2)⁻¹ := by
      rw [← pow_mul, Nat.mul_comm L 2, pow_mul, ← inv_pow]
      norm_num
    rw [pow_add,hpow]
    have hpos : 0 < ((2:ℝ)^L)^2 := by positivity
    have hh' := (lt_div_iff₀ (by positivity : 0 < 4096*B)).mp hh
    apply (le_div_iff₀ (mul_pos (by positivity) hpos)).mpr
    calc
      _ = ((1/4:ℝ)^h*(4096*B))/1000 := by field_simp
      _ ≤ 1 := by linarith

end OMA.MaxwellCondition

end

/- Source component: MaxwellConditionCertificate. -/
section

/- Combine the uniform Taylor estimate with the finite regular chart cover. -/
namespace OMA.MaxwellCondition
open Filter OMA.MaxwellTransfer Arxiv.«2607.27197»
open scoped Topology

theorem conditioned_chart_certificate (B : ℝ) (hB : 1 ≤ B)
    (hTaylor : ∀ (n : ℕ) (a : Fin n → E) (q : Fin n → ℝ) (x : E) (i : Fin n),
      0 < dist x (a i) → (∀ j, dist x (a i) ≤ dist x (a j)) →
      ∀ y, dist y x ≤ dist x (a i)/4 →
        ‖force q a y - force q a x - fderiv ℝ (force q a) x (y-x)‖ ≤
          B * absoluteForceScale q a x * (dist y x / dist x (a i))^2) :
    ∃ D : ℕ, ∀ (n : ℕ), 0 < n → ∀ (q : Fin n → ℝ) (a : Fin n → E),
      (∀ j, q j ≠ 0) → ∀ (L : ℕ) (T : Finset E), (∀ x ∈ T, x ∈ equilibria q a) →
      (∀ x ∈ T, ∀ (v : E) (j : Fin n), absoluteForceScale q a x * ‖v‖ ≤
        (2:ℝ)^L * dist x (a j) * ‖fderiv ℝ (force q a) x v‖) →
      ∃ (b : Fin (n^2) → E) (p : Fin (n^2) → Fin 3 → MvPolynomial OneRadiusVars ℝ)
          (S : Fin (n^2) → Finset E), T.card ≤ ∑ i, (S i).card ∧
        ∀ i, (∀ k u, u ∈ (p i k).support → Finsupp.weight chartWeight u < D*(L+1)) ∧
          ∀ x ∈ S i, ContDiffAt ℝ 1 (radiusField (b i) (p i)) x ∧
            radiusField (b i) (p i) x = 0 ∧
            (fderiv ℝ (radiusField (b i) (p i)) x).IsInvertible := by
  classical
  obtain ⟨d, hd⟩ := chart_accuracy B (by linarith)
  refine ⟨6*d+8,?_⟩
  intro n hn q a hq L T hT hgood
  obtain ⟨P, hM, he⟩ := hd L
  let M := d*(L+1)
  let N := (2:ℝ)^L
  have hN : 1 ≤ N := one_le_pow₀ (by norm_num : 1 ≤ (2:ℝ))
  obtain ⟨site, _, tag, htag⟩ := chartLabels hn a
  let ix (x : E) := site (tag x)
  let r (x : E) := dist x (a (ix x))
  let ρ (x : E) := r x/(8*B*N)
  let balls (x : E) := Metric.closedBall x (ρ x)
  have hmin (x : E) : ∀ j, r x ≤ dist x (a j) := (htag x).1
  have hi (x : E) (i : Fin n) (hm : ∀ j, dist x (a i) ≤ dist x (a j)) :
      dist x (a i) = r x := le_antisymm (hm (ix x)) (hmin x i)
  have hs (x : E) (hx : x ∈ T) (i : Fin n) (hm : ∀ j, dist x (a i) ≤ dist x (a j)) :
      let t := dist x (a i)/(8*B*N)
      (∀ᶠ c in 𝓝 (0 : E), ∃ y ∈ Metric.closedBall x t,
        spatialChart a q P M i (nearSites a i (dist x (a i))) y = c) ∧
      (∀ y, force q a y = 0 → y ≠ x → 2*t < dist y x) ∧
      Metric.closedBall x t ⊆ {y | y ≠ a i} := by
    obtain ⟨haway,hzero⟩ := (mem_eq q a x).mp (hT x hx)
    have hr := dist_pos.mpr (haway i)
    have hA : 0 < absoluteForceScale q a x := by
      apply Finset.sum_pos' (fun j _ => div_nonneg (abs_nonneg _) (sq_nonneg _))
      exact ⟨i, Finset.mem_univ _, div_pos (abs_pos.mpr (hq i)) (pow_pos hr _)⟩
    exact sample_ball a q P M hM x i B N hB hN hr hA hm hzero
      (fun v => hgood x hx v i) (hTaylor n a q x i hr hm) he
  have hsep (x : E) (hx : x ∈ T) (y : E) (hy : y ∈ T) (hne : x ≠ y) :
      Disjoint (balls x) (balls y) := by
    apply Set.disjoint_left.mpr
    intro z hz1 hz2
    have h1 : dist z x ≤ ρ x := hz1
    have h2 : dist z y ≤ ρ y := hz2
    have h3 := dist_triangle_left x y z
    have h4 : 2*ρ x < dist y x := (hs x hx (ix x) (hmin x)).2.1 y
      ((mem_eq q a y).mp (hT y hy)).2 hne.symm
    have h5 : 2*ρ y < dist x y := (hs y hy (ix y) (hmin y)).2.1 x
      ((mem_eq q a x).mp (hT x hx)).2 hne
    rw [dist_comm y x] at h4
    linarith
  obtain ⟨b,p,S,hcard,hS⟩ := regular_chart_certificate hn a q P M ((6*d+8)*(L+1))
    (by dsimp [M]; nlinarith) T balls
    (fun x hx i hm => by simpa only [balls,ρ,← hi x i hm] using (hs x hx i hm).2.2)
    hsep (fun x hx i hm => by
      simpa only [balls,ρ,← hi x i hm, spatialChart,spatialChartPolynomials] using (hs x hx i hm).1)
  exact ⟨b,p,S,hcard.le,hS⟩

end OMA.MaxwellCondition

end

/- Source component: MaxwellIntegerScaling. -/
section

/- Scaling arguments for rational Maxwell configurations. -/
namespace OMA.MaxwellRational
open OMA.MaxwellTransfer Arxiv.«2607.27197»
open scoped BigOperators RealInnerProductSpace

lemma coulomb_positive_smul (r : ℝ) (hr : 0 < r) (x : E) :
    coulomb (r • x) = (r ^ 2)⁻¹ • coulomb x := by
  simp only [coulomb, norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_pow, _root_.mul_inv_rev, smul_smul]
  congr 1
  field_simp

end OMA.MaxwellRational

end

/- Source component: MaxwellConditionTaylor. -/
section

/- Quadratic remainder estimates for the Coulomb kernel. -/
namespace OMA.MaxwellCondition
open OMA.MaxwellTransfer
open scoped RealInnerProductSpace

/-- A Lipschitz bound on the derivative along a segment gives a quadratic Taylor remainder. -/
lemma remainder_of_derivative_lipschitz {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (f : V → W) (D : V → V →L[ℝ] W)
    (x y : V) (C : ℝ)
    (hD : ∀ z ∈ segment ℝ x y, HasFDerivAt f (D z) z)
    (hLip : ∀ z ∈ segment ℝ x y, ‖D z - D x‖ ≤ C * ‖z - x‖)
    (hC : 0 ≤ C) :
    ‖f y - f x - D x (y - x)‖ ≤ C * ‖y - x‖ ^ 2 := by
  let g : V → W := fun z => f z - D x z
  have hg : ∀ z ∈ segment ℝ x y, HasFDerivWithinAt g (D z - D x) (segment ℝ x y) z := by
    intro z hz
    exact ((hD z hz).sub (D x).hasFDerivAt).hasFDerivWithinAt
  have hb : ∀ z ∈ segment ℝ x y, ‖D z - D x‖ ≤ C * ‖y - x‖ := by
    intro z hz
    exact (hLip z hz).trans (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hz) hC)
  have h := (convex_segment x y).norm_image_sub_le_of_norm_hasFDerivWithin_le hg hb
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  have he : g y - g x = f y - f x - D x (y - x) := by
    dsimp [g]
    rw [map_sub]
    abel
  rw [he] at h
  simpa only [pow_two, mul_assoc] using h

end OMA.MaxwellCondition

end

/- Source component: MaxwellCoulombCompact. -/
section

/- Uniform Coulomb derivative bounds on a compact annulus. -/
namespace OMA.MaxwellCondition
open OMA.MaxwellTransfer Set
open scoped RealInnerProductSpace

lemma coulomb_smooth_two {v : E} (h : v ≠ 0) : ContDiffAt ℝ 2 coulomb v := by
  have hn : ContDiffAt ℝ 2 (fun z : E => ‖z‖) v := contDiffAt_id.norm ℝ h
  exact ((hn.pow 3).inv (pow_ne_zero 3 (norm_ne_zero_iff.mpr h))).smul contDiffAt_id

/-- The Coulomb kernel has a uniformly bounded second derivative on the annulus. -/
lemma coulomb_second_derivative_compact :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : E, (1 / 2 : ℝ) ≤ ‖z‖ → ‖z‖ ≤ 2 →
      ‖fderiv ℝ (fderiv ℝ coulomb) z‖ ≤ C := by
  let S : Set E := {z | (1 / 2 : ℝ) ≤ ‖z‖ ∧ ‖z‖ ≤ 2}
  have hclosed : IsClosed S := isClosed_le continuous_const continuous_norm |>.inter
    (isClosed_le continuous_norm continuous_const)
  have hcompact : IsCompact S := (isCompact_closedBall (0 : E) 2).of_isClosed_subset hclosed (by
    intro z hz
    simpa [Metric.mem_closedBall, dist_zero_right] using hz.2)
  have hcont : ContinuousOn (fun z : E => ‖fderiv ℝ (fderiv ℝ coulomb) z‖) S := by
    intro z hz
    have hz0 : z ≠ 0 := by
      intro h
      have hn : (1 / 2 : ℝ) ≤ ‖z‖ := hz.1
      rw [h, norm_zero] at hn
      norm_num at hn
    have hs := (coulomb_smooth_two hz0).fderiv_right (m := 1) (by norm_num)
    exact hs.continuousAt_fderiv (by norm_num) |>.norm.continuousWithinAt
  obtain ⟨B, hB⟩ := hcompact.bddAbove_image hcont
  refine ⟨max B 0, le_max_right _ _, ?_⟩
  intro z hz1 hz2
  exact (hB ⟨z, ⟨hz1, hz2⟩, rfl⟩).trans (le_max_left _ _)

end OMA.MaxwellCondition

end

/- Source component: MaxwellCoulombHomogeneity. -/
section

namespace OMA.MaxwellCondition
open OMA.MaxwellTransfer
open scoped RealInnerProductSpace

/-- Differential of the Coulomb kernel respects its degree-minus-two homogeneity. -/
lemma coulomb_derivative_homogeneous (r : ℝ) (hr : 0 < r) (z v : E) (hz : z ≠ 0) :
    fderiv ℝ coulomb (r • z) (r • v) = (r ^ 2)⁻¹ • fderiv ℝ coulomb z v := by
  have hr0 : r ≠ 0 := ne_of_gt hr
  have hrz : r • z ≠ 0 := smul_ne_zero hr0 hz
  have h1 := (((coulomb_smooth hrz).differentiableAt one_ne_zero).hasFDerivAt).comp z
    ((hasFDerivAt_id z).const_smul r)
  have h2 := (((coulomb_smooth hz).differentiableAt one_ne_zero).hasFDerivAt).const_smul ((r ^ 2)⁻¹)
  have hf : (fun y : E => coulomb (r • y)) = fun y => (r ^ 2)⁻¹ • coulomb y :=
    funext (OMA.MaxwellRational.coulomb_positive_smul r hr)
  change HasFDerivAt (fun y : E => coulomb (r • y)) _ z at h1
  rw [hf] at h1
  have he := h1.unique h2
  have hv := congrArg (fun L : E →L[ℝ] E => L v) he
  simpa using hv

end OMA.MaxwellCondition

end

/- Source component: MaxwellNormalizedRemainder. -/
section

namespace OMA.MaxwellCondition
open OMA.MaxwellTransfer Set
open scoped RealInnerProductSpace

/-- A uniform quadratic estimate on the unit annulus. -/
lemma coulomb_normalized_remainder : ∃ C : ℝ, 0 ≤ C ∧
    ∀ x y : E, ‖x‖ = 1 → ‖y - x‖ ≤ 1 / 4 →
      ‖coulomb y - coulomb x - fderiv ℝ coulomb x (y - x)‖ ≤ C * ‖y - x‖ ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := coulomb_second_derivative_compact
  refine ⟨C, hC, ?_⟩
  intro x y hx hy
  have hsegment : ∀ z ∈ segment ℝ x y, (1 / 2 : ℝ) ≤ ‖z‖ ∧ ‖z‖ ≤ 2 := by
    intro z hz
    have hdist := (norm_sub_le_of_mem_segment hz).trans hy
    have h1 := norm_sub_norm_le z x
    have h2 := norm_sub_norm_le x z
    rw [norm_sub_rev] at h2
    rw [hx] at h1 h2
    constructor <;> linarith
  have hdiff : ∀ z ∈ segment ℝ x y, ContDiffAt ℝ 2 coulomb z := by
    intro z hz
    have hz0 : z ≠ 0 := by intro h; have hh := (hsegment z hz).1; rw [h, norm_zero] at hh; norm_num at hh
    exact coulomb_smooth_two hz0
  have hD : ∀ z ∈ segment ℝ x y, HasFDerivAt coulomb (fderiv ℝ coulomb z) z := by
    intro z hz
    exact ((hdiff z hz).differentiableAt (by norm_num)).hasFDerivAt
  have hLip : ∀ z ∈ segment ℝ x y, ‖fderiv ℝ coulomb z - fderiv ℝ coulomb x‖ ≤ C * ‖z - x‖ := by
    intro z hz
    refine (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fderiv ℝ coulomb) ?_ ?_ (left_mem_segment ℝ x y) hz
    · intro v hv
      exact ((hdiff v hv).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    · intro v hv
      exact hbound v (hsegment v hv).1 (hsegment v hv).2
  exact remainder_of_derivative_lipschitz coulomb (fderiv ℝ coulomb) x y C hD hLip hC

end OMA.MaxwellCondition

end

/- Source component: MaxwellScaledRemainder. -/
section

namespace OMA.MaxwellCondition
open OMA.MaxwellTransfer
open scoped RealInnerProductSpace

/-- Scaling a unit-scale quadratic Taylor bound yields the inverse fourth-power estimate. -/
lemma coulomb_quadratic_remainder : ∃ C : ℝ, 0 ≤ C ∧
    ∀ v w : E, v ≠ 0 → ‖w‖ ≤ ‖v‖ / 4 →
      ‖coulomb (v + w) - coulomb v - fderiv ℝ coulomb v w‖ ≤ C * ‖w‖ ^ 2 / ‖v‖ ^ 4 := by
  obtain ⟨C, hC, hnorm⟩ := coulomb_normalized_remainder
  refine ⟨C, hC, ?_⟩
  intro v w hv hw
  let r : ℝ := ‖v‖
  have hr : 0 < r := norm_pos_iff.mpr hv
  have hr0 : r ≠ 0 := ne_of_gt hr
  let x : E := r⁻¹ • v
  let u : E := r⁻¹ • w
  have hx : ‖x‖ = 1 := by simp [x, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), r, hr0]
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx]; norm_num)
  have hu : ‖u‖ ≤ 1 / 4 := by
    simp only [u, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    have h := mul_le_mul_of_nonneg_left hw (le_of_lt (inv_pos.mpr hr))
    dsimp [r] at h ⊢
    field_simp at h ⊢
    exact h
  have hunit := hnorm x (x + u) hx (by simpa using hu)
  have hvx : r • x = v := by simp [x, smul_smul, hr0]
  have hwu : r • u = w := by simp [u, smul_smul, hr0]
  have hy : r • (x + u) = v + w := by rw [smul_add, hvx, hwu]
  have hd := coulomb_derivative_homogeneous r hr x u hx0
  rw [hvx, hwu] at hd
  have hc1 := OMA.MaxwellRational.coulomb_positive_smul r hr (x + u)
  have hc2 := OMA.MaxwellRational.coulomb_positive_smul r hr x
  rw [hy] at hc1
  rw [hvx] at hc2
  have he : coulomb (v + w) - coulomb v - fderiv ℝ coulomb v w =
      (r ^ 2)⁻¹ • (coulomb (x + u) - coulomb x - fderiv ℝ coulomb x u) := by
    rw [hc1, hc2, hd, smul_sub, smul_sub]
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (pow_pos hr _))]
  have hnormu : ‖u‖ = r⁻¹ * ‖w‖ := by
    dsimp [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
  simp only [add_sub_cancel_left] at hunit
  rw [hnormu] at hunit
  have h := mul_le_mul_of_nonneg_left hunit (le_of_lt (inv_pos.mpr (pow_pos hr 2)))
  calc
    _ ≤ (r ^ 2)⁻¹ * (C * (r⁻¹ * ‖w‖) ^ 2) := h
    _ = C * ‖w‖ ^ 2 / ‖v‖ ^ 4 := by dsimp [r]; field_simp

end OMA.MaxwellCondition

end

/- Source component: MaxwellForceRemainder. -/
section

/- Summation of individual Coulomb Taylor remainders. -/
namespace OMA.MaxwellCondition
open OMA.MaxwellTransfer
open scoped BigOperators

/-- Pointwise bounds on charge remainders add with the absolute charge strengths. -/
lemma force_remainder_sum {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (x w : E)
    (hx : ∀ j, x ≠ a j) (B : Fin n → ℝ)
    (hB : ∀ j, ‖coulomb (x + w - a j) - coulomb (x - a j) -
      fderiv ℝ coulomb (x - a j) w‖ ≤ B j) :
    ‖force q a (x + w) - force q a x - fderiv ℝ (force q a) x w‖ ≤
      ∑ j, |q j| * B j := by
  have hf (j : Fin n) := (((coulomb_smooth (sub_ne_zero.mpr (hx j))).differentiableAt one_ne_zero).hasFDerivAt.comp x
    ((hasFDerivAt_id x).sub_const (a j))).const_smul (q j)
  have hd := (HasFDerivAt.fun_sum (u := Finset.univ) (fun j _ => hf j)).fderiv
  change fderiv ℝ (force q a) x = _ at hd
  rw [hd]
  simp only [force, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
  have he : (∑ j, q j • coulomb (x + w - a j)) - (∑ j, q j • coulomb (x - a j)) -
      (∑ j, q j • fderiv ℝ coulomb (x - a j) w) =
      ∑ j, q j • (coulomb (x + w - a j) - coulomb (x - a j) - fderiv ℝ coulomb (x - a j) w) := by
    simp only [smul_sub, Finset.sum_sub_distrib]
  rw [he]
  calc
    _ ≤ ∑ j, ‖q j • (coulomb (x + w - a j) - coulomb (x - a j) - fderiv ℝ coulomb (x - a j) w)‖ := norm_sum_le _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hB j) (abs_nonneg _)

end OMA.MaxwellCondition

end

/- Source component: MaxwellForceRemainderGlobal. -/
section

/- Quantitative quadratic Taylor bound for a finite Coulomb force. -/
namespace OMA.MaxwellCondition
open OMA.MaxwellTransfer
open scoped BigOperators

/-- A uniform quadratic remainder bound in a quarter of the nearest-site distance. -/
theorem force_quadratic_remainder_global : ∃ B : ℝ, 1 ≤ B ∧
    ∀ (n : ℕ) (a : Fin n → E) (q : Fin n → ℝ) (x : E) (i : Fin n),
      0 < dist x (a i) → (∀ j, dist x (a i) ≤ dist x (a j)) → ∀ y,
      dist y x ≤ dist x (a i) / 4 →
      ‖force q a y - force q a x - fderiv ℝ (force q a) x (y - x)‖ ≤
        B * (∑ j, |q j| / dist x (a j)^2) * (dist y x / dist x (a i))^2 := by
  obtain ⟨C, hC, hkernel⟩ := coulomb_quadratic_remainder
  let B := max C 1
  have hB : 1 ≤ B := le_max_right _ _
  have hCB : C ≤ B := le_max_left _ _
  have hB0 : 0 ≤ B := le_trans (by norm_num) hB
  refine ⟨B, hB, ?_⟩
  intro n a q x i hδ hmin y hy
  let δ := dist x (a i)
  let w := y - x
  have hδ' : 0 < δ := hδ
  have hw : ‖w‖ ≤ δ / 4 := by simpa [w, δ, dist_eq_norm] using hy
  have hr (j : Fin n) : 0 < ‖x - a j‖ := by
    have h := hmin j
    rw [dist_eq_norm] at hδ h
    exact lt_of_lt_of_le hδ h
  have hx (j : Fin n) : x ≠ a j := sub_ne_zero.mp (norm_ne_zero_iff.mp (ne_of_gt (hr j)))
  have hdist (j : Fin n) : δ ≤ ‖x - a j‖ := by simpa [δ, dist_eq_norm] using hmin j
  have hk (j : Fin n) : ‖coulomb (x + w - a j) - coulomb (x - a j) -
      fderiv ℝ coulomb (x - a j) w‖ ≤ C * ‖w‖ ^ 2 / ‖x - a j‖ ^ 4 := by
    have hwj : ‖w‖ ≤ ‖x - a j‖ / 4 := le_trans hw (by linarith [hdist j])
    have h := hkernel (x - a j) w (sub_ne_zero.mpr (hx j)) hwj
    convert h using 1 <;> congr 2 <;> abel
  have hforce := force_remainder_sum q a x w hx (fun j => C * ‖w‖ ^ 2 / ‖x - a j‖ ^ 4) hk
  have hterm (j : Fin n) :
      |q j| * (C * ‖w‖ ^ 2 / ‖x - a j‖ ^ 4) ≤
      B * (|q j| / ‖x - a j‖ ^ 2) * (‖w‖ / δ) ^ 2 := by
    have hsj : δ ^ 2 ≤ ‖x - a j‖ ^ 2 := by nlinarith [hdist j, hδ', hr j]
    have hdpos : 0 < δ ^ 2 * ‖x - a j‖ ^ 2 := mul_pos (sq_pos_of_pos hδ') (sq_pos_of_pos (hr j))
    have hdle : δ ^ 2 * ‖x - a j‖ ^ 2 ≤ ‖x - a j‖ ^ 4 := by
      have h := mul_le_mul_of_nonneg_right hsj (sq_nonneg ‖x - a j‖)
      nlinarith [h]
    have hv : 0 ≤ C * |q j| * ‖w‖ ^ 2 := by positivity
    have ht := div_le_div_of_nonneg_left hv hdpos hdle
    have hCB' : 0 ≤ B - C := sub_nonneg.mpr hCB
    have hnon : 0 ≤ (B - C) * (|q j| / ‖x - a j‖ ^ 2) * (‖w‖ / δ) ^ 2 := by positivity
    have he : C * |q j| * ‖w‖ ^ 2 / (δ ^ 2 * ‖x - a j‖ ^ 2) =
        C * (|q j| / ‖x - a j‖ ^ 2) * (‖w‖ / δ) ^ 2 := by field_simp
    rw [he] at ht
    have he' : |q j| * (C * ‖w‖ ^ 2 / ‖x - a j‖ ^ 4) =
        C * |q j| * ‖w‖ ^ 2 / ‖x - a j‖ ^ 4 := by ring
    rw [he']
    nlinarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hterm j)
  have hsum' : (∑ j, |q j| * (C * ‖w‖ ^ 2 / ‖x - a j‖ ^ 4)) ≤
      B * (∑ j, |q j| / ‖x - a j‖ ^ 2) * (‖w‖ / δ) ^ 2 := by
    simpa [Finset.mul_sum, Finset.sum_mul, mul_assoc] using hsum
  have hwx : x + w = y := by dsimp [w]; abel
  rw [hwx] at hforce
  have hwd : ‖w‖ = dist y x := by simp [w, dist_eq_norm]
  rw [hwd] at hsum'
  exact hforce.trans hsum'

end OMA.MaxwellCondition

end

open OMA.MaxwellTransfer OMA.MaxwellCondition

theorem OMA.MaxwellConditionBundle.analyticCharts :
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H1_R1.H1 := by
  obtain ⟨B,hB,hTay⟩ := force_quadratic_remainder_global
  obtain ⟨D,hD⟩ := conditioned_chart_certificate B hB hTay
  refine ⟨D,?_⟩
  intro n hn q a ha hq L T hT hgood
  apply hD n hn q a hq L T hT
  intro x hx v j
  have h := hgood x hx v j
  have hfield : force q a = fun y : E => ∑ k, (q k / ‖y - a k‖^3) • (y - a k) := by
    funext y
    simp only [force, coulomb, smul_smul, div_eq_mul_inv]
  simpa only [absoluteForceScale, hfield, dist_eq_norm] using h

end

section

/-
# Counting simple zeros on a single signed-distance chart

Three polynomials in the spatial coordinates and the distance to a fixed
site define a field on three-dimensional Euclidean space. A finite sample
of regular zeros persists after subtracting a common small multiple of
pure powers in the three spatial coordinates. The radius square can be
replaced by a quadratic in the spatial coordinates. The three perturbed
equations replace the spatial powers by polynomials of lower weight.
Interpolation bounds the sample by the number of surviving monomials.
-/

namespace OMA.MaxwellConditionRootCount
abbrev E := EuclideanSpace ℝ (Fin 3)
end OMA.MaxwellConditionRootCount

/- Persistence of a finite sample under insertion of a small point charge. -/

open Filter
open scoped Topology BigOperators

noncomputable section

namespace MaxwellPersistence

open OMA.MaxwellConditionRootCount

abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The derivative of a parametrized field in the spatial variable. -/
private lemma spatialDeriv {F : ℝ × E → E} {p : ℝ × E} (h : DifferentiableAt ℝ F p) :
    fderiv ℝ (fun x => F (p.1, x)) p.2 = (fderiv ℝ F p).comp (.inr ℝ ℝ E) := by
  rcases p with ⟨t, x⟩
  exact (h.hasFDerivAt.comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x)).fderiv

/-- The implicit branch preserves both the field equation and spatial invertibility. -/
theorem fieldBranch {F : ℝ × E → E} {x : E}
    (hs : ContDiffAt ℝ 1 F (0,x)) (hzero : F (0,x) = 0)
    (hinv : (fderiv ℝ (fun y => F (0,y)) x).IsInvertible) :
    ∃ g : ℝ → E, Tendsto g (𝓝 0) (𝓝 x) ∧
      ∀ᶠ t in 𝓝 0, F (t, g t) = 0 ∧ (fderiv ℝ (fun y => F (t,y)) (g t)).IsInvertible := by
  let p : ℝ × E := (0,x)
  change (fderiv ℝ (fun y => F (p.1, y)) p.2).IsInvertible at hinv
  rw [spatialDeriv (hs.differentiableAt one_ne_zero)] at hinv
  let g := hs.implicitFunction one_ne_zero hinv
  have hg : Tendsto g (𝓝 0) (𝓝 x) :=
    (hs.hasStrictFDerivAt one_ne_zero).tendsto_implicitFunctionOfProdDomain hinv
  refine ⟨g, hg, ?_⟩
  have hc : ContinuousAt (fun q : ℝ × E =>
      (fderiv ℝ F q).comp (.inr ℝ ℝ E)) p := by
    have hf := (hs.fderiv_right (m := 0) (by simp)).continuousAt
    fun_prop
  have hopen : IsOpen {L : E →L[ℝ] E | L.IsInvertible} := ContinuousLinearEquiv.isOpen
  have hinv' := hc.tendsto (hopen.mem_nhds hinv)
  have hd : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ F q :=
    (hs.eventually (by norm_num)).mono fun q hq => hq.differentiableAt one_ne_zero
  have hp : Tendsto (fun t => (t,g t)) (𝓝 0) (𝓝 p) := tendsto_id.prodMk_nhds hg
  filter_upwards [hs.eventually_apply_implicitFunction one_ne_zero hinv, hp hinv', hp hd]
    with t he hi hed
  exact ⟨he.trans hzero, spatialDeriv hed ▸ hi⟩

end MaxwellPersistence

/- Simultaneous perturbation of finitely many Morse roots on labelled real sheets. -/
open Filter
open scoped Topology
namespace OMA.MaxwellConditionRootCount

def powerVector (d : ℕ) (x : E) : E := WithLp.toLp 2 (fun j => (x j)^d)

lemma powerVector_smooth (d : ℕ) : ContDiff ℝ 1 (powerVector d) :=
  (contDiff_piLp 2).2 (fun _ => (contDiff_piLp_apply 2).pow d)

/-- Separate limits of finitely many labelled branches stay separate for one common parameter. -/
lemma finiteBranches {α Y : Type*} [Finite α] [TopologicalSpace Y] [T2Space Y]
    (g : α → ℝ → Y) (v : α → Y) (hv : Function.Injective v)
    (hg : ∀ i, Tendsto (g i) (𝓝 0) (𝓝 (v i))) :
    ∀ᶠ t in 𝓝 0, Function.Injective (fun i => g i t) := by
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  by_cases h : i = j
  · exact Eventually.of_forall fun _ _ => h
  · have hn : (v i,v j) ∈ (Set.diagonal Y)ᶜ := fun e => h (hv e)
    filter_upwards [(hg i).prodMk_nhds (hg j) (isClosed_diagonal.isOpen_compl.mem_nhds hn)]
      with t ht
    exact fun e => (ht e).elim

end OMA.MaxwellConditionRootCount

/- Polynomial equations for signed distances and the perturbed coordinate force. -/

namespace OMA.MaxwellConditionRootCount

open MvPolynomial
open scoped Pointwise

abbrev ChartVars (n : ℕ) := Fin n ⊕ Fin 3

def chartWeight {n : ℕ} : ChartVars n → ℕ :=
  Sum.elim (fun _ => 2) (fun _ => 1)

def chartPower (n : ℕ) : ChartVars n → ℕ :=
  Sum.elim (fun _ => 2) (fun _ => 6 * n)

noncomputable def chartRHS {n : ℕ} (a : Fin n → Fin 3 → ℝ) (m : Fin n → ℝ) (t : ℝ) :
    ChartVars n → MvPolynomial (ChartVars n) ℝ
  | .inl j => ∑ k : Fin 3, (X (.inr k) - C (a j k)) ^ 2
  | .inr k => C (t⁻¹) * ∑ j, C (m j) * (X (.inr k) - C (a j k)) *
      ∏ i ∈ Finset.univ.erase j, X (.inl i) ^ 3

private def EWeightLE {ι : Type*} (w : ι → ℕ) (p : MvPolynomial ι ℝ) (N : ℕ) : Prop :=
  ∀ d ∈ p.support, Finsupp.weight w d ≤ N

private lemma weightLE_C {ι : Type*} (w : ι → ℕ) (c : ℝ) :
    EWeightLE w (C c) 0 := by
  classical
  intro d hd
  have he : d = 0 := Finset.mem_singleton.mp (support_monomial_subset hd)
  simp [he]

private lemma weightLE_X {ι : Type*} (w : ι → ℕ) (i : ι) :
    EWeightLE w (X i) (w i) := by
  intro d hd
  rw [support_X, Finset.mem_singleton] at hd
  simp [hd, Finsupp.weight_single]

private lemma weightLE_sub {ι : Type*} (w : ι → ℕ) {p q : MvPolynomial ι ℝ} {N : ℕ}
    (hp : EWeightLE w p N) (hq : EWeightLE w q N) : EWeightLE w (p - q) N := by
  classical
  intro d hd
  rcases Finset.mem_union.mp (support_sub ι p q hd) with h | h
  · exact hp _ h
  · exact hq _ h

private lemma weightLE_mul {ι : Type*} (w : ι → ℕ) {p q : MvPolynomial ι ℝ} {M N : ℕ}
    (hp : EWeightLE w p M) (hq : EWeightLE w q N) : EWeightLE w (p * q) (M + N) := by
  classical
  intro d hd
  obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (support_mul p q hd)
  rw [map_add]
  exact Nat.add_le_add (hp _ hu) (hq _ hv)

private lemma weightLE_pow {ι : Type*} (w : ι → ℕ) {p : MvPolynomial ι ℝ} {N : ℕ}
    (hp : EWeightLE w p N) (k : ℕ) : EWeightLE w (p ^ k) (k * N) := by
  induction k with
  | zero => simpa using weightLE_C w 1
  | succ k ih => simpa [pow_succ, Nat.succ_mul] using weightLE_mul w ih hp

private lemma weightLE_sum {ι α : Type*} (w : ι → ℕ) {s : Finset α}
    {f : α → MvPolynomial ι ℝ} {N : ℕ} (hf : ∀ j ∈ s, EWeightLE w (f j) N) :
    EWeightLE w (∑ j ∈ s, f j) N := by
  classical
  intro d hd
  obtain ⟨j, hj, hdj⟩ := Finset.mem_biUnion.mp (support_sum hd)
  exact hf j hj d hdj

private lemma weightLE_prod {ι α : Type*} (w : ι → ℕ) {s : Finset α}
    {f : α → MvPolynomial ι ℝ} {N : ℕ} (hf : ∀ j ∈ s, EWeightLE w (f j) N) :
    EWeightLE w (∏ j ∈ s, f j) (s.card * N) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using weightLE_C w 1
  | @insert j s hj ih =>
    have h1 := hf j (Finset.mem_insert_self j s)
    have hs := ih (fun k hk => hf k (Finset.mem_insert_of_mem hk))
    simpa [Finset.prod_insert hj, Finset.card_insert_of_notMem hj, Nat.succ_mul, Nat.add_comm] using
      weightLE_mul w h1 hs

private lemma chartOffset_weight {n : ℕ} (a : Fin n → Fin 3 → ℝ) (j : Fin n) (k : Fin 3) :
    EWeightLE (chartWeight (n := n)) (X (.inr k) - C (a j k)) 1 := by
  apply weightLE_sub
  · exact weightLE_X chartWeight (.inr k)
  · intro d hd
    exact (weightLE_C chartWeight (a j k) d hd).trans (by decide)

lemma chartRHS_weight_lt {n : ℕ} (hn : 0 < n) (a : Fin n → Fin 3 → ℝ)
    (m : Fin n → ℝ) (t : ℝ) (j : ChartVars n) {d : ChartVars n →₀ ℕ}
    (hd : d ∈ (chartRHS a m t j).support) :
    Finsupp.weight chartWeight d < chartWeight j * chartPower n j := by
  classical
  cases j with
  | inl j =>
    have hb : EWeightLE chartWeight (chartRHS a m t (.inl j)) 2 := by
      apply weightLE_sum
      intro k _
      simpa using weightLE_pow chartWeight (chartOffset_weight a j k) 2
    exact (hb d hd).trans_lt (by change 2 < 4; decide)
  | inr k =>
    have hp (j : Fin n) :
        EWeightLE chartWeight
          (∏ i ∈ Finset.univ.erase j, X (Sum.inl i : ChartVars n) ^ 3) ((n - 1) * 6) := by
      have hh :
          EWeightLE chartWeight
            (∏ i ∈ Finset.univ.erase j, X (Sum.inl i : ChartVars n) ^ 3)
            ((Finset.univ.erase j).card * 6) := by
        apply weightLE_prod
        intro i _
        exact weightLE_pow chartWeight (weightLE_X chartWeight (.inl i)) 3
      simpa using hh
    have hs :
        EWeightLE chartWeight
          (∑ j, C (m j) * (X (.inr k) - C (a j k)) *
            ∏ i ∈ Finset.univ.erase j, X (.inl i) ^ 3) (1 + (n - 1) * 6) := by
      apply weightLE_sum
      intro j _
      exact weightLE_mul chartWeight
        (weightLE_mul chartWeight (weightLE_C chartWeight (m j)) (chartOffset_weight a j k))
        (hp j)
    have hb : EWeightLE chartWeight (chartRHS a m t (.inr k)) (1 + (n - 1) * 6) :=
      by simpa only [chartRHS, Nat.zero_add] using
        weightLE_mul chartWeight (weightLE_C chartWeight (t⁻¹)) hs
    refine (hb d hd).trans_lt ?_
    change 1 + (n - 1) * 6 < 1 * (6 * n)
    omega

end OMA.MaxwellConditionRootCount

/- Interpolation on an arbitrary finite set of distinct vectors over a field. -/
namespace MaxwellInterpolation

open MvPolynomial

lemma eval_surjective {K ι : Type*} [Field K] (s : Finset (ι → K)) :
    Function.Surjective (fun p : MvPolynomial ι K => fun x : s => eval x.val p) := by
  classical
  have factor (v u : s) (h : v ≠ u) : ∃ p : MvPolynomial ι K,
      eval v.val p = 1 ∧ eval u.val p = 0 := by
    have hh : ∃ i, v.val i ≠ u.val i := by
      by_contra! hh
      exact h (Subtype.ext (funext hh))
    obtain ⟨i, hi⟩ := hh
    refine ⟨C ((v.val i - u.val i)⁻¹) * (X i - C (u.val i)), ?_, ?_⟩
    · simp [sub_ne_zero.mpr hi]
    · simp
  have delta (v : s) : ∃ p : MvPolynomial ι K, ∀ u : s, eval u.val p = if u = v then 1 else 0 := by
    let f (u : s) := if h : v = u then (1 : MvPolynomial ι K) else (factor v u h).choose
    refine ⟨∏ u : s, f u, ?_⟩
    intro u
    rw [map_prod]
    by_cases hu : u = v
    · subst u
      rw [if_pos rfl]
      apply Finset.prod_eq_one
      intro w _
      by_cases hw : v = w
      · simp [f, hw]
      · simpa only [f, dif_neg hw] using (factor v w hw).choose_spec.1
    · rw [if_neg hu]
      apply Finset.prod_eq_zero (Finset.mem_univ u)
      simpa only [f, dif_neg (Ne.symm hu)] using (factor v u (Ne.symm hu)).choose_spec.2
  choose p hp using delta
  intro y
  refine ⟨∑ v : s, C (y v) * p v, ?_⟩
  funext u
  simp [hp]

lemma eq_top_of_contains_monomials {K ι : Type*} [Field K] (s : Finset (ι → K))
    (V : Submodule K (s → K))
    (hm : ∀ e : ι →₀ ℕ, (fun x : s => eval x.val (monomial e (1 : K))) ∈ V) :
    V = ⊤ := by
  classical
  apply top_unique
  intro y _
  obtain ⟨p, rfl⟩ := eval_surjective s y
  have expand : (fun x : s => eval x.val p) =
      ∑ e ∈ p.support, p.coeff e • (fun x : s => eval x.val (monomial e (1 : K))) := by
    funext x
    conv_lhs => rw [p.as_sum]
    simp only [map_sum, eval_monomial, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, one_mul]
  change (fun x : s => eval x.val p) ∈ V
  rw [expand]
  exact V.sum_mem (fun e _ => V.smul_mem _ (hm e))

end MaxwellInterpolation

/- Linear-algebraic counting principle for finite sets of common polynomial zeros. -/

noncomputable section

open scoped BigOperators

/-- A finite-dimensional function space spanned by `m` functions has at most `m` points. -/
lemma cardinal_le_of_spanning_functions {K A B : Type*} [Field K]
    [Fintype A] [Fintype B] (f : B → A → K)
    (hspan : Submodule.span K (Set.range f) = ⊤) :
    Fintype.card A ≤ Fintype.card B := by
  have h := finrank_range_le_card (R := K) f
  change Module.finrank K (Submodule.span K (Set.range f)) ≤ _ at h
  rw [hspan, finrank_top, Module.finrank_pi] at h
  simpa using h

/-- A rewriting rule that strictly decreases a natural-number measure puts every
    generator into the span of the irreducible generators. -/
lemma span_of_decreasing_rewrites {K I V : Type*} [Field K]
    [AddCommGroup V] [Module K V] (w : I → ℕ) (f : I → V) (base : Set I)
    (step : ∀ i, i ∉ base → ∃ s : Finset I,
      (∀ j ∈ s, w j < w i) ∧ f i ∈ Submodule.span K (f '' (s : Set I))) :
    ∀ i, f i ∈ Submodule.span K (f '' base) := by
  intro i
  induction h : w i using Nat.strong_induction_on generalizing i with
  | h k ih =>
    by_cases hi : i ∈ base
    · exact Submodule.subset_span ⟨i, hi, rfl⟩
    · obtain ⟨s, hs, hf⟩ := step i hi
      apply (Submodule.span_le.mpr ?_) hf
      rintro _ ⟨j, hj, rfl⟩
      apply ih (w j) (by simpa [h] using hs j hj) j rfl

/-- Replacing a full coordinate power by a lower weighted-degree monomial
    strictly decreases the weight. -/
lemma weight_rewrite_decreases {ι : Type*} [DecidableEq ι]
    (w d : ι → ℕ) (e u : ι →₀ ℕ) (i : ι)
    (he : d i ≤ e i) (hu : Finsupp.weight w u < w i * d i) :
    Finsupp.weight w (e - Finsupp.single i (d i) + u) < Finsupp.weight w e := by
  have hle : Finsupp.single i (d i) ≤ e := Finsupp.single_le_iff.mpr he
  have heq : e - Finsupp.single i (d i) + Finsupp.single i (d i) = e := tsub_add_cancel_of_le hle
  have hw := congrArg (Finsupp.weight w) heq
  simp only [map_add, Finsupp.weight_single, nsmul_eq_mul] at hw ⊢
  change Finsupp.weight w (e - Finsupp.single i (d i)) + d i * w i = Finsupp.weight w e at hw
  rw [Nat.mul_comm (d i) (w i)] at hw
  omega

/-- Strictly weighted triangular rewrites span all monomials by the bounded ones.
    The rewrite membership is the algebraic consequence of the equations
    `x i ^ d i = eval x (p i)`. -/
lemma span_of_weighted_monomial_rewrites {K ι V : Type*} [Field K]
    [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module K V]
    (w d : ι → ℕ) (p : ι → MvPolynomial ι K) (f : (ι →₀ ℕ) → V)
    (hdeg : ∀ i u, u ∈ (p i).support → Finsupp.weight w u < w i * d i)
    (hrewrite : ∀ e i, d i ≤ e i → f e ∈ Submodule.span K
      (f '' (((p i).support.image (fun u => e - Finsupp.single i (d i) + u)) : Set (ι →₀ ℕ)))) :
    ∀ e, f e ∈ Submodule.span K (f '' {e | ∀ i, e i < d i}) := by
  apply span_of_decreasing_rewrites (Finsupp.weight w) f
  intro e he
  simp only [Set.mem_setOf_eq, not_forall, not_lt] at he
  obtain ⟨i, hi⟩ := he
  refine ⟨(p i).support.image (fun u => e - Finsupp.single i (d i) + u), ?_, hrewrite e i hi⟩
  intro j hj
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hj
  exact weight_rewrite_decreases w d e u i hi (hdeg i u hu)

/-- A polynomial equation rewrites each divisible monomial as a linear combination
    of the monomials obtained by replacing that coordinate power. -/
lemma evaluation_rewrite {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (s : Finset (ι → K)) (p : MvPolynomial ι K) (i : ι) (d : ℕ)
    (hroot : ∀ x ∈ s, x i ^ d = MvPolynomial.eval x p)
    (e : ι →₀ ℕ) (he : d ≤ e i) :
    (fun x : s => MvPolynomial.eval x.val (MvPolynomial.monomial e (1 : K))) ∈
      Submodule.span K ((fun e : ι →₀ ℕ => fun x : s =>
        MvPolynomial.eval x.val (MvPolynomial.monomial e (1 : K))) ''
        ((p.support.image (fun u => e - Finsupp.single i d + u)) : Set (ι →₀ ℕ))) := by
  classical
  let m : (ι →₀ ℕ) → (s → K) := fun e x => MvPolynomial.eval x.val (MvPolynomial.monomial e (1 : K))
  have hdecomp : e - Finsupp.single i d + Finsupp.single i d = e :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr he)
  have hm : m e = ∑ u ∈ p.support, (MvPolynomial.coeff u p) • m (e - Finsupp.single i d + u) := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, m]
    conv_lhs => rw [← hdecomp, MvPolynomial.monomial_add_single]
    rw [MvPolynomial.eval_mul, MvPolynomial.eval_pow, MvPolynomial.eval_X, hroot x.val x.property]
    conv_lhs => rw [p.as_sum]
    simp only [MvPolynomial.eval_sum, Finset.mul_sum, MvPolynomial.eval_monomial, one_mul]
    apply Finset.sum_congr rfl
    intro u hu
    have hp : ((e - Finsupp.single i d) + u).prod (fun j k => x.val j ^ k) =
        (e - Finsupp.single i d).prod (fun j k => x.val j ^ k) * u.prod (fun j k => x.val j ^ k) := by
      have hm : (MvPolynomial.monomial ((e - Finsupp.single i d) + u) (1 : K)) =
          MvPolynomial.monomial (e - Finsupp.single i d) 1 * MvPolynomial.monomial u 1 := by
        rw [MvPolynomial.monomial_mul, one_mul]
      have hv := congrArg (MvPolynomial.eval x.val) hm
      simpa only [MvPolynomial.eval_mul, MvPolynomial.eval_monomial, one_mul] using hv
    rw [hp]
    ring
  change m e ∈ _
  rw [hm]
  apply Submodule.sum_mem
  intro u hu
  apply Submodule.smul_mem
  apply Submodule.subset_span
  exact ⟨_, Finset.mem_image.mpr ⟨u, hu, rfl⟩, rfl⟩

/-- Conditional final counting step: interpolation plus weighted monomial reduction. -/
lemma weighted_root_count_of_interpolation {K ι : Type*} [Field K]
    [Fintype ι] [DecidableEq ι] (w d : ι → ℕ)
    (p : ι → MvPolynomial ι K) (s : Finset (ι → K))
    (hdeg : ∀ i u, u ∈ (p i).support → Finsupp.weight w u < w i * d i)
    (hroot : ∀ x ∈ s, ∀ i, x i ^ d i = MvPolynomial.eval x (p i))
    (hinterp : ∀ V : Submodule K (s → K),
      (∀ e : ι →₀ ℕ, (fun x : s => MvPolynomial.eval x.val (MvPolynomial.monomial e (1 : K))) ∈ V) → V = ⊤) :
    s.card ≤ ∏ i, d i := by
  classical
  let f : (ι →₀ ℕ) → (s → K) := fun e x => MvPolynomial.eval x.val (MvPolynomial.monomial e (1 : K))
  let E : ((i : ι) → Fin (d i)) → (ι →₀ ℕ) := fun b =>
    Finsupp.equivFunOnFinite.symm (fun i => (b i).val)
  let V : Submodule K (s → K) := Submodule.span K (Set.range (f ∘ E))
  have hall := span_of_weighted_monomial_rewrites w d p f hdeg (fun e i hi =>
    evaluation_rewrite s (p i) i (d i) (fun x hx => hroot x hx i) e hi)
  have hbounded : ∀ e ∈ {e : ι →₀ ℕ | ∀ i, e i < d i}, f e ∈ V := by
    intro e he
    let b : (i : ι) → Fin (d i) := fun i => ⟨e i, he i⟩
    have hE : E b = e := by
      apply Finsupp.ext
      intro i
      rfl
    apply Submodule.subset_span
    exact ⟨b, by simp only [Function.comp_apply, hE]⟩
  have htop : V = ⊤ := by
    apply hinterp
    intro e
    apply (Submodule.span_le.mpr ?_) (hall e)
    rintro _ ⟨e, he, rfl⟩
    exact hbounded e he
  have hcard := cardinal_le_of_spanning_functions (f ∘ E) htop
  simpa [Fintype.card_pi] using hcard

/- A four-variable triangular chart has at most `2 * D^3` real roots. -/
namespace OMA.MaxwellConditionRootCount
open MvPolynomial
open scoped BigOperators

abbrev OneRadiusVars := ChartVars 1

def oneRadiusPower (D : ℕ) : OneRadiusVars → ℕ := Sum.elim (fun _ => 2) (fun _ => D)

noncomputable def oneRadiusRHS (a : Fin 3 → ℝ) (p : Fin 3 → MvPolynomial OneRadiusVars ℝ) :
    OneRadiusVars → MvPolynomial OneRadiusVars ℝ
  | .inl _ => chartRHS (fun _ => a) (fun _ => 0) 0 (.inl 0)
  | .inr k => p k

/-- Count finite samples of the radius equation and three weighted pure-power equations. -/
theorem one_radius_pure_power_count (D : ℕ) (a : Fin 3 → ℝ)
    (p : Fin 3 → MvPolynomial OneRadiusVars ℝ) (s : Finset (OneRadiusVars → ℝ))
    (hp : ∀ k u, u ∈ (p k).support → Finsupp.weight (chartWeight (n := 1)) u < D)
    (hRadius : ∀ z ∈ s, (z (.inl 0)) ^ 2 = ∑ k : Fin 3, (z (.inr k) - a k) ^ 2)
    (hPure : ∀ z ∈ s, ∀ k, (z (.inr k)) ^ D = MvPolynomial.eval z (p k)) :
    s.card ≤ 2 * D ^ 3 := by
  classical
  have hdeg : ∀ i u, u ∈ (oneRadiusRHS a p i).support →
      Finsupp.weight (chartWeight (n := 1)) u < chartWeight i * oneRadiusPower D i := by
    intro i u hu
    cases i with
    | inl j =>
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      change u ∈ (chartRHS (fun _ => a) (fun _ => 0) 0 (.inl 0)).support at hu
      have h := chartRHS_weight_lt (n := 1) (by decide) (fun _ => a) (fun _ => 0) 0 (.inl 0) hu
      simpa [chartWeight, chartPower, oneRadiusPower] using h
    | inr k =>
      simpa [oneRadiusRHS, chartWeight, oneRadiusPower] using hp k u hu
  have hroot : ∀ z ∈ s, ∀ i, z i ^ oneRadiusPower D i = eval z (oneRadiusRHS a p i) := by
    intro z hz i
    cases i with
    | inl j =>
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      simpa [oneRadiusRHS, oneRadiusPower, chartRHS, eval_pow, eval_sub] using hRadius z hz
    | inr k => exact hPure z hz k
  have h := weighted_root_count_of_interpolation (chartWeight (n := 1)) (oneRadiusPower D)
    (oneRadiusRHS a p) s hdeg hroot (fun V hV => MaxwellInterpolation.eq_top_of_contains_monomials s V hV)
  simpa [oneRadiusPower, Fin.prod_univ_succ, pow_succ, mul_assoc, mul_comm, mul_left_comm] using h

end OMA.MaxwellConditionRootCount

/- A finite set of simple zeros of a polynomial field on a single radius graph. -/
open Filter
open scoped Topology
namespace OMA.MaxwellConditionRootCount
open MvPolynomial

noncomputable def radiusLift (a x : E) : OneRadiusVars → ℝ :=
  Sum.elim (fun _ => ‖x - a‖) (fun k => x k)

noncomputable def radiusField (a : E) (p : Fin 3 → MvPolynomial OneRadiusVars ℝ) (x : E) : E :=
  WithLp.toLp 2 (fun k => eval (radiusLift a x) (p k))

theorem radius_regular_count (D : ℕ) (a : E) (p : Fin 3 → MvPolynomial OneRadiusVars ℝ)
    (T : Finset E) (hp : ∀ k u, u ∈ (p k).support → Finsupp.weight chartWeight u < D)
    (hs : ∀ x ∈ T, ContDiffAt ℝ 1 (radiusField a p) x)
    (hz : ∀ x ∈ T, radiusField a p x = 0)
    (hi : ∀ x ∈ T, (fderiv ℝ (radiusField a p) x).IsInvertible) :
    T.card ≤ 2 * D^3 := by
  classical
  let F : ℝ × E → E := fun z => radiusField a p z.2 - z.1 • powerVector D z.2
  have hF0 : (fun y => F (0,y)) = radiusField a p := by funext y; simp [F]
  have branch (i : T) : ∃ g : ℝ → E, Tendsto g (𝓝 0) (𝓝 i.val) ∧
      ∀ᶠ t in 𝓝 0, radiusField a p (g t) = t • powerVector D (g t) := by
    have hdiff : ContDiffAt ℝ 1 F (0,i.val) :=
      ((hs i.val i.property).comp (0,i.val) contDiffAt_snd).sub
        (contDiffAt_fst.smul ((powerVector_smooth D).contDiffAt.comp (0,i.val) contDiffAt_snd))
    have hinv : (fderiv ℝ (fun y => F (0,y)) i.val).IsInvertible := by
      rw [hF0]; exact hi i i.property
    obtain ⟨g,hg,he⟩ := MaxwellPersistence.fieldBranch hdiff ((congrFun hF0 i.val).trans (hz i i.property)) hinv
    exact ⟨g,hg,he.mono fun _ h => sub_eq_zero.mp h.1⟩
  choose g hg he using branch
  have hall := (finiteBranches g Subtype.val Subtype.val_injective hg).and (eventually_all.mpr he)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hall
  let t := r/2
  have ht : 0 < t := half_pos hr
  have hdist : dist t 0 < r := by simpa [t,Real.dist_eq,abs_of_pos hr] using half_lt_self hr
  obtain ⟨hinj, hroot⟩ := hball hdist
  let f (i : T) := radiusLift a (g i t)
  have hfi : Function.Injective f := by
    intro i j h
    apply hinj
    ext k
    exact congrFun h (.inr k)
  let s := Finset.univ.image f
  have hc := one_radius_pure_power_count D (fun k => a k) (fun k => C t⁻¹ * p k) s
  have hsmall : s.card ≤ 2 * D^3 := by
    apply hc
    · intro k u hu
      apply hp
      by_contra h
      have hc0 : coeff u (p k) = 0 := notMem_support_iff.mp h
      exact (mem_support_iff.mp hu) (by simp [coeff_C_mul, hc0])
    · intro z hz
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
      simp [f, radiusLift, EuclideanSpace.real_norm_sq_eq]
    · intro z hz k
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
      have hk := congrArg (fun v : E => v k) (hroot i)
      change eval (f i) (p k) = t * (g i t k)^D at hk
      change (g i t k)^D = eval _ _
      rw [eval_mul, eval_C, hk, ← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]
  simpa [s, Finset.card_image_of_injective _ hfi] using hsmall

end OMA.MaxwellConditionRootCount

open OMA.MaxwellConditionRootCount

theorem OMA.MaxwellConditionBundle.algebraicCharts : OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H1_R1.H2 := by
  intro D a p S hp hS
  apply radius_regular_count D a p S hp
  · exact fun x hx => (hS x hx).1
  · exact fun x hx => (hS x hx).2.1
  · exact fun x hx => (hS x hx).2.2

end
end
end

theorem OMA.MaxwellConditionBundle.acceptedCount : OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1.H1 :=
  OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H1_R1.main OMA.MaxwellConditionBundle.analyticCharts
    OMA.MaxwellConditionBundle.algebraicCharts

end

/-! ## One moving charge -/

/-! Estimates for the single moving charge in the Maxwell problem. -/

open Filter MeasureTheory Set Arxiv.«2607.27197» MaxwellProbability
open scoped BigOperators ENNReal ContDiff Topology
noncomputable section
namespace OneMovingCharge

abbrev Space := PhysicalSpace

/-- Image of a ball at smooth points where the determinant is below a threshold. -/
def smallImage (g : Space → Space) (a : Space) (r D : ℝ) : Set Space :=
  g '' {x | ContDiffAt ℝ 1 g x ∧ ‖x-a‖ < r ∧ |(fderiv ℝ g x).det| < D}

/-- On the exterior, compare the map with the injective Coulomb field centered at a. -/
def outerImage (g : Space → Space) (a : Space) (r D : ℝ) : Set Space :=
  g '' {x | ContDiffAt ℝ 1 g x ∧ r < ‖x-a‖ ∧ |(fderiv ℝ g x).det| * ‖x-a‖^9 < D}

lemma detCont {g : Space → Space} {x : Space} (hx : ContDiffAt ℝ 1 g x) :
    ContinuousAt (fun y => |(fderiv ℝ g y).det|) x :=
  (ContinuousLinearMap.continuous_det.continuousAt.comp
    (hx.continuousAt_fderiv one_ne_zero)).abs

lemma smallImage_le (g : Space → Space) (a : Space) (r D : ℝ) :
    volume (smallImage g a r D) ≤ ENNReal.ofReal D * ballMass r := by
  let S := {x | ContDiffAt ℝ 1 g x ∧ ‖x-a‖ < r ∧ |(fderiv ℝ g x).det| < D}
  have hs : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have h₁ : ContinuousAt (fun y => ‖y-a‖) x := by fun_prop
    exact (hx.1.eventually (by simp)).and
      ((h₁.eventually (gt_mem_nhds hx.2.1)).and
        ((detCont hx.1).eventually (gt_mem_nhds hx.2.2)))
  have sub : S ⊆ Metric.ball a r := fun x hx => by
    simpa only [Metric.mem_ball, dist_eq_norm] using hx.2.1
  apply (measure_image_le_of_det_le volume (f' := fderiv ℝ g) hs.measurableSet
    (fun x hx => (hx.1.differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt)
    (D := ENNReal.ofReal D) (fun x hx => ENNReal.ofReal_le_ofReal hx.2.2.le)).trans
  exact mul_le_mul_right ((measure_mono sub).trans (volume_ball_mass a r).le) _

lemma outerImage_le (g : Space → Space) (a : Space) {r D : ℝ} (hr : 0 < r) (hD : 0 ≤ D) :
    volume (outerImage g a r D) ≤ ENNReal.ofReal D * ballMass (r⁻¹ ^ 2) := by
  let S := {x | ContDiffAt ℝ 1 g x ∧ r < ‖x-a‖ ∧ |(fderiv ℝ g x).det| * ‖x-a‖^9 < D}
  have hs : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have h₁ : ContinuousAt (fun y => ‖y-a‖) x := by fun_prop
    have h₂ : ContinuousAt (fun y => |(fderiv ℝ g y).det| * ‖y-a‖^9) x :=
      (detCont hx.1).mul (h₁.pow 9)
    exact (hx.1.eventually (by simp)).and
      ((h₁.eventually (lt_mem_nhds hx.2.1)).and (h₂.eventually (gt_mem_nhds hx.2.2)))
  have hne (x : Space) (hx : x ∈ S) : x ≠ a :=
    sub_ne_zero.mp (norm_pos_iff.mp (hr.trans hx.2.1))
  let u := siteProbe 1 a 0
  let u' := fun x : Space => (-(1 : ℝ)) • fderiv ℝ coulombKernel (a-x)
  have du (x : Space) (hx : x ∈ S) : HasFDerivWithinAt u (u' x) S x :=
    (siteProbe_derivative 1 0 (hne x hx)).hasFDerivWithinAt
  have hI : InjOn u S := (siteProbe_injOn one_ne_zero a 0).mono (fun x hx => hne x hx)
  have hU : u '' S ⊆ Metric.ball (0 : Space) (r⁻¹ ^ 2) := by
    rintro _ ⟨x,hx,rfl⟩
    rw [Metric.mem_ball, dist_zero_right]
    simp only [u,siteProbe,one_smul,add_zero,
      norm_coulombKernel (sub_ne_zero.mpr (hne x hx).symm), norm_sub_rev a]
    exact pow_lt_pow_left₀ (inv_strictAnti₀ hr hx.2.1) (by positivity) (by decide)
  have comp (x : Space) (hx : x ∈ S) :
      ENNReal.ofReal |(fderiv ℝ g x).det| ≤ ENNReal.ofReal D * ENNReal.ofReal |(u' x).det| := by
    rw [← ENNReal.ofReal_mul hD]
    apply ENNReal.ofReal_le_ofReal
    have hu : |(u' x).det| = 2 * (1 / ‖x-a‖^3)^3 := by
      simpa only [abs_one, norm_sub_rev a] using
        abs_det_single_site_derivative (sub_ne_zero.mpr (hne x hx).symm) 1
    rw [hu]
    have hn := hr.trans hx.2.1
    calc
      _ ≤ D / ‖x-a‖^9 := (le_div_iff₀ (by positivity)).mpr hx.2.2.le
      _ ≤ 2 * (D / ‖x-a‖^9) := by linarith [show 0 ≤ D / ‖x-a‖^9 by positivity]
      _ = _ := by ring
  calc
    volume (g '' S) ≤ ∫⁻ x in S, ENNReal.ofReal |(fderiv ℝ g x).det| :=
      addHaar_image_le_lintegral_abs_det_fderiv volume hs.measurableSet
        (fun x hx => (hx.1.differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt)
    _ ≤ ∫⁻ x in S, ENNReal.ofReal D * ENNReal.ofReal |(u' x).det| := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hs.measurableSet] with x hx
      exact comp x hx
    _ = ENNReal.ofReal D * volume (u '' S) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_abs_det_fderiv_eq_addHaar_image volume hs.measurableSet du hI]
    _ ≤ _ := mul_le_mul_right ((measure_mono hU).trans (volume_ball_mass 0 _).le) _

/-- A single patch covers a near miss, an intermediate point, and the exterior. -/
def patch (g : Space → Space) (a c : Space) (b R t Q : ℝ) : Set Space :=
  smallImage g c (t*b*R) (Q/b^3) ∪
  smallImage g a (2*b*R/t) (Q*t^6/b^3) ∪
  outerImage g a (b*R/t) (Q*b^6*R^9)

def unitMass : ℝ := Real.pi * 4 / 3

theorem unitMass_pos : 0 < unitMass := by unfold unitMass; positivity

/-- The bound is independent of the square root b of the relative charge. -/
lemma patch_volume (g : Space → Space) (a c : Space) {b R t Q : ℝ}
    (hb : 0 < b) (hR : 0 < R) (ht : 0 < t) (ht' : t ≤ 1) (hQ : 0 < Q) :
    volume (patch g a c b R t Q) ≤ ENNReal.ofReal (10 * unitMass * Q * R^3 * t^3) := by
  have hc := unitMass_pos
  apply (measure_union_le _ _).trans
  apply (add_le_add ((measure_union_le _ _).trans (add_le_add
    (smallImage_le g c (t*b*R) (Q/b^3))
    (smallImage_le g a (2*b*R/t) (Q*t^6/b^3))))
    (outerImage_le g a (r := b*R/t) (D := Q*b^6*R^9) (by positivity) (by positivity))).trans
  rw [ballMass_eq_ofReal (by positivity), ballMass_eq_ofReal (by positivity),
    ballMass_eq_ofReal (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = unitMass * Q * R^3 * (9*t^3+t^6) := by
      unfold unitMass
      field_simp
      ring
    _ ≤ unitMass * Q * R^3 * (9*t^3+t^3) := by
      have h63 : t^6 ≤ t^3 := pow_le_pow_of_le_one ht.le ht' (by decide : 3 ≤ 6)
      exact mul_le_mul_of_nonneg_left (add_le_add_right h63 _) (by positivity)
    _ = _ := by ring

/-- The union runs over a site of maximal derivative scale and a site where
the condition bound fails. -/
def patches {n : ℕ} (g : Space → Space) (c : Fin n → Space) (b : Fin n → ℝ)
    (R t Q : ℝ) : Set Space :=
  ⋃ i, ⋃ j, patch g (c i) (c j) (b i) R t Q

lemma patches_volume {n : ℕ} (g : Space → Space) (c : Fin n → Space) (b : Fin n → ℝ)
    {R t Q : ℝ} (hb : ∀ i, 0 < b i) (hR : 0 < R) (ht : 0 < t) (ht' : t ≤ 1)
    (hQ : 0 < Q) :
    volume (patches g c b R t Q) ≤ ENNReal.ofReal ((n : ℝ)^2 *
      (10 * unitMass * Q * R^3 * t^3)) := by
  let u := 10 * unitMass * Q * R^3 * t^3
  calc
    _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, ENNReal.ofReal u := by
      apply (measure_iUnion_fintype_le _ _).trans
      apply Finset.sum_le_sum
      intro i _
      apply (measure_iUnion_fintype_le _ _).trans
      exact Finset.sum_le_sum (fun j _ => patch_volume g (c i) (c j) (hb i) hR ht ht' hQ)
    _ = _ := by
      change _ = ENNReal.ofReal ((n : ℝ)^2 * u)
      rw [ENNReal.ofReal_mul (sq_nonneg (n : ℝ)), ENNReal.ofReal_pow (Nat.cast_nonneg n)]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ENNReal.ofReal_natCast, sq, mul_assoc]

/-- Exact Jacobian identity on the zero graph. Adapted from the graph
calculation in MaxwellProbability.recoveredSite_jacobian. -/
lemma jacobian_aux {n : ℕ} (q : Fin (n+1) → ℝ) (j : Fin (n+1)) (a : Fin n → Space)
    {x : Space} (hq : q j ≠ 0)
    (haway : ∀ i, x ≠ (j.insertNth (recoveredSite q j a x) a : Fin (n+1) → Space) i) :
    ContDiffAt ℝ 1 (recoveredSite q j a) x ∧
    |(fderiv ℝ (recoveredSite q j a) x).det| *
      (2 * siteDerivativeScale q j (j.insertNth (recoveredSite q j a x) a, x)^3) =
      |(fderiv ℝ (force q (j.insertNth (recoveredSite q j a x) a)) x).det| := by
  let u := recoveredSite q j a x
  let p : FieldParameters (n+1) := (j.insertNth u a, x)
  have hu : x ≠ u := by simpa [p] using haway j
  have hothers (i : Fin n) : x ≠ a i := by simpa [p] using haway (j.succAbove i)
  have hfield : otherForce q j a x ≠ 0 := by
    intro h
    have hEq : u = x := by simp [u, recoveredSite, h, inverseCoulombKernel]
    exact hu hEq.symm
  have hd := recoveredSite_contDiffAt q j a hq hothers hfield
  have hrec := hd.differentiableAt one_ne_zero
  refine ⟨hd, ?_⟩
  have hgraph : (fun y => forceMovingSite q j a (y,recoveredSite q j a y)) =ᶠ[𝓝 x]
      fun _ => 0 := by
    have hnear := (otherForce_contDiffAt q j a hothers).continuousAt.tendsto.eventually
      (isOpen_ne.mem_nhds hfield)
    filter_upwards [hnear] with y hy
    exact force_recoveredSite_eq_zero q j a hq hy
  have hF := ((forceMovingSite_contDiffAt q j a hothers hu).differentiableAt one_ne_zero).hasFDerivAt
  have hcomp := partial_comp_eq_neg_of_zero_graph hF hrec.hasFDerivAt hgraph
  obtain ⟨hleft, hright⟩ := forceMovingSite_partials q j a hothers hu
  rw [hleft, hright] at hcomp
  let b := siteDerivativeScale q j p
  have hsiteDet : |((-q j) • fderiv ℝ coulombKernel (x-u)).det| = 2 * b^3 := by
    simpa [b, p, siteDerivativeScale] using
      abs_det_single_site_derivative (sub_ne_zero.mpr hu) (q j)
  have hneg : |(-fderiv ℝ (force q p.1) x).det| = |(fderiv ℝ (force q p.1) x).det| := by
    change |LinearMap.det (-(fderiv ℝ (force q p.1) x).toLinearMap)| = _
    rw [← neg_one_smul ℝ (fderiv ℝ (force q p.1) x).toLinearMap, LinearMap.det_smul,
      finrank_euclideanSpace_fin, abs_mul]
    norm_num
  have hdet (L A : Space →L[ℝ] Space) : |(L.comp A).det| = |L.det| * |A.det| := by
    change |LinearMap.det (L.toLinearMap.comp A.toLinearMap)| = _
    rw [LinearMap.det_comp, abs_mul]
  change _ * (2 * b^3) = |(fderiv ℝ (force q p.1) x).det|
  rw [← hneg, ← hcomp, hdet, hsiteDet, mul_comm]

lemma jacobian {n : ℕ} (p : Fin (n+1) → ℝ) (a : Fin n → Space) (u x : Space)
    (hw : p 0 ≠ 0) (hx : x ∈ equilibria p (Fin.cons u a)) :
    let g := recoveredSite p 0 a
    g x = u ∧ ContDiffAt ℝ 1 g x ∧
    |(fderiv ℝ g x).det| * (2 * (|p 0| / ‖x-u‖^3)^3) =
      |(fderiv ℝ (force p (Fin.cons u a)) x).det| := by
  obtain ⟨hout, hz⟩ := (mem_equilibria_iff_force_zero _ _ _).mp hx
  have h₀ : x ≠ u := fun h => hout ⟨0, by simpa using h.symm⟩
  have heq : ((0 : Fin (n+1)).insertNth u a : Fin (n+1) → Space) = Fin.cons u a := by
    funext i
    cases i using Fin.cases <;> simp
  have h := recoveredSite_eq_of_zero p 0 a hw h₀ (heq.symm ▸ hz)
  have h' : ((0 : Fin (n+1)).insertNth (recoveredSite p 0 a x) a : Fin (n+1) → Space) =
      Fin.cons u a := by rw [h, heq]
  have hh := jacobian_aux p 0 a (x := x) hw (by
    rw [h']
    exact fun i hxi => hout ⟨i,hxi.symm⟩)
  rw [h'] at hh
  exact ⟨h, hh.1, by simpa [siteDerivativeScale] using hh.2⟩

/-- Let B be the derivative scale of the head, S the largest such scale,
and h the distance from the head. Use two different estimates for one
column of the force derivative. -/
lemma column_bounds {D B S N h T e U V : ℝ} (hB : 0 < B) (hV : 0 < V)
    (hT : 0 < T) (he : 0 < e)
    (hdet : D * (2 * B^3) * V ≤ 18 * (2 * (N*S))^2 * U)
    (hop : U ≤ 2 * (N*S) * V) (hfail : T * e * U ≤ 2 * N * (B*h) * V) :
    D ≤ 72 * N^3 * (S/B)^3 ∧
    D * (T * e) ≤ 72 * N^3 * (S/B)^2 * h := by
  constructor
  · apply le_of_mul_le_mul_right _ (show 0 < 2*B^3*V by positivity)
    calc
      _ = D * (2 * B^3) * V := by ring
      _ ≤ 18 * (2 * (N*S))^2 * U := hdet
      _ ≤ 18 * (2 * (N*S))^2 * (2 * (N*S) * V) :=
        mul_le_mul_of_nonneg_left hop (by positivity)
      _ = _ := by field_simp; ring
  · apply le_of_mul_le_mul_right _ (show 0 < 2*B^3*V by positivity)
    calc
      _ = D * (2 * B^3) * V * (T * e) := by ring
      _ ≤ 18 * (2 * (N*S))^2 * U * (T * e) :=
        mul_le_mul_of_nonneg_right hdet (by positivity)
      _ = 18 * (2 * (N*S))^2 * (T * e * U) := by ring
      _ ≤ 18 * (2 * (N*S))^2 * (2 * N * (B*h) * V) :=
        mul_le_mul_of_nonneg_left hfail (by positivity)
      _ = _ := by field_simp; ring

def budget (N : ℝ) := 40000 * N^3

/-- Visibility controls b times the derivative ratio even as b tends to zero. -/
lemma charge_scale {W P h d b : ℝ} (hW : 0 < W) (hP : 0 < P)
    (hh : 0 < h) (hd : 0 < d) (hb : 0 < b) (hb2 : b^2 = P/W)
    (hvis : P/d^2 ≤ 2 * (W/h^2)) :
    P/d^3 / (W/h^3) * b ≤ 8 ∧ (P/d^3 / (W/h^3)) * d^3 = b^2 * h^3 := by
  have hs : (b*h/d)^2 ≤ 2 := by
    rw [div_pow, mul_pow, hb2]
    field_simp at hvis ⊢
    linarith
  have hle : b*h/d ≤ 2 := by nlinarith
  constructor
  · calc
      _ = (b*h/d)^3 := by
        rw [div_pow, mul_pow, show b^3 = b^2*b from by ring, hb2]
        field_simp
      _ ≤ (2 : ℝ)^3 := pow_le_pow_left₀ (by positivity) hle _
      _ = 8 := by norm_num
  · rw [hb2]
    field_simp

/-- Uniform and inverse-ninth-power bounds at the same point. -/
lemma size_bounds {N A b d h R D : ℝ} (hN : 0 < N) (hA : 0 < A)
    (hb : 0 < b) (hd : 0 < d) (hh : 0 < h) (hR : h ≤ R)
    (hAb : A*b ≤ 8) (hAd : A*d^3 = b^2*h^3) (hD : D ≤ 72 * N^3 * A^3) :
    D < budget N/b^3 ∧ D * d^9 < budget N * b^6 * R^9 := by
  constructor
  · apply (lt_div_iff₀ (by positivity)).mpr
    calc
      _ ≤ 72 * N^3 * A^3 * b^3 := mul_le_mul_of_nonneg_right hD (by positivity)
      _ = 72 * N^3 * (A*b)^3 := by ring
      _ ≤ 72 * N^3 * 8^3 := by gcongr
      _ < budget N := by unfold budget; nlinarith [show 0 < N^3 by positivity]
  · calc
      _ ≤ 72 * N^3 * A^3 * d^9 := mul_le_mul_of_nonneg_right hD (by positivity)
      _ = 72 * N^3 * (A*d^3)^3 := by ring
      _ = 72 * N^3 * b^6 * h^9 := by rw [hAd]; ring
      _ ≤ 72 * N^3 * b^6 * R^9 := by gcongr
      _ < budget N * b^6 * R^9 := by
        have hR' := hh.trans_le hR
        unfold budget
        gcongr
        norm_num

lemma middle_bound {N A b h e t T D : ℝ} (hN : 0 < N) (hA : 0 < A)
    (hb : 0 < b) (hh : 0 < h) (he : 0 < e) (ht : 0 < t) (hT : 0 < T)
    (hAb : A*b ≤ 8) (hsep : t*b*h ≤ 8*e) (hpow : 1 ≤ T*t^7)
    (hD : D * (T * e) ≤ 72 * N^3 * A^2 * h) :
    D < budget N * t^6 / b^3 := by
  apply (lt_div_iff₀ (by positivity)).mpr
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ T*e*t by positivity)
  calc
    _ = D * (T * e) * (b^3*t) := by ring
    _ ≤ 72 * N^3 * A^2 * h * (b^3*t) := mul_le_mul_of_nonneg_right hD (by positivity)
    _ = 72 * N^3 * (A*b)^2 * (t*b*h) := by ring
    _ ≤ 72 * N^3 * 8^2 * (8*e) := by gcongr
    _ < budget N * e := by unfold budget; nlinarith [show 0 < N^3 * e by positivity]
    _ ≤ budget N * e * (T*t^7) :=
      le_mul_of_one_le_right (by unfold budget; positivity) hpow
    _ = _ := by ring

/-- All individual fields have magnitude bounded by twice that of the moving site. -/
def Visible {n : ℕ} (p : Fin (n+1) → ℝ) (z : Fin (n+1) → Space) (x : Space) : Prop :=
  ∀ i, |p i| / ‖x-z i‖^2 ≤ 2 * (|p 0| / ‖x-z 0‖^2)

def rel {n : ℕ} (p : Fin (n+1) → ℝ) (i : Fin (n+1)) := Real.sqrt (|p i| / |p 0|)

lemma rel_pos {n : ℕ} {p : Fin (n+1) → ℝ} (hp : ∀ i, p i ≠ 0) (i : Fin (n+1)) :
    0 < rel p i :=
  Real.sqrt_pos.mpr (div_pos (abs_pos.mpr (hp i)) (abs_pos.mpr (hp 0)))

lemma rel_zero {n : ℕ} {p : Fin (n+1) → ℝ} (hp : ∀ i, p i ≠ 0) : rel p 0 = 1 := by
  simp [rel, div_self (abs_ne_zero.mpr (hp 0))]

/-- The two witness indices are chosen independently. -/
lemma bad_columns {n L : ℕ} (p : Fin (n+1) → ℝ) (z : Fin (n+1) → Space)
    (x : Space) (hp : ∀ i, p i ≠ 0) (hx : ∀ i, x ≠ z i)
    (hv : Visible p z x) (hbad : ¬ IsConditioned p z L x) {D : ℝ}
    (hdet : D * (2 * siteDerivativeScale p 0 (z,x)^3) = |(fderiv ℝ (force p z) x).det|) :
    ∃ i j : Fin (n+1), let A := siteDerivativeScale p i (z,x) / siteDerivativeScale p 0 (z,x)
                       1 ≤ A ∧ D ≤ 72 * ((↑(n+1) : ℝ))^3 * A^3 ∧
                       D * (2^L * ‖x-z j‖) ≤ 72 * ((↑(n+1) : ℝ))^3 * A^2 * ‖x-z 0‖ := by
  let N : ℝ := ↑(n+1)
  let B := siteDerivativeScale p 0 (z,x)
  have hd (i : Fin (n+1)) := norm_pos_iff.mpr (sub_ne_zero.mpr (hx i))
  have hB : 0 < B := div_pos (abs_pos.mpr (hp 0)) (pow_pos (hd 0) _)
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
    (fun i => siteDerivativeScale p i (z,x)) Finset.univ_nonempty
  let S := siteDerivativeScale p i (z,x)
  have hdom : B ≤ S := hi 0 (Finset.mem_univ _)
  have hS := hB.trans_le hdom
  have hJ : fieldDerivativeScale p (z,x) ≤ N*S := by
    calc
      _ ≤ ∑ _i : Fin (n+1), S := Finset.sum_le_sum hi
      _ = N*S := by simp [nsmul_eq_mul,N]
  have hop (v : Space) : ‖fderiv ℝ (force p z) x v‖ ≤ 2 * (N*S) * ‖v‖ := by
    apply (fderiv_force_norm_le_two_scale p z hx v).trans
    gcongr
  have hF : forceScale p z x ≤ 2 * N * (B * ‖x-z 0‖) := by
    calc
      _ ≤ ∑ _i : Fin (n+1), 2 * (|p 0| / ‖x-z 0‖^2) :=
        Finset.sum_le_sum (fun j _ => hv j)
      _ = N * (2 * (|p 0| / ‖x-z 0‖^2)) := by simp [nsmul_eq_mul,N]
      _ = 2 * N * (B * ‖x-z 0‖) := by
        change _ = 2 * N * (|p 0| / ‖x-z 0‖^3 * ‖x-z 0‖)
        have hh := hd 0
        field_simp
  unfold IsConditioned at hbad
  push Not at hbad
  obtain ⟨v,j,hfail⟩ := hbad
  have hv0 : 0 < ‖v‖ := norm_pos_iff.mpr (by intro heq; simp [heq] at hfail)
  have hdv := abs_det_mul_norm_le_opNorm_sq (show 0 ≤ 2*(N*S) by unfold N; positivity) hop v
  rw [← hdet] at hdv
  exact ⟨i,j,(one_le_div hB).mpr hdom, column_bounds hB hv0 (by positivity) (hd j) hdv
    (hop v) (hfail.le.trans (mul_le_mul_of_nonneg_right hF hv0.le))⟩

/-- A fixed center is used even for index zero, so this union is independent of u. -/
def badHeads {n : ℕ} (p : Fin (n+1) → ℝ) (a : Fin n → Space) (R t : ℝ) :=
  patches (recoveredSite p 0 a) (Fin.cons 0 a) (rel p) R t (budget ↑(n+1))

lemma badHeads_contains {n L : ℕ} (p : Fin (n+1) → ℝ) (a : Fin n → Space)
    (u x : Space) (hp : ∀ i, p i ≠ 0) (hx : x ∈ equilibria p (Fin.cons u a))
    (hv : Visible p (Fin.cons u a) x) (hbad : ¬ IsConditioned p (Fin.cons u a) L x)
    {t R : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hpow : 1 ≤ 2^L*t^7)
    (hxR : ‖x‖ < R) (hhR : ‖x-u‖ ≤ R) : u ∈ badHeads p a R t := by
  let z : Fin (n+1) → Space := Fin.cons u a
  let c : Fin (n+1) → Space := Fin.cons 0 a
  let g := recoveredSite p 0 a
  let D := |(fderiv ℝ g x).det|
  let N : ℝ := ↑(n+1)
  have hN : 0 < N := by unfold N; positivity
  have haway (i : Fin (n+1)) : x ≠ z i := fun h => hx.1 ⟨i,h.symm⟩
  have hd (i : Fin (n+1)) := norm_pos_iff.mpr (sub_ne_zero.mpr (haway i))
  obtain ⟨hg,hg',hdet⟩ := jacobian p a u x (hp 0) hx
  have hdet' : D * (2 * siteDerivativeScale p 0 (z,x)^3) =
      |(fderiv ℝ (force p z) x).det| := by simpa [siteDerivativeScale,z] using hdet
  obtain ⟨i,j,ha,hD,hD'⟩ := bad_columns p z x hp haway hv hbad hdet'
  let A := siteDerivativeScale p i (z,x) / siteDerivativeScale p 0 (z,x)
  let b := rel p i
  have hA : 0 < A := zero_lt_one.trans_le ha
  have hb : 0 < b := rel_pos hp i
  have hb2 : b^2 = |p i| / |p 0| := Real.sq_sqrt (by positivity)
  obtain ⟨hAb,hAd⟩ := charge_scale (abs_pos.mpr (hp 0)) (abs_pos.mpr (hp i))
    (hd 0) (hd i) hb hb2 (hv i)
  have hh : ‖x-z 0‖ ≤ R := by simpa [z] using hhR
  have hR := (hd 0).trans_le hh
  obtain ⟨hsize,hext⟩ := size_bounds hN hA hb (hd i) (hd 0) hh hAb hAd hD
  apply mem_iUnion.mpr
  refine ⟨i, mem_iUnion.mpr ⟨j, ?_⟩⟩
  change u ∈ patch g (c i) (c j) b R t (budget N)
  by_cases hnear : ‖x-c j‖ < t*b*R
  · exact Or.inl (Or.inl ⟨x, ⟨hg',hnear,hsize⟩, hg⟩)
  have hsep : t*b*‖x-z 0‖ ≤ 8 * ‖x-z j‖ := by
    cases j using Fin.cases with
    | zero =>
      have h₁ : b ≤ 8 := (le_mul_of_one_le_left hb.le ha).trans hAb
      have h₂ : t * b ≤ 8 := (mul_le_of_le_one_left hb.le ht1).trans h₁
      exact mul_le_mul_of_nonneg_right h₂ (norm_nonneg _)
    | succ j =>
      have hj : t*b*R ≤ ‖x-z j.succ‖ := by simpa [c,z] using le_of_not_gt hnear
      exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ t*b)).trans
        (hj.trans (le_mul_of_one_le_left (norm_nonneg _) (by norm_num)))
  by_cases hfar : b*R/t < ‖x-c i‖
  · have heq : c i = z i := by
      cases i using Fin.cases with
      | zero =>
        have h₁ : R/t < ‖x‖ := by simpa [b,c,rel_zero hp] using hfar
        exact False.elim ((not_lt.mpr (le_div_self hR.le ht ht1)) (h₁.trans hxR))
      | succ i => simp [c,z]
    exact Or.inr ⟨x, ⟨hg',hfar,by rw [heq]; exact hext⟩, hg⟩
  · have hi : ‖x-c i‖ < 2*b*R/t := by
      apply (le_of_not_gt hfar).trans_lt
      rw [show 2*b*R/t = 2*(b*R/t) by ring]
      exact lt_mul_of_one_lt_left (by positivity) (by norm_num)
    have hm := middle_bound hN hA hb (hd 0) (hd j) ht (by positivity) hAb hsep hpow hD'
    exact Or.inl (Or.inr ⟨x, ⟨hg',hi,hm⟩, hg⟩)

/-- If a remote equilibrium is visible, then no fixed charge can be much
stronger than the moving one. This implication needs no minimum separation. -/
lemma remote_total {n : ℕ} (p : Fin (n+1) → ℝ) (z : Fin (n+1) → Space)
    (hz : ∀ i, ‖z i‖ ≤ 2) {x : Space} (hx : 8 ≤ ‖x‖) (hv : Visible p z x) :
    (∑ i, |p i|) ≤ 8 * (↑(n+1) : ℝ) * |p 0| := by
  have hd (i : Fin (n+1)) : 0 < ‖x-z i‖ := by
    linarith [norm_sub_norm_le x (z i), hz i]
  calc
    _ ≤ ∑ _i : Fin (n+1), 8 * |p 0| := by
      apply Finset.sum_le_sum
      intro i _
      have hd' : ‖x-z i‖ ≤ 2 * ‖x-z 0‖ := by
        linarith [norm_sub_le x (z i), norm_sub_norm_le x (z 0), hz i, hz 0]
      calc
        _ ≤ 2 * (|p 0| / ‖x-z 0‖^2) * ‖x-z i‖^2 := (div_le_iff₀ (pow_pos (hd i) _)).mp (hv i)
        _ ≤ 2 * (|p 0| / ‖x-z 0‖^2) * (2 * ‖x-z 0‖)^2 := by gcongr
        _ = _ := by
          have h := hd 0
          field_simp
          ring
    _ = _ := by simp [nsmul_eq_mul]; ring

def Remote (B : ℝ) : Prop :=
  ∀ {m : ℕ} (q : Fin m → ℝ) (a : Fin m → Space),
    (∀ i, ‖a i‖ ≤ 2) → (0 < ∑ i, |q i|) → ∀ {η : ℝ}, 0 < η → η ≤ 1 →
    η * (∑ i, |q i|) ≤ ‖firstMoment q a‖ →
    {x | x ∈ equilibria q a ∧ B/η ≤ ‖x‖}.encard ≤ 1

def weakDipole {n : ℕ} (p : Fin (n+1) → ℝ) (a : Fin n → Space) (η : ℝ) : Set Space :=
  {u | ‖firstMoment p (Fin.cons u a)‖ < η * (8 * (↑(n+1) : ℝ) * |p 0|)}

lemma weakDipole_volume {n : ℕ} (p : Fin (n+1) → ℝ) (a : Fin n → Space) (η : ℝ)
    (hp : p 0 ≠ 0) :
    volume (weakDipole p a η) ≤ ballMass (η * (8 * (↑(n+1) : ℝ))) := by
  let r := η * (8 * (↑(n+1) : ℝ) * |p 0|)
  have hr : r / |p 0| = η * (8 * (↑(n+1) : ℝ)) := by
    unfold r
    rw [← mul_assoc η, mul_div_cancel_right₀ _ (abs_ne_zero.mpr hp)]
  rw [← hr]
  apply le_trans _ (volume_affine_small_ball_le hp (∑ i, p i.succ • a i) r)
  apply measure_mono
  intro u hu
  change ‖firstMoment p (Fin.cons u a)‖ < r at hu
  rw [firstMoment, Fin.sum_univ_succ] at hu
  simpa using hu

def observed {n : ℕ} (p : Fin (n+1) → ℝ) (z : Fin (n+1) → Space) : Set Space :=
  {x ∈ nondegenerateEquilibria p z | Visible p z x}

lemma observed_far {n : ℕ} (p : Fin (n+1) → ℝ) (a : Fin n → Space)
    (u : Space) (hp : p 0 ≠ 0) (hz : ∀ i, ‖(Fin.cons u a : Fin (n+1) → Space) i‖ ≤ 2)
    {η B : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hB : 8 ≤ B) (hrem : Remote B)
    (hu : u ∉ weakDipole p a η) :
    {x ∈ observed p (Fin.cons u a) | B/η ≤ ‖x‖}.encard ≤ 1 := by
  let z : Fin (n+1) → Space := Fin.cons u a
  let S := {x ∈ observed p z | B/η ≤ ‖x‖}
  by_cases h : S.Nonempty
  · obtain ⟨x,hx⟩ := h
    have hx8 : 8 ≤ ‖x‖ := hB.trans ((le_div_self (by linarith : 0 ≤ B) hη hη1).trans hx.2)
    have htotal := remote_total p z hz hx8 hx.1.2
    have hpos : 0 < ∑ i, |p i| :=
      Finset.sum_pos' (fun i _ => abs_nonneg _) ⟨0, Finset.mem_univ _, abs_pos.mpr hp⟩
    have hgood : η * (∑ i, |p i|) ≤ ‖firstMoment p z‖ :=
      (mul_le_mul_of_nonneg_left htotal hη.le).trans (le_of_not_gt hu)
    exact (encard_mono (show S ⊆ {x | x ∈ equilibria p z ∧ B/η ≤ ‖x‖} from
      fun _ hy => ⟨hy.1.1.1, hy.2⟩)).trans (hrem p z hz hpos hη hη1 hgood)
  · change S.encard ≤ 1
    rw [not_nonempty_iff_eq_empty.mp h, encard_empty]
    exact zero_le

def constant (B : ℝ) := 10 * unitMass * 40000 * (2*B)^3 + unitMass * 8^3

def exceptHeads {n : ℕ} (p : Fin (n+1) → ℝ) (a : Fin n → Space) (B η : ℝ) :=
  badHeads p a (2*B/η) (η^2) ∪ weakDipole p a η ∪ range a ∪ physicalCubeᶜ

lemma except_volume {n : ℕ} (p : Fin (n+1) → ℝ) (a : Fin n → Space)
    {B η : ℝ} (hB : 8 ≤ B) (hη : 0 < η) (hη1 : η ≤ 1) (hp : ∀ i, p i ≠ 0) :
    singlePhysicalCube (exceptHeads p a B η) ≤
      ENNReal.ofReal (constant B * (↑(n+1) : ℝ)^5 * η^3) := by
  have hu := unitMass_pos
  have hB' : 0 < B := by linarith
  let N : ℝ := ↑(n+1)
  have hN : 1 ≤ N := by unfold N; push_cast; simp
  have hN' : 0 < N := zero_lt_one.trans_le hN
  have h1 : singlePhysicalCube (range a) = 0 := by
    apply le_antisymm _ bot_le
    exact (singlePhysicalCube_le_volume _).trans (finite_range a |>.measure_zero volume).le
  have h2 : singlePhysicalCube physicalCubeᶜ = 0 := by
    rw [singlePhysicalCube_eq_restrict, Measure.restrict_apply measurableSet_physicalCube.compl,
      compl_inter_self, measure_empty]
  have hpatch : volume (badHeads p a (2*B/η) (η^2)) ≤
      ENNReal.ofReal (N^2 * (10 * unitMass * budget N * (2*B/η)^3 * (η^2)^3)) :=
    patches_volume _ _ _ (rel_pos hp) (by positivity) (by positivity)
      (pow_le_one₀ hη.le hη1) (by unfold budget; positivity)
  unfold exceptHeads
  apply (measure_union_le _ _).trans
  rw [h2, add_zero]
  apply (measure_union_le _ _).trans
  rw [h1, add_zero]
  apply (singlePhysicalCube_le_volume _).trans
  apply (measure_union_le _ _).trans
  apply (add_le_add hpatch (weakDipole_volume p a η (hp 0))).trans
  rw [ballMass_eq_ofReal (by positivity)]
  change ENNReal.ofReal _ + ENNReal.ofReal (unitMass * (η*(8*N))^3) ≤ _
  have hQ : 0 < budget N := by unfold budget; positivity
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = (10 * unitMass * 40000 * (2*B)^3) * N^5 * η^3 + unitMass * 8^3 * N^3 * η^3 := by
      unfold budget
      field_simp
    _ ≤ (10 * unitMass * 40000 * (2*B)^3) * N^5 * η^3 + unitMass * 8^3 * N^5 * η^3 := by
      have h35 : N^3 ≤ N^5 := pow_le_pow_right₀ hN (by decide : 3 ≤ 5)
      gcongr
    _ = constant B * N^5 * η^3 := by unfold constant; ring

/-- No measurability assumption on S is necessary. -/
lemma find_good (S : Set (Fin 3 → ℝ)) (E : Set Space)
    (h : singlePhysicalCube E < singleCoordinateCube S) :
    ∃ v ∈ S, WithLp.toLp 2 v ∉ E := by
  by_contra! hf
  have sub : S ⊆ WithLp.toLp 2 ⁻¹' E := fun v hv => hf v hv
  exact (not_le.mpr h) ((measure_mono sub).trans (measurePreserving_site.measure_preimage_le E))

lemma dyadic {K : ℝ} (hK : 0 < K) : ∃ a : ℕ, ∀ N s l : ℕ, N ≤ 2^l →
    ENNReal.ofReal (K * (N : ℝ)^5 * ((2 : ℝ)^(a+5*l+s))⁻¹ ^ 3) < (1/2 : ℝ≥0∞)^s := by
  obtain ⟨a,ha⟩ := pow_unbounded_of_one_lt K (by norm_num : (1 : ℝ) < 2)
  refine ⟨a, ?_⟩
  intro N s l hl
  let u := a+5*l+s
  have hlt : K * (N : ℝ)^5 < (2 : ℝ)^(a+5*l) := by
    calc
      _ ≤ K * ((2 : ℝ)^l)^5 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hl) _) hK.le
      _ < (2 : ℝ)^a * ((2 : ℝ)^l)^5 := mul_lt_mul_of_pos_right ha (by positivity)
      _ = _ := by rw [← pow_mul, Nat.mul_comm l 5, pow_add]
  have h1 : 1 ≤ (2 : ℝ)^u := one_le_pow₀ (by norm_num)
  have h3 : ((2 : ℝ)^u)⁻¹ ^ 3 ≤ ((2 : ℝ)^u)⁻¹ :=
    pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ h1) (by decide)
  have hreal : K * (N : ℝ)^5 * ((2 : ℝ)^u)⁻¹ ^ 3 < (1/2 : ℝ)^s := by
    calc
      _ ≤ K * (N : ℝ)^5 * ((2 : ℝ)^u)⁻¹ := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ < (2 : ℝ)^(a+5*l) * ((2 : ℝ)^u)⁻¹ := mul_lt_mul_of_pos_right hlt (by positivity)
      _ = _ := by
        unfold u
        rw [pow_add (2 : ℝ) (a+5*l) s, one_div, inv_pow]
        field_simp
  have h := (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < (1/2 : ℝ)^s)).mpr hreal
  rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_div_of_pos (by norm_num)] at h
  norm_num [u] at h ⊢
  exact h

def ConditionCount (C : ℕ) : Prop :=
  ∀ (N : ℕ), 0 < N → ∀ (p : Fin N → ℝ) (z : Fin N → Space),
    Function.Injective z → (∀ i, p i ≠ 0) → ∀ (L : ℕ) (T : Finset Space),
    (∀ x ∈ T, x ∈ equilibria p z) → (∀ x ∈ T, IsConditioned p z L x) →
    T.card ≤ C * N^2 * (L+1)^3

lemma good_count {B : ℝ} (hB : 8 ≤ B) (hrem : Remote B)
    {C : ℕ} (hct : ConditionCount C) {n : ℕ} (p : Fin (n+1) → ℝ) (a : Fin n → Space)
    (hp : ∀ i, p i ≠ 0) (ha : Function.Injective a) (hc : ∀ i, a i ∈ physicalCube)
    (d : ℕ) (u : Space) (hu : u ∉ exceptHeads p a B ((2 : ℝ)^d)⁻¹) :
    (observed p (Fin.cons u a)).encard ≤ ↑(C*(n+1)^2*(14*d+1)^3 + 1 : ℕ) := by
  let η := ((2 : ℝ)^d)⁻¹
  let z : Fin (n+1) → Space := Fin.cons u a
  have hη : 0 < η := by unfold η; positivity
  have hη1 : η ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have h8 := hB.trans (le_div_self (by linarith : 0 ≤ B) hη hη1)
  have huc : u ∈ physicalCube := by
    by_contra hf
    exact hu (Or.inr hf)
  have hiz : Function.Injective z :=
    Fin.cons_injective_iff.mpr ⟨fun h => hu (Or.inl (Or.inr h)), ha⟩
  have hz (i : Fin (n+1)) : ‖z i‖ ≤ 2 := by
    cases i using Fin.cases with
    | zero => simpa [z] using norm_site_le_two huc
    | succ i => simpa [z] using norm_site_le_two (hc i)
  have hfar := observed_far p a u (hp 0) hz hη hη1 hB hrem
    (fun h => hu (Or.inl (Or.inl (Or.inr h))))
  let X := observed p z
  let S := {x ∈ X | ‖x‖ < B/η}
  let T := {x ∈ X | B/η ≤ ‖x‖}
  have hpow : 1 ≤ (2 : ℝ)^(14*d) * (η^2)^7 := by
    unfold η
    rw [← pow_mul, inv_pow, ← pow_mul, show d*(2*7) = 14*d by omega, mul_inv_cancel₀ (by positivity)]
  have hnear : S.encard ≤ ↑(C*(n+1)^2*(14*d+1)^3 : ℕ) := by
    apply encard_le_of_finset_bounds
    intro U hU
    apply hct (n+1) (Nat.succ_pos _) p z hiz hp (14*d) U (fun x hx => (hU hx).1.1.1)
    intro x hx
    obtain ⟨⟨he, hv⟩, hnorm⟩ := hU hx
    by_contra hbad
    have hxR : ‖x‖ < 2*B/η := by rw [mul_div_assoc]; linarith
    have hhR : ‖x-u‖ ≤ 2*B/η := by
      rw [mul_div_assoc]
      linarith [norm_sub_le x u, norm_site_le_two huc]
    have mem := badHeads_contains p a u x hp he.1 hv hbad (by positivity)
      (pow_le_one₀ hη.le hη1) hpow hxR hhR
    exact hu (Or.inl (Or.inl (Or.inl mem)))
  have hsub : X ⊆ S ∪ T :=
    fun x hx => (lt_or_ge ‖x‖ (B/η)).imp (fun h => ⟨hx,h⟩) (fun h => ⟨hx,h⟩)
  rw [Nat.cast_add, Nat.cast_one]
  exact (encard_mono hsub).trans ((encard_union_le S T).trans (add_le_add hnear hfar))

/-- The precision depends only on a binary size bound for the number of
charges and the probability exponent. All tail positions are fixed. -/
theorem quantitative :
    ∃ C A : ℕ, ∀ (n s l : ℕ), n+1 ≤ 2^l →
    ∀ (p : Fin (n+1) → ℝ) (a : Fin n → Space), (∀ i, p i ≠ 0) →
    Function.Injective a → (∀ i, a i ∈ physicalCube) → ∀ (k : ℕ),
    (1/2 : ℝ≥0∞)^s ≤ singleCoordinateCube {v |
      (k : ℕ∞) ≤ (observed p (Fin.cons (WithLp.toLp 2 v) a)).encard} →
    k ≤ C*(n+1)^2*(14*(A+5*l+s)+1)^3 + 1 := by
  obtain ⟨B,hB,hrem⟩ := exists_remote_equilibria_encard_le_one
  obtain ⟨C,hct⟩ := OMA.MaxwellConditionBundle.acceptedCount
  have hu := unitMass_pos
  have hB' : 0 < B := by linarith
  obtain ⟨A,hA⟩ := dyadic (show 0 < constant B by unfold constant; positivity)
  refine ⟨C,A,?_⟩
  intro n s l hl p a hp ha hc k hk
  let d := A+5*l+s
  have hη : 0 < ((2 : ℝ)^d)⁻¹ := by positivity
  have hη1 : ((2 : ℝ)^d)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have he := (except_volume p a hB hη hη1 hp).trans_lt (hA (n+1) s l hl)
  obtain ⟨v,hv,hgood⟩ := find_good _ _ (he.trans_le hk)
  have hk' : (k : ℕ∞) ≤ (observed p (Fin.cons (WithLp.toLp 2 v) a)).encard := hv
  have hm := hk'.trans (good_count hB hrem (C := C) hct p a hp ha hc d _ hgood)
  exact_mod_cast hm

lemma absorb (C A n s : ℕ) :
    C*(n+1)^2*(14*(A+5*(n+1)+s)+1)^3 + 1 ≤
    (C*(14*(A+6)+1)^3+1)*(n+s+1)^5 := by
  let r := n+s+1
  let M := 14*(A+6)+1
  have hr : 1 ≤ r := by unfold r; omega
  have h₁ : n+1 ≤ r := by unfold r; omega
  have h₂ : 14*(A+5*(n+1)+s)+1 ≤ M*r := by
    have h₃ : A ≤ A*r := Nat.le_mul_of_pos_right _ hr
    unfold M
    rw [Nat.add_mul, Nat.mul_assoc, Nat.add_mul, one_mul]
    omega
  calc
    _ ≤ C*r^2*(M*r)^3 + r^5 := Nat.add_le_add
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₁ _))
        (Nat.pow_le_pow_left h₂ _)) (one_le_pow₀ hr)
    _ = (C*M^3+1)*r^5 := by ring

theorem result : OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R4.H2 := by
  obtain ⟨C,A,h⟩ := quantitative
  refine ⟨C*(14*(A+6)+1)^3+1,?_⟩
  intro n s _ w q a hw hq ha hc k hk
  let p : Fin (n+1) → ℝ := Fin.cons w q
  let b := fun j => WithLp.toLp 2 (a j)
  have hp (i : Fin (n+1)) : p i ≠ 0 := by
    cases i using Fin.cases with
    | zero => simpa [p] using hw
    | succ i => simpa [p] using hq i
  have hb : Function.Injective b := fun i j he => ha (congrArg WithLp.ofLp he)
  have hcube (i : Fin n) : b i ∈ physicalCube := fun j _ => hc i j
  apply le_trans _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega : 0 < n+s+1)
    (by decide : 5 ≤ 16)))
  apply le_trans _ (absorb C A n s)
  apply h n s (n+1) Nat.lt_two_pow_self.le p b hp hb hcube k
  apply le_trans hk
  apply measure_mono
  intro v hv
  simp only [Set.mem_ofPred_eq] at hv ⊢
  apply le_trans hv
  apply encard_mono
  rintro x ⟨hx,hvis⟩
  refine ⟨hx,?_⟩
  intro i
  cases i using Fin.cases with
  | zero =>
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  | succ i => simpa [p,b] using hvis i

end OneMovingCharge
end

theorem OMA.solution : OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R4.H2 := by
  exact OneMovingCharge.result
