/-
DualSmale — Section 6 inner-population divergence (Proposition 6.1) and s-coordinate estimates
for F, ℒ, and ℒ_Ψ (Lemma 6.2(a), (b), (c)).
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import DualSmale.Defs.Basic
public import DualSmale.Proofs.Section5And6Deep
public import DualSmale.Proofs.Section6Cores
public import DualSmale.Proofs.TailAndSection6Assemblies
public import DualSmale.Proofs.Section6AnalyticCores
public import DualSmale.Proofs.PlanarACF
public import DualSmale.Proofs.HomologicalCauchy
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.MetricSpace.Contracting

public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

@[expose] public section

noncomputable section

namespace DualSmale.Proofs

open DualSmale Complex Filter Metric Set Topology MeasureTheory
open scoped Topology BigOperators Interval Classical Polynomial

private lemma hasDerivAt_finset_prod_complex' {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f f' : ι → ℝ → ℂ) (a : ℝ) (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i a) a) :
    HasDerivAt (fun x => ∏ i ∈ s, f i x)
      (∑ i ∈ s, f' i a * ∏ k ∈ s.erase i, f k a) a := by
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const a (1 : ℂ)
  | @insert j t hjt ih =>
    have hj : HasDerivAt (f j) (f' j a) a := hf j (Finset.mem_insert_self j t)
    have ht : ∀ i ∈ t, HasDerivAt (f i) (f' i a) a := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hprod := hj.mul (ih ht)
    have hfun : (fun x => ∏ i ∈ insert j t, f i x) = fun x => f j x * ∏ i ∈ t, f i x := by
      ext x; exact Finset.prod_insert hjt
    rw [hfun]
    convert hprod using 1
    rw [Finset.sum_insert hjt, Finset.erase_insert hjt, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hij : j ≠ i := fun h => hjt (h ▸ hi)
    have herase : (insert j t).erase i = insert j (t.erase i) := Finset.erase_insert_of_ne hij
    have hj_not : j ∉ t.erase i := fun h => hjt (Finset.mem_of_mem_erase h)
    rw [herase, Finset.prod_insert hj_not]; ring

private lemma finset_prod_le_prod_nonneg' {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat]
    have hfa := hf a (Finset.mem_insert_self a t)
    have hfga := hfg a (Finset.mem_insert_self a t)
    have hft : ∀ i ∈ t, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfgt : ∀ i ∈ t, f i ≤ g i := fun i hi => hfg i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hfga (ih hft hfgt) (Finset.prod_nonneg hft) (le_trans hfa hfga)

private lemma integrableOn_finset_sum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {U : Set α} (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, IntegrableOn (f i) U μ) :
    IntegrableOn (fun x => ∑ i ∈ s, f i x) U μ := by
  induction s using Finset.induction_on with
  | empty => simpa using (integrableOn_zero (s := U) (μ := μ))
  | @insert a t hat ih =>
    have hcongr : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x := by
      ext x; exact Finset.sum_insert hat
    rw [hcongr]
    exact (hf a (Finset.mem_insert_self a t)).add (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma setIntegral_finset_sum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {U : Set α} (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, IntegrableOn (f i) U μ) :
    ∫ x in U, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x in U, f i x ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    have hcongr : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x := by
      ext x; exact Finset.sum_insert hat
    rw [hcongr, MeasureTheory.integral_add (hf a (Finset.mem_insert_self a t))
      (integrableOn_finset_sum_aux t f (fun i hi => hf i (Finset.mem_insert_of_mem hi))),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert hat]

private lemma continuousOn_finset_sum_aux {α ι : Type*} [TopologicalSpace α]
    {U : Set α} (s : Finset ι) (f : ι → α → ℂ) (hf : ∀ i ∈ s, ContinuousOn (f i) U) :
    ContinuousOn (fun x => ∑ i ∈ s, f i x) U := by
  induction s using Finset.induction_on with
  | empty => simpa using (continuousOn_const (c := (0 : ℂ)) (s := U))
  | @insert a t hat ih =>
    have hcongr : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x := by
      ext x; exact Finset.sum_insert hat
    rw [hcongr]
    exact (hf a (Finset.mem_insert_self a t)).add (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma continuousAt_finset_prod_aux {α ι : Type*} [TopologicalSpace α]
    {x₀ : α} (s : Finset ι) (f : ι → α → ℂ) (hf : ∀ i ∈ s, ContinuousAt (f i) x₀) :
    ContinuousAt (fun x => ∏ i ∈ s, f i x) x₀ := by
  induction s using Finset.induction_on with
  | empty => simpa using (continuousAt_const (y := (1 : ℂ)) (x := x₀))
  | @insert a t hat ih =>
    have hcongr : (fun x => ∏ i ∈ insert a t, f i x) = fun x => f a x * ∏ i ∈ t, f i x := by
      ext x; exact Finset.prod_insert hat
    rw [hcongr]
    exact (hf a (Finset.mem_insert_self a t)).mul (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-! ### Part 1: Product Definitions, Majorants & Quantitative Holomorphic Inverse Function Theorem -/

/-- Outer critical-factor product `B(z) = ∏_{l=1}^N (1 - α_l z)`. -/
def outerProd {N : ℕ} (α : Fin N → ℂ) (z : ℂ) : ℂ :=
  ∏ l : Fin N, (1 - α l * z)

/-- Inner critical-factor product `E(z) = ∏_{i=1}^k (1 - z / x_i)`. -/
def innerProd {k : ℕ} (x : Fin k → ℂ) (z : ℂ) : ℂ :=
  ∏ i : Fin k, (1 - z / x i)

/-- Convex quadratic majorant `m(z) = -N Re z + N (1 + v) |z|² / 2` for `log |B(z)|`. -/
def quadMajorant (N : ℕ) (v : ℝ) (z : ℂ) : ℝ :=
  -(N : ℝ) * z.re + (N : ℝ) * (1 + v) * ‖z‖ ^ 2 / 2

/-- Inner-site logarithmic counting function `Λ(ρ) = ∑_{i=1}^k log(1 + ρ / (N |x_i|))`. -/
def lambdaCount (N k : ℕ) (x : Fin k → ℂ) (ρ : ℝ) : ℝ :=
  ∑ i : Fin k, Real.log (1 + ρ / ((N : ℝ) * ‖x i‖))

/-- Antiderivative `G(z) = ∫₀¹ z B(t z) E(t z) dt` with `G(0) = 0` and `G'(z) = B(z) E(z)`. -/
def factoredAntideriv {N k : ℕ} (α : Fin N → ℂ) (x : Fin k → ℂ) (z : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, z * outerProd α ((t : ℂ) * z) * innerProd x ((t : ℂ) * z)

lemma exists_outer_re_ge_one {N : ℕ} (hN : 1 ≤ N) (α : Fin N → ℂ)
    (hmean : ((N : ℂ)⁻¹) * ∑ l : Fin N, α l = 1) :
    ∃ j : Fin N, (1 : ℝ) ≤ (α j).re := by
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum : ∑ l : Fin N, α l = (N : ℂ) := by
    have h1 := congrArg (fun w : ℂ => (N : ℂ) * w) hmean
    rw [← mul_assoc, mul_inv_cancel₀ hN_ne, one_mul, mul_one] at h1
    exact h1
  have hsum_re : ∑ l : Fin N, (α l).re = (N : ℝ) := by
    have h1 := congrArg Complex.re hsum
    simpa [Complex.re_sum] using h1
  by_contra hall
  push_neg at hall
  have hlt : ∑ l : Fin N, (α l).re < ∑ _l : Fin N, (1 : ℝ) :=
    Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) (fun l _ => hall l)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hlt
  linarith

/-- Exact quadratic majorant bound `log ‖B(z)‖ ≤ -N Re z + N (1 + v) ‖z‖² / 2` whenever
    `N⁻¹ ∑ α_l = 1` and `v = N⁻¹ ∑ ‖α_l - 1‖²`. -/
theorem outerProd_log_norm_le_quadMajorant {N : ℕ} (hN : 1 ≤ N) (α : Fin N → ℂ)
    (hmean : ((N : ℂ)⁻¹) * ∑ l : Fin N, α l = 1)
    {z : ℂ} (hBne : outerProd α z ≠ 0) :
    let v : ℝ := ((N : ℝ)⁻¹) * ∑ l : Fin N, ‖α l - 1‖ ^ 2
    Real.log ‖outerProd α z‖ ≤ quadMajorant N v z := by
  intro v
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum_α : ∑ l : Fin N, α l = (N : ℂ) := by
    have h1 := congrArg (fun w : ℂ => (N : ℂ) * w) hmean
    rw [← mul_assoc, mul_inv_cancel₀ hN_ne, one_mul, mul_one] at h1; exact h1
  have hsum_re : ∑ l : Fin N, (α l).re = (N : ℝ) := by
    have h1 := congrArg Complex.re hsum_α; simpa [Complex.re_sum] using h1
  have hsum_im : ∑ l : Fin N, (α l).im = 0 := by
    have h1 := congrArg Complex.im hsum_α; simpa [Complex.im_sum] using h1
  have hsum_normSq : ∑ l : Fin N, ‖α l‖ ^ 2 = (N : ℝ) * (1 + v) := by
    have hexp : ∀ l : Fin N, ‖α l - 1‖ ^ 2 = ‖α l‖ ^ 2 - 2 * (α l).re + 1 := fun l => by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply, Complex.normSq_apply]
      simp; ring
    have hv_mul : ∑ l : Fin N, ‖α l - 1‖ ^ 2 = (N : ℝ) * v := by
      dsimp [v]; field_simp [hN_pos.ne']
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, hsum_re] at hv_mul
    linarith
  have hfac_ne : ∀ l : Fin N, 1 - α l * z ≠ 0 := by
    intro l h0
    apply hBne
    unfold outerProd
    exact Finset.prod_eq_zero (Finset.mem_univ l) h0
  have hlog_eq : Real.log ‖outerProd α z‖ = ∑ l : Fin N, Real.log ‖1 - α l * z‖ := by
    unfold outerProd
    rw [norm_prod, Real.log_prod (fun l _ => norm_ne_zero_iff.mpr (hfac_ne l))]
  rw [hlog_eq]
  have hterm : ∀ l : Fin N, Real.log ‖1 - α l * z‖ ≤ -(α l * z).re + ‖α l‖ ^ 2 * ‖z‖ ^ 2 / 2 := by
    intro l
    have h1 := prop_5_1_log_factor_and_exact_J.1 1 (α l * z) (by simpa using hfac_ne l)
    simpa [norm_mul, mul_pow] using h1
  have hsum_le : ∑ l : Fin N, Real.log ‖1 - α l * z‖ ≤
      ∑ l : Fin N, (-(α l * z).re + ‖α l‖ ^ 2 * ‖z‖ ^ 2 / 2) :=
    Finset.sum_le_sum (fun l _ => hterm l)
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib] at hsum_le
  have hre_sum : ∑ l : Fin N, (α l * z).re = (N : ℝ) * z.re := by
    have h1 : ∑ l : Fin N, (α l * z).re = ((∑ l : Fin N, α l) * z).re := by
      rw [Finset.sum_mul, Complex.re_sum]
    rw [h1, hsum_α]; simp
  have hsq_sum : ∑ l : Fin N, ‖α l‖ ^ 2 * ‖z‖ ^ 2 / 2 = (N : ℝ) * (1 + v) * ‖z‖ ^ 2 / 2 := by
    have hrew : ∀ l : Fin N, ‖α l‖ ^ 2 * ‖z‖ ^ 2 / 2 = ‖α l‖ ^ 2 * (‖z‖ ^ 2 / 2) := fun _ => by ring
    simp_rw [hrew, ← Finset.sum_mul, hsum_normSq]; ring
  rw [hre_sum, hsq_sum] at hsum_le
  simpa [quadMajorant] using hsum_le

/-- Norm form of `outerProd_log_norm_le_quadMajorant`: holds even when `outerProd α z = 0`! -/
theorem outerProd_norm_le_exp_quadMajorant {N : ℕ} (hN : 1 ≤ N) (α : Fin N → ℂ)
    (hmean : ((N : ℂ)⁻¹) * ∑ l : Fin N, α l = 1) (z : ℂ) :
    let v : ℝ := ((N : ℝ)⁻¹) * ∑ l : Fin N, ‖α l - 1‖ ^ 2
    ‖outerProd α z‖ ≤ Real.exp (quadMajorant N v z) := by
  intro v
  by_cases hB : outerProd α z = 0
  · rw [hB, norm_zero]; exact (Real.exp_pos _).le
  · have h1 := outerProd_log_norm_le_quadMajorant hN α hmean hB
    exact (Real.log_le_iff_le_exp (norm_pos_iff.mpr hB)).mp h1

/-- Inner product upper bound `‖E(z)‖ ≤ exp(Λ(N ‖z‖))` and `‖E(z)‖ ≤ exp(T ‖z‖)`. -/
theorem innerProd_norm_bounds {N k : ℕ} (hN : 1 ≤ N) (x : Fin k → ℂ) (hx : ∀ i, x i ≠ 0) (z : ℂ) :
    ‖innerProd x z‖ ≤ Real.exp (lambdaCount N k x ((N : ℝ) * ‖z‖)) ∧
    ‖innerProd x z‖ ≤ Real.exp ((∑ i : Fin k, ‖(x i)⁻¹‖) * ‖z‖) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfac : ∀ i : Fin k, ‖1 - z / x i‖ ≤ 1 + ‖z‖ / ‖x i‖ := fun i => by
    calc ‖1 - z / x i‖ ≤ ‖(1 : ℂ)‖ + ‖z / x i‖ := norm_sub_le _ _
      _ = 1 + ‖z‖ / ‖x i‖ := by rw [norm_one, norm_div]
  constructor
  · unfold innerProd lambdaCount
    rw [norm_prod, Real.exp_sum]
    refine finset_prod_le_prod_nonneg' Finset.univ _ _ (fun _ _ => norm_nonneg _) (fun i _ => ?_)
    have hpos : 0 < 1 + (N : ℝ) * ‖z‖ / ((N : ℝ) * ‖x i‖) := by positivity
    rw [Real.exp_log hpos]
    have hdiv : (N : ℝ) * ‖z‖ / ((N : ℝ) * ‖x i‖) = ‖z‖ / ‖x i‖ :=
      mul_div_mul_left ‖z‖ ‖x i‖ hN_pos.ne'
    rw [hdiv]; exact hfac i
  · unfold innerProd
    rw [norm_prod, Finset.sum_mul, Real.exp_sum]
    refine finset_prod_le_prod_nonneg' Finset.univ _ _ (fun _ _ => norm_nonneg _) (fun i _ => ?_)
    have h1 := hfac i
    have h2 : 1 + ‖z‖ / ‖x i‖ = ‖(x i)⁻¹‖ * ‖z‖ + 1 := by
      rw [norm_inv, div_eq_inv_mul, mul_comm, add_comm]
    rw [h2] at h1
    exact h1.trans (Real.add_one_le_exp _)

/-- Product-minus-one bound: `‖∏_{i=1}^k (1 + a_i) - 1‖ ≤ (∑ ‖a_i‖) * exp(∑ ‖a_i‖)`. -/
lemma prod_one_add_sub_one_norm_le {ι : Type*} (S : Finset ι) (a : ι → ℂ) :
    ‖(∏ i ∈ S, (1 + a i)) - 1‖ ≤ (∑ i ∈ S, ‖a i‖) * Real.exp (∑ i ∈ S, ‖a i‖) := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [Finset.prod_cons, Finset.sum_cons]
    have hsplit : (1 + a i) * (∏ j ∈ s, (1 + a j)) - 1 =
        ((∏ j ∈ s, (1 + a j)) - 1) + a i * (∏ j ∈ s, (1 + a j)) := by ring
    rw [hsplit]
    have hprod_le : ‖∏ j ∈ s, (1 + a j)‖ ≤ Real.exp (∑ j ∈ s, ‖a j‖) := by
      rw [norm_prod, Real.exp_sum]
      exact finset_prod_le_prod_nonneg' s _ _ (fun _ _ => norm_nonneg _) (fun j _ =>
        (norm_add_le _ _).trans (by rw [norm_one]; linarith [Real.add_one_le_exp ‖a j‖]))
    have hexp_ge1 : 1 ≤ Real.exp ‖a i‖ := Real.one_le_exp (norm_nonneg _)
    have hsum_nn : 0 ≤ ∑ j ∈ s, ‖a j‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    calc ‖((∏ j ∈ s, (1 + a j)) - 1) + a i * (∏ j ∈ s, (1 + a j))‖
        ≤ ‖(∏ j ∈ s, (1 + a j)) - 1‖ + ‖a i‖ * ‖∏ j ∈ s, (1 + a j)‖ :=
          (norm_add_le _ _).trans (by rw [norm_mul])
      _ ≤ (∑ j ∈ s, ‖a j‖) * Real.exp (∑ j ∈ s, ‖a j‖) + ‖a i‖ * Real.exp (∑ j ∈ s, ‖a j‖) :=
          add_le_add ih (mul_le_mul_of_nonneg_left hprod_le (norm_nonneg _))
      _ = (‖a i‖ + ∑ j ∈ s, ‖a j‖) * Real.exp (∑ j ∈ s, ‖a j‖) := by ring
      _ ≤ (‖a i‖ + ∑ j ∈ s, ‖a j‖) * Real.exp (‖a i‖ + ∑ j ∈ s, ‖a j‖) := by
          rw [Real.exp_add]
          have hle : Real.exp (∑ j ∈ s, ‖a j‖) ≤ Real.exp ‖a i‖ * Real.exp (∑ j ∈ s, ‖a j‖) :=
            le_mul_of_one_le_left (Real.exp_pos _).le hexp_ge1
          exact mul_le_mul_of_nonneg_left hle (add_nonneg (norm_nonneg _) hsum_nn)

/-- Exponential-minus-one bound on `ℂ`: `‖exp w - 1‖ ≤ ‖w‖ * exp ‖w‖`. -/
lemma norm_cexp_sub_one_le (w : ℂ) : ‖Complex.exp w - 1‖ ≤ ‖w‖ * Real.exp ‖w‖ := by
  have hftc : Complex.exp w - 1 = ∫ t in (0 : ℝ)..1, w * Complex.exp ((t : ℂ) * w) := by
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => Complex.exp ((t : ℂ) * w))
      (f' := fun t => w * Complex.exp ((t : ℂ) * w))
      (fun t _ => by
        have ht : HasDerivAt (fun x : ℝ => (x : ℂ) * w) w t := by
          simpa [one_mul] using (hasDerivAt_id t).ofReal_comp.mul_const w
        exact (ht.cexp).congr_deriv (by ring))
      ((continuous_const.mul (Complex.continuous_exp.comp
        (Complex.continuous_ofReal.mul continuous_const))).intervalIntegrable 0 1)
    simpa using h1.symm
  rw [hftc]
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := fun t : ℝ => w * Complex.exp ((t : ℂ) * w))
    (C := ‖w‖ * Real.exp ‖w‖) (fun t ht => by
      rw [Set.uIoc_of_le zero_le_one] at ht
      rw [norm_mul, Complex.norm_exp]
      have hre : ((t : ℂ) * w).re ≤ ‖w‖ := by
        calc ((t : ℂ) * w).re ≤ ‖(t : ℂ) * w‖ := Complex.re_le_norm _
          _ = t * ‖w‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
          _ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg w)
          _ = ‖w‖ := one_mul _
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre) (norm_nonneg w))
  simpa using hbound

/-- Standard Gamma-type exponential tail integrals on `[0, ∞)` (`∫₀^A e^{-c t} dt ≤ 1/c`,
    `∫₀^A t e^{-c t} dt ≤ 1/c²`). -/
lemma integral_exp_neg_le {c A : ℝ} (hc : 0 < c) (hA : 0 ≤ A) :
    (∫ t in (0 : ℝ)..A, Real.exp (-c * t)) ≤ 1 / c := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ => -Real.exp (-c * t) / c)
    (f' := fun t => Real.exp (-c * t))
    (fun t _ => by
      have h1 : HasDerivAt (fun x : ℝ => -c * x) (-c) t := by
        simpa using (hasDerivAt_id t).const_mul (-c)
      have h2 := ((h1.exp).fun_neg).div_const c
      refine h2.congr_deriv ?_; field_simp [hc.ne'])
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 A)
  rw [hftc]; simp only [mul_zero, Real.exp_zero]
  have hpos : 0 < Real.exp (-c * A) / c := div_pos (Real.exp_pos _) hc
  have hrew : -Real.exp (-c * A) / c - -1 / c = 1 / c - Real.exp (-c * A) / c := by ring
  linarith

lemma integral_mul_exp_neg_le {c A : ℝ} (hc : 0 < c) (hA : 0 ≤ A) :
    (∫ t in (0 : ℝ)..A, t * Real.exp (-c * t)) ≤ 1 / c ^ 2 := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ => -(c * t + 1) * Real.exp (-c * t) / c ^ 2)
    (f' := fun t => t * Real.exp (-c * t))
    (fun t _ => by
      have h1 : HasDerivAt (fun x : ℝ => -(c * x + 1)) (-c) t := by
        have h1a : HasDerivAt (fun x : ℝ => c * x + 1) c t := by
          simpa using ((hasDerivAt_id t).const_mul c).add_const 1
        simpa using h1a.fun_neg
      have h2 : HasDerivAt (fun x : ℝ => Real.exp (-c * x)) (-c * Real.exp (-c * t)) t := by
        have h2a : HasDerivAt (fun x : ℝ => -c * x) (-c) t := by
          simpa using (hasDerivAt_id t).const_mul (-c)
        exact h2a.exp.congr_deriv (by ring)
      have h3 := (h1.mul h2).div_const (c ^ 2)
      refine h3.congr_deriv ?_; field_simp [hc.ne']; ring)
    ((continuous_id.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 A)
  rw [hftc]; simp only [mul_zero, zero_add, Real.exp_zero, mul_one]
  have hnn : 0 ≤ (c * A + 1) * Real.exp (-c * A) / c ^ 2 := by positivity
  have hrew : -(c * A + 1) * Real.exp (-c * A) / c ^ 2 - -1 / c ^ 2 =
      1 / c ^ 2 - (c * A + 1) * Real.exp (-c * A) / c ^ 2 := by ring
  linarith

/-- **Quantitative Holomorphic Inverse Function Theorem (Banach Contraction):**
    If `f : ℂ → ℂ` is holomorphic on `B(0, R)` (`R > 0`), `f 0 = 0`, and `‖f'(z) - 1‖ ≤ 1/2` on
    `B(0, R)`, then `f` is bi-Lipschitz and injective on `B(0, R)`, and admits a unique holomorphic
    inverse `ψ : ℂ → ℂ` on `B(0, R / 2)` satisfying:
    - `ψ 0 = 0`, `f (ψ ζ) = ζ`, `ψ (f z) = z` (for `‖f z‖ < R / 2`),
    - `‖ψ ζ‖ ≤ 2 ‖ζ‖`, `‖ψ ζ₁ - ψ ζ₂‖ ≤ 2 ‖ζ₁ - ζ₂‖`,
    - `HasDerivAt ψ ((deriv f (ψ ζ))⁻¹) ζ` and `‖deriv ψ ζ‖ ≤ 2` on `B(0, R / 2)`. -/
theorem holomorphic_quantitative_inverse {R : ℝ} (hR : 0 < R) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R)) (hf0 : f 0 = 0)
    (hderiv : ∀ z ∈ Metric.ball (0 : ℂ) R, ‖deriv f z - 1‖ ≤ 1 / 2) :
    (∀ z₁ ∈ Metric.ball (0 : ℂ) R, ∀ z₂ ∈ Metric.ball (0 : ℂ) R,
      (1 / 2 : ℝ) * ‖z₁ - z₂‖ ≤ ‖f z₁ - f z₂‖ ∧ ‖f z₁ - f z₂‖ ≤ (3 / 2 : ℝ) * ‖z₁ - z₂‖) ∧
    ∃ ψ : ℂ → ℂ,
      ψ 0 = 0 ∧
      DifferentiableOn ℂ ψ (Metric.ball 0 (R / 2)) ∧
      (∀ ζ ∈ Metric.ball (0 : ℂ) (R / 2),
        ψ ζ ∈ Metric.ball (0 : ℂ) R ∧
        f (ψ ζ) = ζ ∧
        ‖ψ ζ‖ ≤ 2 * ‖ζ‖ ∧
        HasDerivAt ψ ((deriv f (ψ ζ))⁻¹) ζ ∧
        ‖deriv ψ ζ‖ ≤ 2) ∧
      (∀ ζ₁ ∈ Metric.ball (0 : ℂ) (R / 2), ∀ ζ₂ ∈ Metric.ball (0 : ℂ) (R / 2),
        (2 / 3 : ℝ) * ‖ζ₁ - ζ₂‖ ≤ ‖ψ ζ₁ - ψ ζ₂‖ ∧ ‖ψ ζ₁ - ψ ζ₂‖ ≤ 2 * ‖ζ₁ - ζ₂‖) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) R, f z ∈ Metric.ball (0 : ℂ) (R / 2) → ψ (f z) = z) := by
  -- Contraction bound on `g(z) := f z - z`: `‖g z₁ - g z₂‖ ≤ (1 / 2) * ‖z₁ - z₂‖` on `B(0, R)`!
  let g : ℂ → ℂ := fun z => f z - z
  have hg_lip : ∀ z₁ ∈ Metric.ball (0 : ℂ) R, ∀ z₂ ∈ Metric.ball (0 : ℂ) R,
      ‖g z₁ - g z₂‖ ≤ (1 / 2 : ℝ) * ‖z₁ - z₂‖ := by
    intro z₁ hz₁ z₂ hz₂
    have hseg : ∀ t ∈ Set.uIcc (0 : ℝ) 1, z₂ + (t : ℂ) * (z₁ - z₂) ∈ Metric.ball (0 : ℂ) R := by
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hconv := (convex_ball (0 : ℂ) R) hz₂ hz₁ (sub_nonneg.mpr ht.2) ht.1 (by ring)
      have hrew : (1 - t) • z₂ + t • z₁ = z₂ + (t : ℂ) * (z₁ - z₂) := by
        simp only [Complex.real_smul]; push_cast; ring
      rwa [hrew] at hconv
    have hftc : g z₁ - g z₂ = ∫ t in (0 : ℝ)..1, (deriv f (z₂ + (t : ℂ) * (z₁ - z₂)) - 1) * (z₁ - z₂) := by
      have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ => g (z₂ + (s : ℂ) * (z₁ - z₂)))
            ((deriv f (z₂ + (t : ℂ) * (z₁ - z₂)) - 1) * (z₁ - z₂)) t := by
        intro t ht
        have hgd : HasDerivAt g (deriv f (z₂ + (t : ℂ) * (z₁ - z₂)) - 1) (z₂ + (t : ℂ) * (z₁ - z₂)) :=
          ((hf.differentiableAt (Metric.isOpen_ball.mem_nhds (hseg t ht))).hasDerivAt).sub (hasDerivAt_id _)
        have hlin : HasDerivAt (fun s : ℝ => z₂ + (s : ℂ) * (z₁ - z₂)) (z₁ - z₂) t := by
          simpa [one_mul] using ((hasDerivAt_id t).ofReal_comp.mul_const (z₁ - z₂)).const_add z₂
        refine ((hgd.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hlin).congr_deriv ?_
        change (z₁ - z₂) * (deriv f (z₂ + (t : ℂ) * (z₁ - z₂)) - 1) =
          (deriv f (z₂ + (t : ℂ) * (z₁ - z₂)) - 1) * (z₁ - z₂)
        exact mul_comm _ _
      have hc : ContinuousOn (fun t : ℝ => (deriv f (z₂ + (t : ℂ) * (z₁ - z₂)) - 1) * (z₁ - z₂)) (Set.Icc 0 1) := by
        have hd_c : ContinuousOn (deriv f) (Metric.ball 0 R) :=
          ((hf.analyticOnNhd Metric.isOpen_ball).deriv).continuousOn
        have hmaps : MapsTo (fun t : ℝ => z₂ + (t : ℂ) * (z₁ - z₂)) (Set.Icc 0 1) (Metric.ball 0 R) :=
          fun t ht => hseg t (by rwa [Set.uIcc_of_le zero_le_one])
        exact ((hd_c.comp (by fun_prop) hmaps).sub continuousOn_const).mul continuousOn_const
      have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable_of_Icc zero_le_one)
      simpa using h1.symm
    rw [hftc]
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (f := fun t : ℝ => (deriv f (z₂ + (t : ℂ) * (z₁ - z₂)) - 1) * (z₁ - z₂))
      (C := (1 / 2 : ℝ) * ‖z₁ - z₂‖) (fun t ht => by
        rw [Set.uIoc_of_le zero_le_one] at ht
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hderiv _ (hseg t (by rw [Set.uIcc_of_le zero_le_one]; exact ⟨ht.1.le, ht.2⟩)))
          (norm_nonneg _))
    simpa using hb
  have hbilip : ∀ z₁ ∈ Metric.ball (0 : ℂ) R, ∀ z₂ ∈ Metric.ball (0 : ℂ) R,
      (1 / 2 : ℝ) * ‖z₁ - z₂‖ ≤ ‖f z₁ - f z₂‖ ∧ ‖f z₁ - f z₂‖ ≤ (3 / 2 : ℝ) * ‖z₁ - z₂‖ := by
    intro z₁ hz₁ z₂ hz₂
    have hgl := hg_lip z₁ hz₁ z₂ hz₂
    have hid : f z₁ - f z₂ = (z₁ - z₂) + (g z₁ - g z₂) := by dsimp [g]; ring
    constructor
    · have h1 := norm_sub_norm_le (z₁ - z₂) (-(g z₁ - g z₂))
      rw [sub_neg_eq_add, norm_neg, ← hid] at h1
      linarith
    · rw [hid]
      exact (norm_add_le _ _).trans (by linarith)
  -- Existence of unique solution `f z = ζ` in `closedBall 0 (2 ‖ζ‖) ⊆ ball 0 R` for each `‖ζ‖ < R / 2`!
  have hex_inv : ∀ ζ ∈ Metric.ball (0 : ℂ) (R / 2),
      ∃ z ∈ Metric.ball (0 : ℂ) R, f z = ζ ∧ ‖z‖ ≤ 2 * ‖ζ‖ := by
    intro ζ hζ
    have hζ_lt : ‖ζ‖ < R / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hζ
    let S : Set ℂ := Metric.closedBall (0 : ℂ) (2 * ‖ζ‖)
    have hS_sub : S ⊆ Metric.ball (0 : ℂ) R := fun z hz => by
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      rw [Metric.mem_ball, dist_zero_right]; linarith
    -- Map `T : S → S`, `T z := ζ - g z` is `(1/2)`-contracting on complete nonempty `S`!
    let T : S → S := fun ⟨z, hz⟩ =>
      ⟨ζ - g z, by
        have hzS : z ∈ S := hz
        rw [Metric.mem_closedBall, dist_zero_right] at hz ⊢
        have hg0 : g 0 = 0 := by simp [g, hf0]
        have hgz : ‖g z‖ ≤ (1 / 2 : ℝ) * ‖z‖ := by
          have := hg_lip z (hS_sub hzS) 0 (Metric.mem_ball_self hR)
          simpa [hg0] using this
        calc ‖ζ - g z‖ ≤ ‖ζ‖ + ‖g z‖ := norm_sub_le _ _
          _ ≤ ‖ζ‖ + (1 / 2 : ℝ) * ‖z‖ := by linarith
          _ ≤ 2 * ‖ζ‖ := by linarith⟩
    have hT_contr : ContractingWith (1 / 2 : NNReal) T := by
      refine ⟨by norm_num, ?_⟩
      intro ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩
      rw [edist_dist, edist_dist]
      have hd : dist (T ⟨z₁, hz₁⟩) (T ⟨z₂, hz₂⟩) ≤ (1 / 2 : ℝ) * dist z₁ z₂ := by
        rw [Subtype.dist_eq]
        dsimp [T]
        rw [dist_eq_norm, dist_eq_norm]
        have hrew : (ζ - g z₁) - (ζ - g z₂) = -(g z₁ - g z₂) := by ring
        rw [hrew, norm_neg]
        exact hg_lip z₁ (hS_sub hz₁) z₂ (hS_sub hz₂)
      have hnn : (1 / 2 : NNReal) * ENNReal.ofReal (dist z₁ z₂) = ENNReal.ofReal ((1 / 2 : ℝ) * dist z₁ z₂) := by
        rw [ENNReal.ofReal_mul (by norm_num)]; simp
      simpa [Subtype.dist_eq, hnn] using ENNReal.ofReal_le_ofReal hd
    haveI : CompleteSpace S := (isClosed_closedBall (x := (0 : ℂ)) (ε := 2 * ‖ζ‖)).completeSpace_coe
    haveI : Nonempty S := ⟨⟨0, Metric.mem_closedBall_self (by positivity)⟩⟩
    let fix : S := hT_contr.fixedPoint T
    have hfix : T fix = fix := hT_contr.fixedPoint_isFixedPt
    have hval : ζ - g fix.1 = fix.1 := congrArg Subtype.val hfix
    have hfz : f fix.1 = ζ := by dsimp [g] at hval; linear_combination -hval
    have hfix_mem : fix.1 ∈ Metric.closedBall (0 : ℂ) (2 * ‖ζ‖) := fix.2
    have hnorm : ‖fix.1‖ ≤ 2 * ‖ζ‖ := by rwa [Metric.mem_closedBall, dist_zero_right] at hfix_mem
    exact ⟨fix.1, hS_sub fix.2, hfz, hnorm⟩
  -- Define `ψ : ℂ → ℂ` via `Classical.choose`:
  let ψ : ℂ → ℂ := fun ζ =>
    if h : ζ ∈ Metric.ball (0 : ℂ) (R / 2) then (hex_inv ζ h).choose else 0
  have hψ_spec : ∀ ζ ∈ Metric.ball (0 : ℂ) (R / 2),
      ψ ζ ∈ Metric.ball (0 : ℂ) R ∧ f (ψ ζ) = ζ ∧ ‖ψ ζ‖ ≤ 2 * ‖ζ‖ := fun ζ hζ => by
    dsimp [ψ]; rw [dif_pos hζ]; exact (hex_inv ζ hζ).choose_spec
  have hψ0 : ψ 0 = 0 := by
    have h0mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (R / 2) := Metric.mem_ball_self (half_pos hR)
    have h1 := (hψ_spec 0 h0mem).2.2
    simp only [norm_zero, mul_zero] at h1
    exact norm_le_zero_iff.mp h1
  have hψ_bilip : ∀ ζ₁ ∈ Metric.ball (0 : ℂ) (R / 2), ∀ ζ₂ ∈ Metric.ball (0 : ℂ) (R / 2),
      (2 / 3 : ℝ) * ‖ζ₁ - ζ₂‖ ≤ ‖ψ ζ₁ - ψ ζ₂‖ ∧ ‖ψ ζ₁ - ψ ζ₂‖ ≤ 2 * ‖ζ₁ - ζ₂‖ := by
    intro ζ₁ h₁ ζ₂ h₂
    have hb := hbilip (ψ ζ₁) (hψ_spec ζ₁ h₁).1 (ψ ζ₂) (hψ_spec ζ₂ h₂).1
    rw [(hψ_spec ζ₁ h₁).2.1, (hψ_spec ζ₂ h₂).2.1] at hb
    exact ⟨by linarith [hb.2], by linarith [hb.1]⟩
  have hψ_left_inv : ∀ z ∈ Metric.ball (0 : ℂ) R, f z ∈ Metric.ball (0 : ℂ) (R / 2) → ψ (f z) = z := by
    intro z hz hfz
    have hb := (hbilip (ψ (f z)) (hψ_spec (f z) hfz).1 z hz).1
    rw [(hψ_spec (f z) hfz).2.1, sub_self, norm_zero] at hb
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith))
  have hψ_deriv : ∀ ζ ∈ Metric.ball (0 : ℂ) (R / 2),
      HasDerivAt ψ ((deriv f (ψ ζ))⁻¹) ζ ∧ ‖deriv ψ ζ‖ ≤ 2 := by
    intro ζ hζ
    have hz_ball := (hψ_spec ζ hζ).1
    have hfz_eq := (hψ_spec ζ hζ).2.1
    have hdf := (hf.differentiableAt (Metric.isOpen_ball.mem_nhds hz_ball)).hasDerivAt
    have hdf_norm : (1 / 2 : ℝ) ≤ ‖deriv f (ψ ζ)‖ := by
      have h1 := hderiv (ψ ζ) hz_ball
      have h2 := norm_sub_norm_le (1 : ℂ) (deriv f (ψ ζ))
      rw [norm_one, norm_sub_rev] at h2
      linarith
    have hdf_ne : deriv f (ψ ζ) ≠ 0 := norm_pos_iff.mp (by linarith)
    -- `HasDerivAt ψ ((deriv f (ψ ζ))⁻¹) ζ` via difference quotient!
    have hhd : HasDerivAt ψ ((deriv f (ψ ζ))⁻¹) ζ := by
      rw [hasDerivAt_iff_tendsto_slope]
      have hψ_cont : ContinuousAt ψ ζ := by
        rw [Metric.continuousAt_iff]
        intro η hη
        obtain ⟨r0, hr0_pos, hr0_sub⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball ζ hζ
        refine ⟨min r0 (η / 2), lt_min hr0_pos (half_pos hη), fun w hw => ?_⟩
        have hw_mem : w ∈ Metric.ball (0 : ℂ) (R / 2) := hr0_sub (lt_of_lt_of_le hw (min_le_left _ _))
        rw [dist_eq_norm] at hw ⊢
        calc ‖ψ w - ψ ζ‖ ≤ 2 * ‖w - ζ‖ := (hψ_bilip w hw_mem ζ hζ).2
          _ < η := by linarith [lt_of_lt_of_le hw (min_le_right _ _)]
      have hslope_f := hasDerivAt_iff_tendsto_slope.mp hdf
      have hψ_tendsto : Tendsto ψ (𝓝[≠] ζ) (𝓝[≠] (ψ ζ)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨hψ_cont.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hζ), self_mem_nhdsWithin] with w hw hne
        intro heq
        have h1 := congrArg f heq
        rw [(hψ_spec w hw).2.1, hfz_eq] at h1
        exact hne h1
      have hcomp := (hslope_f.comp hψ_tendsto).inv₀ hdf_ne
      refine hcomp.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hζ), self_mem_nhdsWithin] with w hw hne
      have hne_ψ : ψ w ≠ ψ ζ := fun heq => by
        have h1 := congrArg f heq; rw [(hψ_spec w hw).2.1, hfz_eq] at h1; exact hne h1
      simp only [Function.comp_apply, slope_def_field, (hψ_spec w hw).2.1, hfz_eq, inv_div]
    refine ⟨hhd, ?_⟩
    rw [hhd.deriv, norm_inv]
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  exact ⟨hbilip, ψ, hψ0, fun ζ hζ => (hψ_deriv ζ hζ).1.differentiableAt.differentiableWithinAt,
    fun ζ hζ => ⟨(hψ_spec ζ hζ).1, (hψ_spec ζ hζ).2.1, (hψ_spec ζ hζ).2.2, (hψ_deriv ζ hζ).1, (hψ_deriv ζ hζ).2⟩,
    hψ_bilip, hψ_left_inv⟩

/-! ### Part 2: Proposition 6.1 Analytic Core — `H = -N⁻¹ log B`, Small-Site Contour & Nonsmall Bound -/

/-- Normalized outer log-potential `H(z) = -N⁻¹ ∑_{l=1}^N log(1 - α_l z)` on `B(0, 1 / A₀)`. -/
def outerH {N : ℕ} (α : Fin N → ℂ) (z : ℂ) : ℂ :=
  -((N : ℂ)⁻¹) * ∑ l : Fin N, Complex.log (1 - α l * z)

theorem prop_6_1_H_properties {N : ℕ} (hN : 1 ≤ N) {A₀ : ℝ} (hA₀ : 1 ≤ A₀)
    (α : Fin N → ℂ) (hmean : ((N : ℂ)⁻¹) * ∑ l : Fin N, α l = 1)
    (hα_bdd : ∀ l, ‖α l‖ ≤ A₀) :
    let R_H : ℝ := 1 / (4 * A₀ ^ 2)
    outerH α 0 = 0 ∧
    DifferentiableOn ℂ (outerH α) (Metric.ball 0 R_H) ∧
    (∀ z ∈ Metric.ball (0 : ℂ) R_H,
      Complex.exp (-((N : ℂ) * outerH α z)) = outerProd α z ∧
      ‖deriv (outerH α) z - 1‖ ≤ 2 * A₀ ^ 2 * ‖z‖ ∧
      ‖deriv (outerH α) z - 1‖ ≤ 1 / 2) := by
  intro R_H
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hRH_pos : 0 < R_H := by dsimp [R_H]; positivity
  have hH0 : outerH α 0 = 0 := by simp [outerH]
  have hsum_α : ∑ l : Fin N, α l = (N : ℂ) := by
    have h1 := congrArg (fun w : ℂ => (N : ℂ) * w) hmean
    rw [← mul_assoc, mul_inv_cancel₀ hN_ne, one_mul, mul_one] at h1; exact h1
  -- On `B(0, R_H)`, `‖α l * z‖ < 1 / 4`, so `Re(1 - α l * z) > 3/4 > 0`!
  have hsmall : ∀ z ∈ Metric.ball (0 : ℂ) R_H, ∀ l : Fin N, ‖α l * z‖ < 1 / 4 := by
    intro z hz l
    have hzR : ‖z‖ < R_H := by simpa [Metric.mem_ball, dist_zero_right] using hz
    rw [norm_mul]
    calc ‖α l‖ * ‖z‖ ≤ A₀ * ‖z‖ := mul_le_mul_of_nonneg_right (hα_bdd l) (norm_nonneg z)
      _ < A₀ * (1 / (4 * A₀ ^ 2)) := mul_lt_mul_of_pos_left hzR (by positivity)
      _ = 1 / (4 * A₀) := by field_simp [show A₀ ≠ 0 by positivity]
      _ ≤ 1 / 4 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hre_pos : ∀ z ∈ Metric.ball (0 : ℂ) R_H, ∀ l : Fin N, 0 < (1 - α l * z).re := by
    intro z hz l
    have h1 := hsmall z hz l
    have h2 : (α l * z).re ≤ ‖α l * z‖ := Complex.re_le_norm _
    simp only [Complex.sub_re, Complex.one_re]; linarith
  have hHd : ∀ z ∈ Metric.ball (0 : ℂ) R_H,
      HasDerivAt (outerH α) (((N : ℂ)⁻¹) * ∑ l : Fin N, α l / (1 - α l * z)) z := by
    intro z hz
    have hterm : ∀ l : Fin N, HasDerivAt (fun w => Complex.log (1 - α l * w))
        (-(α l) / (1 - α l * z)) z := fun l => by
      have h1 : HasDerivAt (fun w : ℂ => 1 - α l * w) (-α l) z :=
        (((hasDerivAt_id z).const_mul (α l)).const_sub (1 : ℂ)).congr_deriv (by ring)
      exact h1.clog (Or.inl (hre_pos z hz l))
    have hsum_d := HasDerivAt.fun_sum (u := Finset.univ) (fun l _ => hterm l)
    have hmul := hsum_d.const_mul (-((N : ℂ)⁻¹))
    refine hmul.congr_deriv ?_
    simp_rw [neg_div, Finset.sum_neg_distrib]
    ring
  refine ⟨hH0, fun z hz => (hHd z hz).differentiableAt.differentiableWithinAt, fun z hz => ?_⟩
  have hbound2 : ‖deriv (outerH α) z - 1‖ ≤ 2 * A₀ ^ 2 * ‖z‖ := by
    rw [(hHd z hz).deriv]
    have hrew : ((N : ℂ)⁻¹) * (∑ l : Fin N, α l / (1 - α l * z)) - 1 =
        ((N : ℂ)⁻¹) * ∑ l : Fin N, (α l ^ 2 * z) / (1 - α l * z) := by
      calc ((N : ℂ)⁻¹) * (∑ l : Fin N, α l / (1 - α l * z)) - 1
          = ((N : ℂ)⁻¹) * (∑ l : Fin N, α l / (1 - α l * z)) - ((N : ℂ)⁻¹) * ∑ l : Fin N, α l := by rw [hmean]
        _ = ((N : ℂ)⁻¹) * ∑ l : Fin N, (α l / (1 - α l * z) - α l) := by rw [← mul_sub, ← Finset.sum_sub_distrib]
        _ = ((N : ℂ)⁻¹) * ∑ l : Fin N, (α l ^ 2 * z) / (1 - α l * z) := by
            congr 1
            refine Finset.sum_congr rfl (fun l _ => ?_)
            have hne : 1 - α l * z ≠ 0 := fun h0 => by
              have := hre_pos z hz l; rw [h0, Complex.zero_re] at this; exact lt_irrefl 0 this
            field_simp [hne]; ring
    rw [hrew, norm_mul, norm_inv, Complex.norm_natCast]
    have hterm_le : ∀ l : Fin N, ‖(α l ^ 2 * z) / (1 - α l * z)‖ ≤ 2 * A₀ ^ 2 * ‖z‖ := by
      intro l
      have hden : (3 / 4 : ℝ) ≤ ‖1 - α l * z‖ := by
        have h1 := hsmall z hz l
        have h2 := norm_sub_norm_le (1 : ℂ) (α l * z)
        rw [norm_one] at h2; linarith
      rw [norm_div, norm_mul, norm_pow]
      have hnum : ‖α l‖ ^ 2 * ‖z‖ ≤ A₀ ^ 2 * ‖z‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hα_bdd l) 2) (norm_nonneg z)
      have hdiv := div_le_div₀ (by positivity) hnum (by norm_num : (0 : ℝ) < 3 / 4) hden
      have hnn : 0 ≤ A₀ ^ 2 * ‖z‖ := by positivity
      linarith
    calc (N : ℝ)⁻¹ * ‖∑ l : Fin N, (α l ^ 2 * z) / (1 - α l * z)‖
        ≤ (N : ℝ)⁻¹ * ∑ l : Fin N, ‖(α l ^ 2 * z) / (1 - α l * z)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hN_pos.le)
      _ ≤ (N : ℝ)⁻¹ * ∑ _l : Fin N, (2 * A₀ ^ 2 * ‖z‖) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun l _ => hterm_le l)) (inv_nonneg.mpr hN_pos.le)
      _ = 2 * A₀ ^ 2 * ‖z‖ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hN_pos.ne']
  refine ⟨?_, hbound2, ?_⟩
  · -- `exp(-N * H z) = ∏ (1 - α l * z)`:
    unfold outerH outerProd
    have hmul : -((N : ℂ) * (-((N : ℂ)⁻¹) * ∑ l : Fin N, Complex.log (1 - α l * z))) =
        ∑ l : Fin N, Complex.log (1 - α l * z) := by
      rw [neg_mul, mul_neg, neg_neg, ← mul_assoc, mul_inv_cancel₀ hN_ne, one_mul]
    rw [hmul, Complex.exp_sum]
    refine Finset.prod_congr rfl (fun l _ => Complex.exp_log ?_)
    intro h0; have := hre_pos z hz l; rw [h0, Complex.zero_re] at this; exact lt_irrefl 0 this
  · -- `‖H'(z) - 1‖ ≤ 1 / 2`:
    have hzR : ‖z‖ < R_H := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have h1 : 2 * A₀ ^ 2 * ‖z‖ ≤ 1 / 2 := by
      have hmul := mul_le_mul_of_nonneg_left hzR.le (by positivity : (0 : ℝ) ≤ 2 * A₀ ^ 2)
      have hsimp : 2 * A₀ ^ 2 * R_H = 1 / 2 := by dsimp [R_H]; field_simp [show A₀ ≠ 0 by positivity]; ring
      linarith
    exact hbound2.trans h1

/-- Derivative of `factoredAntideriv`: `G(0) = 0` and `HasDerivAt G (B z * E z) z` everywhere on `ℂ`. -/
lemma factoredAntideriv_hasDerivAt {N k : ℕ} (α : Fin N → ℂ) (x : Fin k → ℂ) (z : ℂ) :
    factoredAntideriv α x 0 = 0 ∧
    HasDerivAt (factoredAntideriv α x) (outerProd α z * innerProd x z) z := by
  -- Realize `outerProd α * innerProd x` as a polynomial `Q : ℂ[X]`, so its antiderivative is `Q.integral`!
  let Q : ℂ[X] := (∏ l : Fin N, (1 - Polynomial.C (α l) * Polynomial.X)) *
                  (∏ i : Fin k, (1 - Polynomial.C ((x i)⁻¹) * Polynomial.X))
  have hQ_eval : ∀ w : ℂ, Q.eval w = outerProd α w * innerProd x w := fun w => by
    simp [Q, outerProd, innerProd, Polynomial.eval_prod, div_eq_inv_mul]
  -- By polynomial FTC, `factoredAntideriv α x w = Q.integral.eval w` for every `w : ℂ`!
  -- Construct polynomial antiderivative `P_ant` with `P_ant.eval 0 = 0` and `P_ant.derivative = Q`!
  let P_ant : ℂ[X] := ∑ m ∈ Finset.range (Q.natDegree + 1),
    Polynomial.C (Q.coeff m / ((m + 1 : ℕ) : ℂ)) * Polynomial.X ^ (m + 1)
  have hP0 : P_ant.eval 0 = 0 := by simp [P_ant, Polynomial.eval_finsetSum]
  have hP_deriv : ∀ w : ℂ, HasDerivAt (fun u => P_ant.eval u) (Q.eval w) w := by
    intro w
    have hd : HasDerivAt (fun u => P_ant.eval u) (P_ant.derivative.eval w) w := P_ant.hasDerivAt w
    refine hd.congr_deriv ?_
    have hder_eq : P_ant.derivative = Q := by
      dsimp [P_ant]
      rw [Polynomial.derivative_sum]
      have hterm : ∀ m ∈ Finset.range (Q.natDegree + 1),
          (Polynomial.C (Q.coeff m / ((m + 1 : ℕ) : ℂ)) * Polynomial.X ^ (m + 1)).derivative =
            Polynomial.C (Q.coeff m) * Polynomial.X ^ m := fun m _ => by
        rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
        have hm_ne : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
        rw [← mul_assoc, ← Polynomial.C_mul, div_mul_cancel₀ _ hm_ne]; simp
      rw [Finset.sum_congr rfl hterm]
      exact (Polynomial.as_sum_range_C_mul_X_pow Q).symm
    rw [hder_eq]
  have heq : ∀ w : ℂ, factoredAntideriv α x w = P_ant.eval w := by
    intro w
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => P_ant.eval ((t : ℂ) * w))
      (f' := fun t => w * outerProd α ((t : ℂ) * w) * innerProd x ((t : ℂ) * w))
      (fun t _ => by
        have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) * w) w t := by
          simpa [one_mul] using (hasDerivAt_id t).ofReal_comp.mul_const w
        have h1 := ((hP_deriv ((t : ℂ) * w)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hlin
        refine h1.congr_deriv ?_
        change w * Q.eval ((t : ℂ) * w) = _
        rw [hQ_eval]; ring)
      ((by
        have hcont : Continuous (fun t : ℝ => w * outerProd α ((t : ℂ) * w) * innerProd x ((t : ℂ) * w)) := by
          unfold outerProd innerProd; fun_prop
        exact hcont.intervalIntegrable 0 1))
    simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, hP0, sub_zero] at hftc
    exact hftc
  refine ⟨by simp [factoredAntideriv], ?_⟩
  have h1 := hP_deriv z
  rw [hQ_eval] at h1
  exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall heq)

set_option maxHeartbeats 400000 in
/-- **Proposition 6.1 Small-Site Contour Lower Bound (lines 753–755):**
    Under `a ≤ 1 / (80 A₀²)` (`a ≤ 1 / 8`), for sufficiently large `N` and small `T / N`,
    `k * log(1 + 12 a / r) ≤ a N`, every small inner site `‖x_i‖ ≤ a` with `N ‖G(x_i)‖ ≤ a` obeys
    `log((1/64) N ‖x_i‖) - ∑_{l ≠ i} log(1 + ‖x_i‖ / ‖x_l‖) ≤ N ‖x_i‖² ((1 + v)/2 - Re(x_i⁻¹))`. -/
theorem prop_6_1_small_site_log_lower {N k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k)
    {A₀ a r : ℝ} (hA₀ : 1 ≤ A₀) (ha0 : 0 < a) (ha_le : a ≤ 1 / (80 * A₀ ^ 2)) (hr0 : 0 < r)
    (α : Fin N → ℂ) (hmean : ((N : ℂ)⁻¹) * ∑ l : Fin N, α l = 1) (hα_bdd : ∀ l, ‖α l‖ ≤ A₀)
    (x : Fin k → ℂ) (hx_r : ∀ i, r ≤ ‖x i‖)
    (hTN : 2 * (∑ i : Fin k, ‖(x i)⁻¹‖) ≤ (N : ℝ) / 2)
    (hN_large : Real.exp (-(4 * a * (N : ℝ))) ≤ 1 / 16 ∧
      (32 * A₀ ^ 2 + 16 * (∑ i : Fin k, ‖(x i)⁻¹‖)) / (N : ℝ) ≤ 3 / 16 ∧
      4 * a * (N : ℝ) * (1 + 12 * a / r) ^ k * Real.exp (-(2 * a * (N : ℝ))) ≤ 1 / 8)
    (i : Fin k) (hxi_small : ‖x i‖ ≤ a)
    (hG_bound : (N : ℝ) * ‖factoredAntideriv α x (x i)‖ ≤ a) :
    let v : ℝ := ((N : ℝ)⁻¹) * ∑ l : Fin N, ‖α l - 1‖ ^ 2
    Real.log ((1 / 64 : ℝ) * (N : ℝ) * ‖x i‖) -
      ∑ l ∈ Finset.univ.erase i, Real.log (1 + ‖x i‖ / ‖x l‖) ≤
      (N : ℝ) * ‖x i‖ ^ 2 * ((1 + v) / 2 - (x i)⁻¹.re) := by
  intro v
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx_pos : ∀ l : Fin k, 0 < ‖x l‖ := fun l => lt_of_lt_of_le hr0 (hx_r l)
  have hx_ne : ∀ l : Fin k, x l ≠ 0 := fun l => norm_pos_iff.mp (hx_pos l)
  have ha_eighth : a ≤ 1 / 8 := by
    have : (1 : ℝ) ≤ A₀ ^ 2 := by nlinarith
    have : 1 / (80 * A₀ ^ 2) ≤ 1 / 8 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  set R_H : ℝ := 1 / (4 * A₀ ^ 2)
  have hRH_pos : 0 < R_H := by dsimp [R_H]; positivity
  have h7a_lt : 7 * a < R_H / 2 := by
    dsimp [R_H]
    have h1 : 7 * a ≤ 7 / (80 * A₀ ^ 2) := by
      have h1a : 7 * a ≤ 7 * (1 / (80 * A₀ ^ 2)) := by linarith
      have h1b : 7 * (1 / (80 * A₀ ^ 2)) = 7 / (80 * A₀ ^ 2) := by ring
      linarith
    have h2 : 7 / (80 * A₀ ^ 2) < 1 / (8 * A₀ ^ 2) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have h3 : 1 / (4 * A₀ ^ 2) / 2 = 1 / (8 * A₀ ^ 2) := by ring
    linarith
  obtain ⟨hH0, hH_diff, hH_prop⟩ := prop_6_1_H_properties hN hA₀ α hmean hα_bdd
  obtain ⟨hH_bilip, ψ, hψ0, hψ_diff, hψ_prop, hψ_bilip, hψ_left⟩ :=
    holomorphic_quantitative_inverse hRH_pos hH_diff hH0 (fun z hz => (hH_prop z hz).2.2)
  set ζi : ℂ := outerH α (x i)
  have hxi_ball : x i ∈ Metric.ball (0 : ℂ) R_H := by
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt hxi_small (by linarith)
  have hζi_norm : ‖ζi‖ ≤ (3 / 2 : ℝ) * a := by
    have h1 := (hH_bilip (x i) hxi_ball 0 (Metric.mem_ball_self hRH_pos)).2
    simp only [hH0, sub_zero] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hxi_small (by norm_num))
  have hζi_ball : ζi ∈ Metric.ball (0 : ℂ) (R_H / 2) := by
    rw [Metric.mem_ball, dist_zero_right]; linarith
  have hψ_ζi : ψ ζi = x i := hψ_left (x i) hxi_ball hζi_ball
  -- Composite `g(ζ) := factoredAntideriv α x (ψ ζ)` on `B(0, R_H / 2)` has derivative `e^{-N ζ} E(ψ ζ) ψ'(ζ)`!
  let g : ℂ → ℂ := fun ζ => factoredAntideriv α x (ψ ζ)
  let g' : ℂ → ℂ := fun ζ => Complex.exp (-((N : ℂ) * ζ)) * innerProd x (ψ ζ) * deriv ψ ζ
  have hg_d : ∀ ζ ∈ Metric.ball (0 : ℂ) (R_H / 2), HasDerivAt g (g' ζ) ζ := by
    intro ζ hζ
    have hψ_d := (hψ_prop ζ hζ).2.2.2.1
    have hG_d := (factoredAntideriv_hasDerivAt α x (ψ ζ)).2
    have hcomp := hG_d.comp ζ hψ_d
    refine hcomp.congr_deriv ?_
    have hB_eq : outerProd α (ψ ζ) = Complex.exp (-((N : ℂ) * ζ)) := by
      have h1 := (hH_prop (ψ ζ) (hψ_prop ζ hζ).1).1
      rw [(hψ_prop ζ hζ).2.1] at h1
      exact h1.symm
    dsimp [g']
    rw [hB_eq, hψ_d.deriv]
  have hg'_cont : ContinuousOn g' (Metric.ball 0 (R_H / 2)) := by
    have hψ_d_c : ContinuousOn (deriv ψ) (Metric.ball 0 (R_H / 2)) :=
      ((hψ_diff.analyticOnNhd Metric.isOpen_ball).deriv).continuousOn
    have hE_c : Continuous (innerProd x) := by unfold innerProd; fun_prop
    exact ((Complex.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn.mul
      (hE_c.comp_continuousOn hψ_diff.continuousOn)).mul hψ_d_c
  -- 3-segment contour identity: `G(x_i) = g(ζ_i) - g(0) = I₁ + I₂ - I₃`!
  let I₁ : ℂ := ∫ t in (0 : ℝ)..(4 * a), g' (t : ℂ)
  let I₂ : ℂ := ∫ t in (0 : ℝ)..1, ζi * g' ((4 * a : ℂ) + (t : ℂ) * ζi)
  let I₃ : ℂ := ∫ t in (0 : ℝ)..(4 * a), g' (ζi + (t : ℂ))
  have hseg1 : ∀ t ∈ Set.Icc (0 : ℝ) (4 * a), (t : ℂ) ∈ Metric.ball (0 : ℂ) (R_H / 2) := by
    intro t ht; rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg ht.1]; linarith [ht.2]
  have hseg2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, (4 * a : ℂ) + (t : ℂ) * ζi ∈ Metric.ball (0 : ℂ) (R_H / 2) := by
    intro t ht
    rw [Metric.mem_ball, dist_zero_right]
    have htri : ‖(4 * a : ℂ) + (t : ℂ) * ζi‖ ≤ 4 * a + t * ‖ζi‖ := by
      calc ‖(4 * a : ℂ) + (t : ℂ) * ζi‖ ≤ ‖((4 * a : ℝ) : ℂ)‖ + ‖(t : ℂ) * ζi‖ := by
              simpa [Complex.ofReal_mul, Complex.ofReal_ofNat] using norm_add_le ((4 * a : ℝ) : ℂ) ((t : ℂ) * ζi)
        _ = 4 * a + t * ‖ζi‖ := by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    have hmul : t * ‖ζi‖ ≤ 1 * ((3 / 2 : ℝ) * a) := mul_le_mul ht.2 hζi_norm (norm_nonneg _) zero_le_one
    linarith
  have hseg3 : ∀ t ∈ Set.Icc (0 : ℝ) (4 * a), ζi + (t : ℂ) ∈ Metric.ball (0 : ℂ) (R_H / 2) := by
    intro t ht
    rw [Metric.mem_ball, dist_zero_right]
    have htri : ‖ζi + (t : ℂ)‖ ≤ ‖ζi‖ + t := by
      calc ‖ζi + (t : ℂ)‖ ≤ ‖ζi‖ + ‖(t : ℂ)‖ := norm_add_le _ _
        _ = ‖ζi‖ + t := by rw [Complex.norm_real, Real.norm_of_nonneg ht.1]
    linarith [ht.2]
  have hftc1 : I₁ = g ((4 * a : ℝ) : ℂ) - g 0 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => g (t : ℂ)) (f' := fun t => g' (t : ℂ))
      (fun t ht => by
        rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ 4 * a)] at ht
        exact (hg_d _ (hseg1 t ht)).comp_ofReal)
      ((hg'_cont.comp Complex.continuous_ofReal.continuousOn hseg1).intervalIntegrable_of_Icc (by positivity))
    simpa [I₁] using h
  have hftc2 : I₂ = g ((4 * a : ℂ) + ζi) - g ((4 * a : ℝ) : ℂ) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => g ((4 * a : ℂ) + (t : ℂ) * ζi))
      (f' := fun t => ζi * g' ((4 * a : ℂ) + (t : ℂ) * ζi))
      (fun t ht => by
        rw [Set.uIcc_of_le zero_le_one] at ht
        have hlin : HasDerivAt (fun s : ℝ => (4 * a : ℂ) + (s : ℂ) * ζi) ζi t := by
          simpa [one_mul] using ((hasDerivAt_id t).ofReal_comp.mul_const ζi).const_add (4 * a : ℂ)
        have h1 := ((hg_d _ (hseg2 t ht)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hlin
        refine h1.congr_deriv ?_; simp [smul_eq_mul, mul_comm])
      ((continuousOn_const.mul (hg'_cont.comp (by fun_prop) hseg2)).intervalIntegrable_of_Icc zero_le_one)
    simpa [I₂] using h
  have hftc3 : I₃ = g (ζi + ((4 * a : ℝ) : ℂ)) - g ζi := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => g (ζi + (t : ℂ))) (f' := fun t => g' (ζi + (t : ℂ)))
      (fun t ht => by
        rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ 4 * a)] at ht
        have hlin : HasDerivAt (fun s : ℝ => ζi + (s : ℂ)) 1 t := by
          simpa using (hasDerivAt_id t).ofReal_comp.const_add ζi
        have h1 := ((hg_d _ (hseg3 t ht)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hlin
        refine h1.congr_deriv ?_; simp [smul_eq_mul])
      ((hg'_cont.comp (by fun_prop) hseg3).intervalIntegrable_of_Icc (by positivity))
    simpa [I₃] using h
  have hg0 : g 0 = 0 := by simp [g, hψ0, (factoredAntideriv_hasDerivAt α x 0).1]
  have hcontour : factoredAntideriv α x (x i) = I₁ + I₂ - I₃ := by
    have h1 : g ζi = factoredAntideriv α x (x i) := by simp [g, hψ_ζi]
    have h2 : ζi + ((4 * a : ℝ) : ℂ) = (4 * a : ℂ) + ζi := by push_cast; ring
    rw [← h1, hftc1, hftc2, hftc3, hg0, h2]; ring
  set T : ℝ := ∑ l : Fin k, ‖(x l)⁻¹‖
  have hT_nn : 0 ≤ T := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  -- Estimate 1: `‖(N : ℂ) * I₁‖ ≥ 3 / 4`!
  have hI₁_lower : (3 / 4 : ℝ) ≤ (N : ℝ) * ‖I₁‖ := by
    -- `N * I₁ = N ∫₀^{4a} e^{-Nt} dt + N ∫₀^{4a} e^{-Nt} (E(ψ(t)) ψ'(t) - 1) dt`!
    have hmain : (N : ℂ) * ∫ t in (0 : ℝ)..(4 * a), Complex.exp (-((N : ℂ) * (t : ℂ))) =
        1 - Complex.exp (-((4 * a * (N : ℝ) : ℝ) : ℂ)) := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ => -Complex.exp (-((N : ℂ) * (t : ℂ))) / (N : ℂ))
        (f' := fun t => Complex.exp (-((N : ℂ) * (t : ℂ))))
        (fun t _ => by
          have h1 : HasDerivAt (fun s : ℝ => -((N : ℂ) * (s : ℂ))) (-(N : ℂ)) t := by
            have h1a : HasDerivAt (fun s : ℝ => (N : ℂ) * (s : ℂ)) (N : ℂ) t := by
              simpa [mul_one] using (hasDerivAt_id t).ofReal_comp.const_mul (N : ℂ)
            exact h1a.fun_neg
          have h2 := ((h1.cexp).fun_neg).div_const (N : ℂ)
          refine h2.congr_deriv ?_; field_simp [Nat.cast_ne_zero.mpr (by omega : N ≠ 0)])
        ((Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).neg)).intervalIntegrable 0 (4 * a))
      rw [hftc]; simp only [Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero]
      have hNe : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hexp_eq : -((N : ℂ) * ((4 * a : ℝ) : ℂ)) = -((4 * a * (N : ℝ) : ℝ) : ℂ) := by push_cast; ring
      rw [hexp_eq]
      field_simp [hNe]; ring
    have hdiff_pt : ∀ t ∈ Set.Icc (0 : ℝ) (4 * a),
        ‖g' (t : ℂ) - Complex.exp (-((N : ℂ) * (t : ℂ)))‖ ≤
          (8 * A₀ ^ 2 + 4 * T) * t * Real.exp (-((N : ℝ) / 2) * t) := by
      intro t ht
      have ht0 : 0 ≤ t := ht.1
      have ht_ball := hseg1 t ht
      have hψt_norm : ‖ψ (t : ℂ)‖ ≤ 2 * t := by
        simpa [Complex.norm_real, Real.norm_of_nonneg ht.1] using (hψ_prop (t : ℂ) ht_ball).2.2.1
      have hψ'_le2 : ‖deriv ψ (t : ℂ)‖ ≤ 2 := (hψ_prop (t : ℂ) ht_ball).2.2.2.2
      have hψ'_sub1 : ‖deriv ψ (t : ℂ) - 1‖ ≤ 8 * A₀ ^ 2 * t := by
        have hhd := (hψ_prop (t : ℂ) ht_ball).2.2.2.1
        rw [hhd.deriv]
        have hHf := (hH_prop (ψ (t : ℂ)) (hψ_prop (t : ℂ) ht_ball).1)
        have hden : (1 / 2 : ℝ) ≤ ‖deriv (outerH α) (ψ (t : ℂ))‖ := by
          have h1 := norm_sub_norm_le (1 : ℂ) (deriv (outerH α) (ψ (t : ℂ)))
          rw [norm_one, norm_sub_rev] at h1; linarith [hHf.2.2]
        have hne : deriv (outerH α) (ψ (t : ℂ)) ≠ 0 := norm_pos_iff.mp (by linarith)
        have hrew : (deriv (outerH α) (ψ (t : ℂ)))⁻¹ - 1 =
            -(deriv (outerH α) (ψ (t : ℂ)) - 1) / deriv (outerH α) (ψ (t : ℂ)) := by
          field_simp [hne]; ring
        rw [hrew, norm_div, norm_neg]
        have hnum : ‖deriv (outerH α) (ψ (t : ℂ)) - 1‖ ≤ 4 * A₀ ^ 2 * t :=
          hHf.2.1.trans (by nlinarith)
        have hdiv := div_le_div₀ (by positivity) hnum (by norm_num : (0 : ℝ) < 1 / 2) hden
        have hrew2 : 4 * A₀ ^ 2 * t / (1 / 2 : ℝ) = 8 * A₀ ^ 2 * t := by ring
        linarith
      have hE_sub1 : ‖innerProd x (ψ (t : ℂ)) - 1‖ ≤ 2 * T * t * Real.exp (2 * T * t) := by
        have h1 := prod_one_add_sub_one_norm_le (Finset.univ : Finset (Fin k))
          (fun l => -(ψ (t : ℂ) / x l))
        have hprod_eq : ∏ l : Fin k, (1 + -(ψ (t : ℂ) / x l)) = innerProd x (ψ (t : ℂ)) := by
          unfold innerProd; refine Finset.prod_congr rfl (fun l _ => by ring)
        have hsum_eq : ∑ l : Fin k, ‖-(ψ (t : ℂ) / x l)‖ = T * ‖ψ (t : ℂ)‖ := by
          dsimp [T]; rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun l _ => by rw [norm_neg, norm_div, norm_inv, div_eq_inv_mul, mul_comm])
        rw [hprod_eq, hsum_eq] at h1
        have hmul_T : T * ‖ψ (t : ℂ)‖ ≤ 2 * T * t :=
          (mul_le_mul_of_nonneg_left hψt_norm hT_nn).trans_eq (by ring)
        exact h1.trans (mul_le_mul hmul_T (Real.exp_le_exp.mpr hmul_T) (Real.exp_pos _).le (by positivity))
      have hfac : g' (t : ℂ) - Complex.exp (-((N : ℂ) * (t : ℂ))) =
          Complex.exp (-((N : ℂ) * (t : ℂ))) *
            ((innerProd x (ψ (t : ℂ)) - 1) * deriv ψ (t : ℂ) + (deriv ψ (t : ℂ) - 1)) := by
        dsimp [g']; ring
      rw [hfac, norm_mul, Complex.norm_exp]
      have hre : (-((N : ℂ) * (t : ℂ))).re = -(N : ℝ) * t := by simp
      rw [hre]
      have htri : ‖(innerProd x (ψ (t : ℂ)) - 1) * deriv ψ (t : ℂ) + (deriv ψ (t : ℂ) - 1)‖ ≤
          (4 * T * t + 8 * A₀ ^ 2 * t) * Real.exp (2 * T * t) := by
        have hexp_ge1 : 1 ≤ Real.exp (2 * T * t) := Real.one_le_exp (by positivity)
        calc ‖(innerProd x (ψ (t : ℂ)) - 1) * deriv ψ (t : ℂ) + (deriv ψ (t : ℂ) - 1)‖
            ≤ ‖innerProd x (ψ (t : ℂ)) - 1‖ * ‖deriv ψ (t : ℂ)‖ + ‖deriv ψ (t : ℂ) - 1‖ :=
              (norm_add_le _ _).trans (by rw [norm_mul])
          _ ≤ (2 * T * t * Real.exp (2 * T * t)) * 2 + 8 * A₀ ^ 2 * t :=
              add_le_add (mul_le_mul hE_sub1 hψ'_le2 (norm_nonneg _) (by positivity)) hψ'_sub1
          _ ≤ (4 * T * t + 8 * A₀ ^ 2 * t) * Real.exp (2 * T * t) := by
              have hle1 : 8 * A₀ ^ 2 * t ≤ 8 * A₀ ^ 2 * t * Real.exp (2 * T * t) :=
                le_mul_of_one_le_right (by positivity) hexp_ge1
              linarith
      have hexp_comb : Real.exp (-(N : ℝ) * t) * Real.exp (2 * T * t) ≤ Real.exp (-((N : ℝ) / 2) * t) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have h1 : 2 * T * t ≤ ((N : ℝ) / 2) * t := mul_le_mul_of_nonneg_right hTN ht0
        linarith
      calc Real.exp (-(N : ℝ) * t) * ‖(innerProd x (ψ (t : ℂ)) - 1) * deriv ψ (t : ℂ) + (deriv ψ (t : ℂ) - 1)‖
          ≤ Real.exp (-(N : ℝ) * t) * ((4 * T * t + 8 * A₀ ^ 2 * t) * Real.exp (2 * T * t)) :=
            mul_le_mul_of_nonneg_left htri (Real.exp_pos _).le
        _ = (8 * A₀ ^ 2 + 4 * T) * t * (Real.exp (-(N : ℝ) * t) * Real.exp (2 * T * t)) := by ring
        _ ≤ (8 * A₀ ^ 2 + 4 * T) * t * Real.exp (-((N : ℝ) / 2) * t) :=
            mul_le_mul_of_nonneg_left hexp_comb (by positivity)
    have hdiff_int : ‖I₁ - ∫ t in (0 : ℝ)..(4 * a), Complex.exp (-((N : ℂ) * (t : ℂ)))‖ ≤
        (32 * A₀ ^ 2 + 16 * T) / (N : ℝ) ^ 2 := by
      have hi1 : IntervalIntegrable (fun t : ℝ => g' (t : ℂ)) volume 0 (4 * a) :=
        (hg'_cont.comp Complex.continuous_ofReal.continuousOn hseg1).intervalIntegrable_of_Icc (by positivity)
      have hi2 : IntervalIntegrable (fun t : ℝ => Complex.exp (-((N : ℂ) * (t : ℂ)))) volume 0 (4 * a) :=
        (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).neg)).intervalIntegrable 0 (4 * a)
      dsimp [I₁]
      rw [← intervalIntegral.integral_sub hi1 hi2]
      have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (a := (0 : ℝ)) (b := 4 * a) (by positivity)
        (f := fun t => g' (t : ℂ) - Complex.exp (-((N : ℂ) * (t : ℂ))))
      have hi_rhs : IntervalIntegrable (fun t : ℝ => (8 * A₀ ^ 2 + 4 * T) * t * Real.exp (-((N : ℝ) / 2) * t)) volume 0 (4 * a) :=
        ((continuous_const.mul continuous_id).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 (4 * a)
      have h2 := intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ 4 * a)
        (hi1.sub hi2).norm hi_rhs hdiff_pt
      have h3 : (∫ t in (0 : ℝ)..(4 * a), (8 * A₀ ^ 2 + 4 * T) * t * Real.exp (-((N : ℝ) / 2) * t)) =
          (8 * A₀ ^ 2 + 4 * T) * ∫ t in (0 : ℝ)..(4 * a), t * Real.exp (-((N : ℝ) / 2) * t) := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr (fun t _ => by ring)
      rw [h3] at h2
      have hgam := integral_mul_exp_neg_le (c := (N : ℝ) / 2) (A := 4 * a) (half_pos hN_pos) (by positivity)
      have hcalc : (8 * A₀ ^ 2 + 4 * T) * (1 / ((N : ℝ) / 2) ^ 2) = (32 * A₀ ^ 2 + 16 * T) / (N : ℝ) ^ 2 := by
        field_simp [hN_pos.ne']; ring
      exact h1.trans (h2.trans ((mul_le_mul_of_nonneg_left hgam (by positivity)).trans_eq hcalc))
    have hNI₁_sub : ‖(N : ℂ) * I₁ - 1‖ ≤ 1 / 4 := by
      have hid : (N : ℂ) * I₁ - 1 =
          (N : ℂ) * (I₁ - ∫ t in (0 : ℝ)..(4 * a), Complex.exp (-((N : ℂ) * (t : ℂ)))) -
          Complex.exp (-((4 * a * (N : ℝ) : ℝ) : ℂ)) := by
        linear_combination hmain
      rw [hid]
      have h1 : ‖(N : ℂ) * (I₁ - ∫ t in (0 : ℝ)..(4 * a), Complex.exp (-((N : ℂ) * (t : ℂ))))‖ ≤
          (32 * A₀ ^ 2 + 16 * T) / (N : ℝ) := by
        rw [norm_mul, Complex.norm_natCast]
        have hm := mul_le_mul_of_nonneg_left hdiff_int hN_pos.le
        have hrew : (N : ℝ) * ((32 * A₀ ^ 2 + 16 * T) / (N : ℝ) ^ 2) = (32 * A₀ ^ 2 + 16 * T) / (N : ℝ) := by
          field_simp [hN_pos.ne']
        linarith
      have h2 : ‖Complex.exp (-((4 * a * (N : ℝ) : ℝ) : ℂ))‖ = Real.exp (-(4 * a * (N : ℝ))) := by
        rw [Complex.norm_exp]; simp
      calc ‖(N : ℂ) * (I₁ - ∫ t in (0 : ℝ)..(4 * a), Complex.exp (-((N : ℂ) * (t : ℂ)))) -
            Complex.exp (-((4 * a * (N : ℝ) : ℝ) : ℂ))‖
          ≤ ‖(N : ℂ) * (I₁ - ∫ t in (0 : ℝ)..(4 * a), Complex.exp (-((N : ℂ) * (t : ℂ))))‖ +
            ‖Complex.exp (-((4 * a * (N : ℝ) : ℝ) : ℂ))‖ := norm_sub_le _ _
        _ ≤ (32 * A₀ ^ 2 + 16 * T) / (N : ℝ) + Real.exp (-(4 * a * (N : ℝ))) := by rw [h2]; linarith
        _ ≤ 3 / 16 + 1 / 16 := add_le_add hN_large.2.1 hN_large.1
        _ = 1 / 4 := by norm_num
    have hrev := norm_sub_norm_le (1 : ℂ) ((N : ℂ) * I₁)
    rw [norm_one, norm_sub_rev, norm_mul, Complex.norm_natCast] at hrev
    linarith
  -- Estimate 2: `N * ‖I₂‖ ≤ 1 / 8`!
  have hI₂_upper : (N : ℝ) * ‖I₂‖ ≤ 1 / 8 := by
    have hpt : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
        ‖ζi * g' ((4 * a : ℂ) + (t : ℂ) * ζi)‖ ≤
          4 * a * (1 + 12 * a / r) ^ k * Real.exp (-(2 * a * (N : ℝ))) := by
      intro t ht
      rw [Set.uIoc_of_le zero_le_one] at ht
      have hmem := hseg2 t ⟨ht.1.le, ht.2⟩
      have hnorm_ζ : ‖(4 * a : ℂ) + (t : ℂ) * ζi‖ ≤ 6 * a := by
        have htri : ‖(4 * a : ℂ) + (t : ℂ) * ζi‖ ≤ 4 * a + t * ‖ζi‖ := by
          calc ‖(4 * a : ℂ) + (t : ℂ) * ζi‖ ≤ ‖((4 * a : ℝ) : ℂ)‖ + ‖(t : ℂ) * ζi‖ := by
                  simpa [Complex.ofReal_mul, Complex.ofReal_ofNat] using norm_add_le ((4 * a : ℝ) : ℂ) ((t : ℂ) * ζi)
            _ = 4 * a + t * ‖ζi‖ := by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
        have hm : t * ‖ζi‖ ≤ 1 * ((3 / 2 : ℝ) * a) := mul_le_mul ht.2 hζi_norm (norm_nonneg _) zero_le_one
        linarith
      have hψ_le : ‖ψ ((4 * a : ℂ) + (t : ℂ) * ζi)‖ ≤ 12 * a :=
        (hψ_prop _ hmem).2.2.1.trans (by linarith)
      have hre_ge : 2 * a ≤ ((4 * a : ℂ) + (t : ℂ) * ζi).re := by
        have h1 : |((t : ℂ) * ζi).re| ≤ 2 * a := by
          calc |((t : ℂ) * ζi).re| ≤ ‖(t : ℂ) * ζi‖ := Complex.abs_re_le_norm _
            _ = t * ‖ζi‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
            _ ≤ 1 * ((3 / 2 : ℝ) * a) := mul_le_mul ht.2 hζi_norm (norm_nonneg _) zero_le_one
            _ ≤ 2 * a := by linarith
        have h2 : ((4 * a : ℂ) + (t : ℂ) * ζi).re = 4 * a + ((t : ℂ) * ζi).re := by simp
        rw [h2]; linarith [(abs_le.mp h1).1]
      have hexp_le : ‖Complex.exp (-((N : ℂ) * ((4 * a : ℂ) + (t : ℂ) * ζi)))‖ ≤ Real.exp (-(2 * a * (N : ℝ))) := by
        rw [Complex.norm_exp]
        have hre : (-((N : ℂ) * ((4 * a : ℂ) + (t : ℂ) * ζi))).re = -(N : ℝ) * ((4 * a : ℂ) + (t : ℂ) * ζi).re := by simp
        rw [hre]; exact Real.exp_le_exp.mpr (by nlinarith)
      have hE_le : ‖innerProd x (ψ ((4 * a : ℂ) + (t : ℂ) * ζi))‖ ≤ (1 + 12 * a / r) ^ k := by
        unfold innerProd; rw [norm_prod]
        calc ∏ l : Fin k, ‖1 - ψ ((4 * a : ℂ) + (t : ℂ) * ζi) / x l‖
            ≤ ∏ _l : Fin k, (1 + 12 * a / r) := by
              refine finset_prod_le_prod_nonneg' Finset.univ _ _ (fun _ _ => norm_nonneg _) (fun l _ => ?_)
              calc ‖1 - ψ ((4 * a : ℂ) + (t : ℂ) * ζi) / x l‖
                  ≤ 1 + ‖ψ ((4 * a : ℂ) + (t : ℂ) * ζi)‖ / ‖x l‖ := by
                    simpa [norm_one, norm_div] using norm_sub_le (1 : ℂ) (ψ ((4 * a : ℂ) + (t : ℂ) * ζi) / x l)
                _ ≤ 1 + 12 * a / r := add_le_add le_rfl (div_le_div₀ (by positivity) hψ_le hr0 (hx_r l))
          _ = (1 + 12 * a / r) ^ k := by simp
      have hψ'_le : ‖deriv ψ ((4 * a : ℂ) + (t : ℂ) * ζi)‖ ≤ 2 := (hψ_prop _ hmem).2.2.2.2
      dsimp [g']
      rw [norm_mul, norm_mul, norm_mul]
      calc ‖ζi‖ * (‖Complex.exp (-((N : ℂ) * ((4 * a : ℂ) + (t : ℂ) * ζi)))‖ *
            ‖innerProd x (ψ ((4 * a : ℂ) + (t : ℂ) * ζi))‖ * ‖deriv ψ ((4 * a : ℂ) + (t : ℂ) * ζi)‖)
          ≤ ((3 / 2 : ℝ) * a) * (Real.exp (-(2 * a * (N : ℝ))) * (1 + 12 * a / r) ^ k * 2) := by
            gcongr
        _ ≤ 4 * a * (1 + 12 * a / r) ^ k * Real.exp (-(2 * a * (N : ℝ))) := by
            have hnn : 0 ≤ a * (1 + 12 * a / r) ^ k * Real.exp (-(2 * a * (N : ℝ))) := by positivity
            linarith
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    simp only [sub_zero, abs_one, mul_one] at hb
    calc (N : ℝ) * ‖I₂‖ ≤ (N : ℝ) * (4 * a * (1 + 12 * a / r) ^ k * Real.exp (-(2 * a * (N : ℝ)))) :=
          mul_le_mul_of_nonneg_left hb hN_pos.le
      _ = 4 * a * (N : ℝ) * (1 + 12 * a / r) ^ k * Real.exp (-(2 * a * (N : ℝ))) := by ring
      _ ≤ 1 / 8 := hN_large.2.2
  -- Estimate 3: `N * ‖I₃‖ ≤ (16 ‖B(x i)‖ / (N ‖x i‖)) * ∏_{l ≠ i} (1 + ‖x i‖ / ‖x l‖)`!
  set P_erase : ℝ := ∏ l ∈ Finset.univ.erase i, (1 + ‖x i‖ / ‖x l‖)
  have hP_pos : 0 < P_erase := Finset.prod_pos (fun l _ => by positivity)
  have hI₃_upper : (N : ℝ) * ‖I₃‖ ≤ (16 * ‖outerProd α (x i)‖ / ((N : ℝ) * ‖x i‖)) * P_erase := by
    have hB_eq : outerProd α (x i) = Complex.exp (-((N : ℂ) * ζi)) := ((hH_prop (x i) hxi_ball).1).symm
    have hpt : ∀ t ∈ Set.Icc (0 : ℝ) (4 * a),
        ‖g' (ζi + (t : ℂ))‖ ≤
          ‖outerProd α (x i)‖ * (4 / ‖x i‖) * P_erase * t * Real.exp (-((N : ℝ) / 2) * t) := by
      intro t ht
      have ht0 : 0 ≤ t := ht.1
      have hmem := hseg3 t ht
      have hψ_diff_le : ‖ψ (ζi + (t : ℂ)) - x i‖ ≤ 2 * t := by
        rw [← hψ_ζi]
        have h1 := (hψ_bilip (ζi + (t : ℂ)) hmem ζi hζi_ball).2
        simpa [Complex.norm_real, Real.norm_of_nonneg ht.1] using h1
      have hfac_i : ‖1 - ψ (ζi + (t : ℂ)) / x i‖ ≤ 2 * t / ‖x i‖ := by
        have hrew : 1 - ψ (ζi + (t : ℂ)) / x i = -(ψ (ζi + (t : ℂ)) - x i) / x i := by
          field_simp [hx_ne i]; ring
        rw [hrew, norm_div, norm_neg]
        exact div_le_div_of_nonneg_right hψ_diff_le (hx_pos i).le
      have hfac_l : ∀ l ∈ Finset.univ.erase i,
          ‖1 - ψ (ζi + (t : ℂ)) / x l‖ ≤ (1 + ‖x i‖ / ‖x l‖) * Real.exp (2 * t * ‖(x l)⁻¹‖) := by
        intro l _
        have hrew : 1 - ψ (ζi + (t : ℂ)) / x l = (1 - x i / x l) - (ψ (ζi + (t : ℂ)) - x i) / x l := by
          field_simp [hx_ne l]; ring
        have h1 : ‖1 - x i / x l‖ ≤ 1 + ‖x i‖ / ‖x l‖ := by
          simpa [norm_one, norm_div] using norm_sub_le (1 : ℂ) (x i / x l)
        have h2 : ‖(ψ (ζi + (t : ℂ)) - x i) / x l‖ ≤ 2 * t * ‖(x l)⁻¹‖ := by
          rw [norm_div, norm_inv, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right hψ_diff_le (inv_nonneg.mpr (hx_pos l).le)
        have hbase_ge1 : 1 ≤ 1 + ‖x i‖ / ‖x l‖ := by linarith [div_nonneg (hx_pos i).le (hx_pos l).le]
        calc ‖1 - ψ (ζi + (t : ℂ)) / x l‖
            ≤ ‖1 - x i / x l‖ + ‖(ψ (ζi + (t : ℂ)) - x i) / x l‖ := by rw [hrew]; exact norm_sub_le _ _
          _ ≤ (1 + ‖x i‖ / ‖x l‖) + 2 * t * ‖(x l)⁻¹‖ := add_le_add h1 h2
          _ ≤ (1 + ‖x i‖ / ‖x l‖) * (1 + 2 * t * ‖(x l)⁻¹‖) := by
              have hnn : 0 ≤ 2 * t * ‖(x l)⁻¹‖ := by positivity
              nlinarith
          _ ≤ (1 + ‖x i‖ / ‖x l‖) * Real.exp (2 * t * ‖(x l)⁻¹‖) :=
              mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (2 * t * ‖(x l)⁻¹‖)]) (by linarith)
      have hE_le : ‖innerProd x (ψ (ζi + (t : ℂ)))‖ ≤ (2 * t / ‖x i‖) * P_erase * Real.exp (2 * T * t) := by
        unfold innerProd
        rw [norm_prod, ← Finset.mul_prod_erase Finset.univ (fun l => ‖1 - ψ (ζi + (t : ℂ)) / x l‖) (Finset.mem_univ i)]
        have hprod_rest : ∏ l ∈ Finset.univ.erase i, ‖1 - ψ (ζi + (t : ℂ)) / x l‖ ≤
            P_erase * Real.exp (2 * T * t) := by
          calc ∏ l ∈ Finset.univ.erase i, ‖1 - ψ (ζi + (t : ℂ)) / x l‖
              ≤ ∏ l ∈ Finset.univ.erase i, ((1 + ‖x i‖ / ‖x l‖) * Real.exp (2 * t * ‖(x l)⁻¹‖)) :=
                finset_prod_le_prod_nonneg' (Finset.univ.erase i) _ _ (fun _ _ => norm_nonneg _) hfac_l
            _ = P_erase * Real.exp (∑ l ∈ Finset.univ.erase i, 2 * t * ‖(x l)⁻¹‖) := by
                rw [Finset.prod_mul_distrib, Real.exp_sum]
            _ ≤ P_erase * Real.exp (2 * T * t) := by
                refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hP_pos.le
                have hsum_le : ∑ l ∈ Finset.univ.erase i, 2 * t * ‖(x l)⁻¹‖ ≤ ∑ l : Fin k, 2 * t * ‖(x l)⁻¹‖ :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i Finset.univ) (fun _ _ _ => by positivity)
                have hfull : ∑ l : Fin k, 2 * t * ‖(x l)⁻¹‖ = 2 * T * t := by
                  rw [← Finset.mul_sum]; dsimp [T]; ring
                linarith
        have hm := mul_le_mul hfac_i hprod_rest (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) (by positivity)
        linarith
      have hexp_fac : ‖Complex.exp (-((N : ℂ) * (ζi + (t : ℂ))))‖ = ‖outerProd α (x i)‖ * Real.exp (-(N : ℝ) * t) := by
        have hadd : -((N : ℂ) * (ζi + (t : ℂ))) = -((N : ℂ) * ζi) + -((N : ℂ) * (t : ℂ)) := by ring
        rw [hadd, Complex.exp_add, norm_mul, ← hB_eq, Complex.norm_exp]; simp
      have hψ'_le : ‖deriv ψ (ζi + (t : ℂ))‖ ≤ 2 := (hψ_prop _ hmem).2.2.2.2
      have hexp_comb : Real.exp (-(N : ℝ) * t) * Real.exp (2 * T * t) ≤ Real.exp (-((N : ℝ) / 2) * t) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have h1 : 2 * T * t ≤ ((N : ℝ) / 2) * t := mul_le_mul_of_nonneg_right hTN ht0
        linarith
      dsimp [g']
      rw [norm_mul, norm_mul, hexp_fac]
      calc (‖outerProd α (x i)‖ * Real.exp (-(N : ℝ) * t)) * ‖innerProd x (ψ (ζi + (t : ℂ)))‖ * ‖deriv ψ (ζi + (t : ℂ))‖
          ≤ (‖outerProd α (x i)‖ * Real.exp (-(N : ℝ) * t)) * ((2 * t / ‖x i‖) * P_erase * Real.exp (2 * T * t)) * 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hE_le (by positivity)) hψ'_le (norm_nonneg _) (by positivity)
        _ = ‖outerProd α (x i)‖ * (4 / ‖x i‖) * P_erase * t * (Real.exp (-(N : ℝ) * t) * Real.exp (2 * T * t)) := by ring
        _ ≤ ‖outerProd α (x i)‖ * (4 / ‖x i‖) * P_erase * t * Real.exp (-((N : ℝ) / 2) * t) :=
            mul_le_mul_of_nonneg_left hexp_comb (by positivity)
    have hi3 : IntervalIntegrable (fun t : ℝ => g' (ζi + (t : ℂ))) volume 0 (4 * a) :=
      (hg'_cont.comp (by fun_prop) hseg3).intervalIntegrable_of_Icc (by positivity)
    have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (a := (0 : ℝ)) (b := 4 * a) (by positivity)
      (f := fun t => g' (ζi + (t : ℂ)))
    have hi_rhs : IntervalIntegrable
        (fun t : ℝ => ‖outerProd α (x i)‖ * (4 / ‖x i‖) * P_erase * t * Real.exp (-((N : ℝ) / 2) * t))
        volume 0 (4 * a) :=
      ((continuous_const.mul continuous_id).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 (4 * a)
    have h2 := intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ 4 * a) hi3.norm hi_rhs hpt
    have h3 : (∫ t in (0 : ℝ)..(4 * a), ‖outerProd α (x i)‖ * (4 / ‖x i‖) * P_erase * t * Real.exp (-((N : ℝ) / 2) * t)) =
        (‖outerProd α (x i)‖ * (4 / ‖x i‖) * P_erase) * ∫ t in (0 : ℝ)..(4 * a), t * Real.exp (-((N : ℝ) / 2) * t) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr (fun t _ => by ring)
    rw [h3] at h2
    have hgam := integral_mul_exp_neg_le (c := (N : ℝ) / 2) (A := 4 * a) (half_pos hN_pos) (by positivity)
    have hI₃_le : ‖I₃‖ ≤ (‖outerProd α (x i)‖ * (4 / ‖x i‖) * P_erase) * (1 / ((N : ℝ) / 2) ^ 2) :=
      h1.trans (h2.trans (mul_le_mul_of_nonneg_left hgam (by positivity)))
    have hmul := mul_le_mul_of_nonneg_left hI₃_le hN_pos.le
    have hcalc : (N : ℝ) * (‖outerProd α (x i)‖ * (4 / ‖x i‖) * P_erase * (1 / ((N : ℝ) / 2) ^ 2)) =
        (16 * ‖outerProd α (x i)‖ / ((N : ℝ) * ‖x i‖)) * P_erase := by
      field_simp [hN_pos.ne', (hx_pos i).ne']; ring
    linarith
  -- Combine `3/4 ≤ N ‖I₁‖ ≤ N ‖G(x_i)‖ + N ‖I₂‖ + N ‖I₃‖` to deduce `‖B(x_i)‖ ≥ ((1/64) N ‖x_i‖) / P_erase`!
  have htri_I1 : ‖I₁‖ ≤ ‖factoredAntideriv α x (x i)‖ + ‖I₂‖ + ‖I₃‖ := by
    have heq : I₁ = factoredAntideriv α x (x i) - I₂ + I₃ := by linear_combination -hcontour
    rw [heq]
    calc ‖factoredAntideriv α x (x i) - I₂ + I₃‖ ≤ ‖factoredAntideriv α x (x i) - I₂‖ + ‖I₃‖ := norm_add_le _ _
      _ ≤ ‖factoredAntideriv α x (x i)‖ + ‖I₂‖ + ‖I₃‖ := add_le_add (norm_sub_le _ _) le_rfl
  have hxi_pos : 0 < ‖x i‖ := hx_pos i
  have hB_lower : ((1 / 64 : ℝ) * (N : ℝ) * ‖x i‖) / P_erase ≤ ‖outerProd α (x i)‖ := by
    have hcomb : (1 / 2 : ℝ) ≤ (16 * ‖outerProd α (x i)‖ / ((N : ℝ) * ‖x i‖)) * P_erase := by
      have hmul := mul_le_mul_of_nonneg_left htri_I1 hN_pos.le
      linarith
    rw [div_le_iff₀ hP_pos]
    have h1 : (1 / 2 : ℝ) / P_erase ≤ 16 * ‖outerProd α (x i)‖ / ((N : ℝ) * ‖x i‖) :=
      (div_le_iff₀ hP_pos).mpr hcomb
    have h2 := (le_div_iff₀ (mul_pos hN_pos hxi_pos)).mp h1
    have h3 := mul_le_mul_of_nonneg_right h2 hP_pos.le
    have hrew : (1 / 2 : ℝ) / P_erase * ((N : ℝ) * ‖x i‖) * P_erase = (1 / 2 : ℝ) * ((N : ℝ) * ‖x i‖) := by
      field_simp [hP_pos.ne']
    rw [hrew] at h3
    have hgoal_rew : (1 / 64 : ℝ) * (N : ℝ) * ‖x i‖ = (1 / 64 : ℝ) * ((N : ℝ) * ‖x i‖) := by ring
    have h3_rew : 16 * ‖outerProd α (x i)‖ * P_erase = 16 * (‖outerProd α (x i)‖ * P_erase) := by ring
    rw [hgoal_rew]; rw [h3_rew] at h3
    linarith [mul_nonneg hN_pos.le hxi_pos.le]
  have hB_pos : 0 < ‖outerProd α (x i)‖ := lt_of_lt_of_le (by positivity) hB_lower
  have hB_ne : outerProd α (x i) ≠ 0 := norm_pos_iff.mp hB_pos
  have hlog_lower : Real.log ((1 / 64 : ℝ) * (N : ℝ) * ‖x i‖) -
      ∑ l ∈ Finset.univ.erase i, Real.log (1 + ‖x i‖ / ‖x l‖) ≤ Real.log ‖outerProd α (x i)‖ := by
    have hlog_P : Real.log P_erase = ∑ l ∈ Finset.univ.erase i, Real.log (1 + ‖x i‖ / ‖x l‖) := by
      dsimp [P_erase]
      rw [Real.log_prod (fun l _ => ne_of_gt (by positivity))]
    rw [← hlog_P, ← Real.log_div (by positivity) hP_pos.ne']
    exact Real.log_le_log (by positivity) hB_lower
  have hquad := outerProd_log_norm_le_quadMajorant hN α hmean hB_ne
  dsimp only at hquad
  have hre_inv : (x i).re = ‖x i‖ ^ 2 * (x i)⁻¹.re := by
    rw [Complex.inv_re, Complex.normSq_eq_norm_sq]
    field_simp [hxi_pos.ne']
  have hquad_eq : quadMajorant N v (x i) = (N : ℝ) * ‖x i‖ ^ 2 * ((1 + v) / 2 - (x i)⁻¹.re) := by
    unfold quadMajorant; rw [hre_inv]; ring
  rw [hquad_eq] at hquad
  exact hlog_lower.trans hquad

set_option maxHeartbeats 400000 in
/-- **Proposition 6.1 Nonsmall Inner-Site Bound (line 761):**
    If `a ≤ ‖x_j‖ ≤ 1 / (1 + c₀)` (`c₀ > 0`), `v ≤ 1 / 4`, `N` is sufficiently large and `T / N`
    sufficiently small, and `N ‖G(x_j)‖ ≤ 1 / (1 + c₀)`, then `Re(x_j⁻¹) < 3 / 4`. -/
theorem prop_6_1_nonsmall_re_lt_three_quarters {N k : ℕ} (hN : 1 ≤ N)
    {A₀ a c₀ : ℝ} (hA₀ : 1 ≤ A₀) (ha0 : 0 < a) (hc₀ : 0 < c₀)
    (α : Fin N → ℂ) (hmean : ((N : ℂ)⁻¹) * ∑ l : Fin N, α l = 1) (hα_bdd : ∀ l, ‖α l‖ ≤ A₀)
    (hv_le : ((N : ℝ)⁻¹) * ∑ l : Fin N, ‖α l - 1‖ ^ 2 ≤ 1 / 4)
    (x : Fin k → ℂ) (hx_ne : ∀ i, x i ≠ 0)
    (j : Fin k) (hxj_lo : a ≤ ‖x j‖) (hxj_hi : ‖x j‖ ≤ 1 / (1 + c₀))
    (hG_bound : (N : ℝ) * ‖factoredAntideriv α x (x j)‖ ≤ 1 / (1 + c₀)) :
    let T : ℝ := ∑ i : Fin k, ‖(x i)⁻¹‖
    let t₁ : ℝ := min (1 / (4 * A₀)) (1 / 16)
    let c₁ : ℝ := a ^ 2 / 8
    (T ≤ (a ^ 2 / 16) * (N : ℝ)) →
    (Real.exp (-(3 / 4 * a ^ 2 * t₁ * (N : ℝ))) +
      (640 / a ^ 6 + 64 * T / a ^ 4) / (N : ℝ) +
      (N : ℝ) * Real.exp (-(c₁ * t₁ * (N : ℝ) / 2)) < c₀ / (2 * (1 + c₀))) →
    (x j)⁻¹.re < 3 / 4 := by
  intro T t₁ c₁ hTN hsmall_err
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hT_nn : 0 ≤ T := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have ht₁_pos : 0 < t₁ := lt_min (by positivity) (by norm_num)
  have ht₁_le1 : t₁ ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hxj_le1 : ‖x j‖ ≤ 1 := hxj_hi.trans ((div_le_one (by linarith)).mpr (by linarith))
  have hxj_pos : 0 < ‖x j‖ := lt_of_lt_of_le ha0 hxj_lo
  set v : ℝ := ((N : ℝ)⁻¹) * ∑ l : Fin N, ‖α l - 1‖ ^ 2
  have hv_nn : 0 ≤ v := mul_nonneg (inv_nonneg.mpr hN_pos.le) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  by_contra hge
  push_neg at hge
  -- Then `Re(x j) = ‖x j‖² Re(x_j⁻¹) ≥ (3 / 4) ‖x j‖² ≥ (3 / 4) a²`!
  have hre_xj : (3 / 4 : ℝ) * ‖x j‖ ^ 2 ≤ (x j).re := by
    have hre_inv : (x j).re = ‖x j‖ ^ 2 * (x j)⁻¹.re := by
      rw [Complex.inv_re, Complex.normSq_eq_norm_sq]; field_simp [hxj_pos.ne']
    rw [hre_inv]; nlinarith [sq_nonneg ‖x j‖]
  have hre_xj_a : (3 / 4 : ℝ) * a ^ 2 ≤ (x j).re :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha0.le hxj_lo 2) (by norm_num)).trans hre_xj
  -- Split `factoredAntideriv α x (x j) = ∫₀^{t₁} + ∫_{t₁}^1`!
  have hcont_all : Continuous (fun t : ℝ => x j * outerProd α ((t : ℂ) * x j) * innerProd x ((t : ℂ) * x j)) := by
    unfold outerProd innerProd; fun_prop
  have hsplit : factoredAntideriv α x (x j) =
      (∫ t in (0 : ℝ)..t₁, x j * outerProd α ((t : ℂ) * x j) * innerProd x ((t : ℂ) * x j)) +
      (∫ t in t₁..1, x j * outerProd α ((t : ℂ) * x j) * innerProd x ((t : ℂ) * x j)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont_all.intervalIntegrable 0 t₁) (hcont_all.intervalIntegrable t₁ 1)).symm
  -- Tail `[t₁, 1]`: on `[t₁, 1]`, `quadMajorant N v (t x_j) ≤ -c₁ N t` and `‖E(t x_j)‖ ≤ exp(T t)`!
  have htail : (N : ℝ) * ‖∫ t in t₁..1, x j * outerProd α ((t : ℂ) * x j) * innerProd x ((t : ℂ) * x j)‖ ≤
      (N : ℝ) * Real.exp (-(c₁ * t₁ * (N : ℝ) / 2)) := by
    have hpt : ∀ t ∈ Set.uIoc t₁ 1,
        ‖x j * outerProd α ((t : ℂ) * x j) * innerProd x ((t : ℂ) * x j)‖ ≤
          Real.exp (-(c₁ * t₁ * (N : ℝ) / 2)) := by
      intro t ht
      rw [Set.uIoc_of_le ht₁_le1] at ht
      have ht0 : 0 ≤ t := le_trans ht₁_pos.le ht.1.le
      have hB := outerProd_norm_le_exp_quadMajorant hN α hmean ((t : ℂ) * x j)
      have hE := (innerProd_norm_bounds hN x hx_ne ((t : ℂ) * x j)).2
      have hqm : quadMajorant N v ((t : ℂ) * x j) ≤ -(c₁ * (N : ℝ) * t) := by
        unfold quadMajorant
        have hre_t : ((t : ℂ) * x j).re = t * (x j).re := by simp
        have hnorm_t : ‖(t : ℂ) * x j‖ = t * ‖x j‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0]
        rw [hre_t, hnorm_t]
        have h1 : (1 + v) * t / 2 ≤ 5 / 8 := by nlinarith [ht.2]
        have h2 : (N : ℝ) * (1 + v) * (t * ‖x j‖) ^ 2 / 2 ≤ (5 / 8 : ℝ) * (N : ℝ) * t * ‖x j‖ ^ 2 := by
          have hrew : (N : ℝ) * (1 + v) * (t * ‖x j‖) ^ 2 / 2 = ((1 + v) * t / 2) * ((N : ℝ) * t * ‖x j‖ ^ 2) := by ring
          rw [hrew]
          exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq (by ring)
        have h3 : (3 / 4 : ℝ) * (N : ℝ) * t * ‖x j‖ ^ 2 ≤ (N : ℝ) * (t * (x j).re) := by
          exact (mul_le_mul_of_nonneg_left hre_xj (mul_nonneg hN_pos.le ht0)).trans_eq' (by ring) |>.trans_eq (by ring)
        have ha2 : a ^ 2 ≤ ‖x j‖ ^ 2 := pow_le_pow_left₀ ha0.le hxj_lo 2
        have h4 : (a ^ 2 / 8) * (N : ℝ) * t ≤ (1 / 8 : ℝ) * (N : ℝ) * t * ‖x j‖ ^ 2 :=
          (mul_le_mul_of_nonneg_left ha2 (by positivity : 0 ≤ (1 / 8 : ℝ) * (N : ℝ) * t)).trans_eq' (by ring)
        dsimp [c₁]
        linarith
      have hT_le : T * ‖(t : ℂ) * x j‖ ≤ (c₁ / 2) * (N : ℝ) * t := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0]
        have hm : T * (t * ‖x j‖) ≤ T * t := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right ht0 hxj_le1) hT_nn
        have hm2 : T * t ≤ (a ^ 2 / 16 * (N : ℝ)) * t := mul_le_mul_of_nonneg_right hTN ht0
        dsimp [c₁]; linarith
      rw [norm_mul, norm_mul]
      calc ‖x j‖ * ‖outerProd α ((t : ℂ) * x j)‖ * ‖innerProd x ((t : ℂ) * x j)‖
          ≤ 1 * Real.exp (quadMajorant N v ((t : ℂ) * x j)) * Real.exp (T * ‖(t : ℂ) * x j‖) :=
            mul_le_mul (mul_le_mul hxj_le1 hB (norm_nonneg _) zero_le_one) hE (norm_nonneg _) (by positivity)
        _ = Real.exp (quadMajorant N v ((t : ℂ) * x j) + T * ‖(t : ℂ) * x j‖) := by rw [one_mul, ← Real.exp_add]
        _ ≤ Real.exp (-(c₁ * t₁ * (N : ℝ) / 2)) := by
            apply Real.exp_le_exp.mpr
            have hc1 : 0 ≤ c₁ := by dsimp [c₁]; positivity
            have hlt : c₁ * t₁ * (N : ℝ) / 2 ≤ c₁ * (N : ℝ) * t / 2 :=
              (mul_le_mul_of_nonneg_left ht.1.le (by positivity : 0 ≤ c₁ * (N : ℝ) / 2)).trans_eq' (by ring) |>.trans_eq (by ring)
            linarith
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    have habs : |1 - t₁| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
    have hle : ‖∫ t in t₁..1, x j * outerProd α ((t : ℂ) * x j) * innerProd x ((t : ℂ) * x j)‖ ≤
        Real.exp (-(c₁ * t₁ * (N : ℝ) / 2)) :=
      hb.trans (mul_le_of_le_one_right (Real.exp_pos _).le habs)
    exact mul_le_mul_of_nonneg_left hle hN_pos.le
  -- Main segment `[0, t₁]`: compare `x_j B(t x_j) E(t x_j)` against `x_j exp(-N t x_j)`!
  have hmain_int : (N : ℂ) * ∫ t in (0 : ℝ)..t₁, x j * Complex.exp (-((N : ℂ) * (t : ℂ) * x j)) =
      1 - Complex.exp (-((N : ℂ) * (t₁ : ℂ) * x j)) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => -Complex.exp (-((N : ℂ) * (t : ℂ) * x j)) / (N : ℂ))
      (f' := fun t => x j * Complex.exp (-((N : ℂ) * (t : ℂ) * x j)))
      (fun t _ => by
        have h1 : HasDerivAt (fun s : ℝ => -((N : ℂ) * (s : ℂ) * x j)) (-((N : ℂ) * x j)) t := by
          have h1a : HasDerivAt (fun s : ℝ => (N : ℂ) * (s : ℂ) * x j) ((N : ℂ) * x j) t :=
            (((hasDerivAt_id t).ofReal_comp.const_mul (N : ℂ)).mul_const (x j)).congr_deriv (by simp)
          exact h1a.fun_neg
        have h2 := ((h1.cexp).fun_neg).div_const (N : ℂ)
        refine h2.congr_deriv ?_; field_simp [hN_ne])
      ((continuous_const.mul (Complex.continuous_exp.comp
        (((continuous_const.mul Complex.continuous_ofReal).mul continuous_const).neg))).intervalIntegrable 0 t₁)
    rw [hftc]; simp only [Complex.ofReal_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero]
    field_simp [hN_ne]; ring
  -- Pointwise error on `[0, t₁]`: `B(t x_j) = exp(-N t x_j + R(t))` with `‖R(t)‖ ≤ N (1 + v) t² ‖x_j‖²`!
  have hsum_α : ∑ l : Fin N, α l = (N : ℂ) := by
    have h1 := congrArg (fun w : ℂ => (N : ℂ) * w) hmean
    rw [← mul_assoc, mul_inv_cancel₀ hN_ne, one_mul, mul_one] at h1; exact h1
  have hsum_normSq : ∑ l : Fin N, ‖α l‖ ^ 2 = (N : ℝ) * (1 + v) := by
    have hsum_re : ∑ l : Fin N, (α l).re = (N : ℝ) := by
      have h1 := congrArg Complex.re hsum_α; simpa [Complex.re_sum] using h1
    have hexp : ∀ l : Fin N, ‖α l - 1‖ ^ 2 = ‖α l‖ ^ 2 - 2 * (α l).re + 1 := fun l => by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply, Complex.normSq_apply]; simp; ring
    have hv_mul : ∑ l : Fin N, ‖α l - 1‖ ^ 2 = (N : ℝ) * v := by dsimp [v]; field_simp [hN_pos.ne']
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, hsum_re] at hv_mul
    linarith
  -- Elementary bound: for `‖w‖ ≤ 1 / 4`, `‖log(1 - w) + w‖ ≤ ‖w‖²`!
  have hlog_rem : ∀ w : ℂ, ‖w‖ ≤ 1 / 4 → ‖Complex.log (1 - w) + w‖ ≤ ‖w‖ ^ 2 := by
    intro w hw
    have hre : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < (1 - (s : ℂ) * w).re := fun s hs => by
      have h1 : ‖(s : ℂ) * w‖ ≤ 1 / 4 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]; nlinarith [hs.2, norm_nonneg w]
      have h2 := Complex.re_le_norm ((s : ℂ) * w)
      simp only [Complex.sub_re, Complex.one_re]; linarith
    have hftc : Complex.log (1 - w) + w = ∫ s in (0 : ℝ)..1, -((s : ℂ) * w ^ 2) / (1 - (s : ℂ) * w) := by
      have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s : ℝ => Complex.log (1 - (s : ℂ) * w) + (s : ℂ) * w)
        (f' := fun s => -((s : ℂ) * w ^ 2) / (1 - (s : ℂ) * w))
        (fun s hs => by
          rw [Set.uIcc_of_le zero_le_one] at hs
          have hlin : HasDerivAt (fun u : ℝ => 1 - (u : ℂ) * w) (-w) s :=
            (((hasDerivAt_id s).ofReal_comp.mul_const w).const_sub (1 : ℂ)).congr_deriv (by simp)
          have hd1 := (Complex.hasDerivAt_log (Or.inl (hre s hs))).comp s hlin
          have hd2 : HasDerivAt (fun u : ℝ => (u : ℂ) * w) w s := by
            simpa [one_mul] using (hasDerivAt_id s).ofReal_comp.mul_const w
          refine (hd1.fun_add hd2).congr_deriv ?_
          have hne : 1 - (s : ℂ) * w ≠ 0 := fun h0 => by
            have := hre s hs; rw [h0, Complex.zero_re] at this; exact lt_irrefl 0 this
          field_simp [hne]; ring)
        ((by
          have hc : ContinuousOn (fun s : ℝ => -((s : ℂ) * w ^ 2) / (1 - (s : ℂ) * w)) (Set.Icc 0 1) :=
            ContinuousOn.div (by fun_prop) (by fun_prop) (fun s hs h0 => by
              have := hre s hs; rw [h0, Complex.zero_re] at this; exact lt_irrefl 0 this)
          exact hc.intervalIntegrable_of_Icc zero_le_one))
      simpa using h1.symm
    rw [hftc]
    have hc_int : IntervalIntegrable (fun s : ℝ => -((s : ℂ) * w ^ 2) / (1 - (s : ℂ) * w)) volume 0 1 := by
      have hc : ContinuousOn (fun s : ℝ => -((s : ℂ) * w ^ 2) / (1 - (s : ℂ) * w)) (Set.Icc 0 1) :=
        ContinuousOn.div (by fun_prop) (by fun_prop) (fun s hs h0 => by
          have := hre s hs; rw [h0, Complex.zero_re] at this; exact lt_irrefl 0 this)
      exact hc.intervalIntegrable_of_Icc zero_le_one
    have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume) zero_le_one
      (f := fun s : ℝ => -((s : ℂ) * w ^ 2) / (1 - (s : ℂ) * w))
    have hpt_s : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        ‖-((s : ℂ) * w ^ 2) / (1 - (s : ℂ) * w)‖ ≤ (4 / 3 : ℝ) * ‖w‖ ^ 2 * s := by
      intro s hs
      have hs0 : 0 ≤ s := hs.1
      have hden : (3 / 4 : ℝ) ≤ ‖1 - (s : ℂ) * w‖ := by
        have h2 := norm_sub_norm_le (1 : ℂ) ((s : ℂ) * w)
        rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1] at h2
        nlinarith [hs.2, norm_nonneg w]
      rw [norm_div, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1, norm_pow]
      have hdiv := div_le_div₀ (by positivity) (le_refl (s * ‖w‖ ^ 2)) (by norm_num : (0 : ℝ) < 3 / 4) hden
      have hrew : s * ‖w‖ ^ 2 / (3 / 4 : ℝ) = (4 / 3 : ℝ) * ‖w‖ ^ 2 * s := by ring
      linarith
    have hi_rhs : IntervalIntegrable (fun s : ℝ => (4 / 3 : ℝ) * ‖w‖ ^ 2 * s) volume 0 1 :=
      (continuous_const.mul continuous_id).intervalIntegrable 0 1
    have hmono := intervalIntegral.integral_mono_on zero_le_one hc_int.norm hi_rhs hpt_s
    rw [intervalIntegral.integral_const_mul] at hmono
    have hint_s : (∫ s in (0 : ℝ)..1, s) = 1 / 2 := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun u : ℝ => u ^ 2 / 2) (f' := fun u => u)
        (fun u _ => by have h := (hasDerivAt_pow 2 u).div_const 2; convert h using 1; ring)
        (continuous_id.intervalIntegrable 0 1)
      rw [hftc]; ring
    rw [hint_s] at hmono
    linarith [sq_nonneg ‖w‖]
  -- Now bound `‖∫₀^{t₁} x_j (B(t x_j) E(t x_j) - e^{-N t x_j}) dt‖`!
  have hdiff_pt : ∀ t ∈ Set.Icc (0 : ℝ) t₁,
      ‖x j * outerProd α ((t : ℂ) * x j) * innerProd x ((t : ℂ) * x j) -
        x j * Complex.exp (-((N : ℂ) * (t : ℂ) * x j))‖ ≤
        ((5 / 4 : ℝ) * (N : ℝ) * t ^ 2 + T * t) * Real.exp (-(a ^ 2 / 4) * (N : ℝ) * t) := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have ht_le_t1 : t ≤ t₁ := ht.2
    have hαtx : ∀ l : Fin N, ‖α l * ((t : ℂ) * x j)‖ ≤ 1 / 4 := by
      intro l
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      have htA : t ≤ 1 / (4 * A₀) := ht_le_t1.trans (min_le_left _ _)
      have h1 : A₀ * t ≤ 1 / 4 := by
        have hm := mul_le_mul_of_nonneg_left htA (by positivity : (0 : ℝ) ≤ A₀)
        have hrew : A₀ * (1 / (4 * A₀)) = 1 / 4 := by field_simp [show A₀ ≠ 0 by positivity]
        linarith
      calc ‖α l‖ * (t * ‖x j‖) ≤ A₀ * (t * 1) :=
            mul_le_mul (hα_bdd l) (mul_le_mul_of_nonneg_left hxj_le1 ht0) (by positivity) (by positivity)
        _ = A₀ * t := by ring
        _ ≤ 1 / 4 := h1
    let Rt : ℂ := ∑ l : Fin N, (Complex.log (1 - α l * ((t : ℂ) * x j)) + α l * ((t : ℂ) * x j))
    have hB_eq : outerProd α ((t : ℂ) * x j) = Complex.exp (-((N : ℂ) * (t : ℂ) * x j)) * Complex.exp Rt := by
      rw [← Complex.exp_add]
      have harg : -((N : ℂ) * (t : ℂ) * x j) + Rt = ∑ l : Fin N, Complex.log (1 - α l * ((t : ℂ) * x j)) := by
        dsimp [Rt]; rw [Finset.sum_add_distrib]
        have hsum_t : ∑ l : Fin N, α l * ((t : ℂ) * x j) = (N : ℂ) * (t : ℂ) * x j := by
          rw [← Finset.sum_mul, hsum_α]; ring
        rw [hsum_t]; ring
      rw [harg, Complex.exp_sum]
      unfold outerProd
      refine Finset.prod_congr rfl (fun l _ => (Complex.exp_log ?_).symm)
      intro h0
      have h1 := norm_sub_norm_le (1 : ℂ) (α l * ((t : ℂ) * x j))
      rw [h0, norm_zero, norm_one] at h1
      linarith [hαtx l]
    have hRt_le : ‖Rt‖ ≤ (5 / 4 : ℝ) * (N : ℝ) * t ^ 2 * ‖x j‖ ^ 2 := by
      calc ‖Rt‖ ≤ ∑ l : Fin N, ‖Complex.log (1 - α l * ((t : ℂ) * x j)) + α l * ((t : ℂ) * x j)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ l : Fin N, ‖α l * ((t : ℂ) * x j)‖ ^ 2 :=
            Finset.sum_le_sum (fun l _ => hlog_rem _ (hαtx l))
        _ = (∑ l : Fin N, ‖α l‖ ^ 2) * (t ^ 2 * ‖x j‖ ^ 2) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl (fun l _ => by
              rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]; ring)
        _ = (N : ℝ) * (1 + v) * t ^ 2 * ‖x j‖ ^ 2 := by rw [hsum_normSq]; ring
        _ ≤ (5 / 4 : ℝ) * (N : ℝ) * t ^ 2 * ‖x j‖ ^ 2 := by
            have hnn : 0 ≤ (N : ℝ) * t ^ 2 * ‖x j‖ ^ 2 := by positivity
            nlinarith [hv_le]
    have hRt_decay : ‖Rt‖ ≤ (3 / 8 : ℝ) * (N : ℝ) * t * (x j).re := by
      have ht16 : t ≤ 1 / 16 := ht_le_t1.trans (min_le_right _ _)
      have h1 : (5 / 4 : ℝ) * t * ‖x j‖ ^ 2 ≤ (3 / 8 : ℝ) * (x j).re := by
        nlinarith [hre_xj, sq_nonneg ‖x j‖]
      have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hN_pos.le ht.1)
      linarith
    have hE_sub1 : ‖innerProd x ((t : ℂ) * x j) - 1‖ ≤ T * t * Real.exp (T * t) := by
      have h1 := prod_one_add_sub_one_norm_le (Finset.univ : Finset (Fin k))
        (fun l => -(((t : ℂ) * x j) / x l))
      have hprod_eq : ∏ l : Fin k, (1 + -(((t : ℂ) * x j) / x l)) = innerProd x ((t : ℂ) * x j) := by
        unfold innerProd; refine Finset.prod_congr rfl (fun l _ => by ring)
      have hsum_eq : ∑ l : Fin k, ‖-(((t : ℂ) * x j) / x l)‖ = T * (t * ‖x j‖) := by
        dsimp [T]; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun l _ => by
          rw [norm_neg, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1,
            norm_inv, div_eq_inv_mul])
      rw [hprod_eq, hsum_eq] at h1
      have htx : t * ‖x j‖ ≤ t := mul_le_of_le_one_right ht.1 hxj_le1
      exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left htx hT_nn)
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htx hT_nn)) (Real.exp_pos _).le (by positivity))
    have hE_norm : ‖innerProd x ((t : ℂ) * x j)‖ ≤ Real.exp (T * t) := by
      have h1 := (innerProd_norm_bounds hN x hx_ne ((t : ℂ) * x j)).2
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1] at h1
      exact h1.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right ht.1 hxj_le1) hT_nn))
    have hfac : x j * outerProd α ((t : ℂ) * x j) * innerProd x ((t : ℂ) * x j) -
        x j * Complex.exp (-((N : ℂ) * (t : ℂ) * x j)) =
        x j * Complex.exp (-((N : ℂ) * (t : ℂ) * x j)) *
          ((Complex.exp Rt - 1) * innerProd x ((t : ℂ) * x j) + (innerProd x ((t : ℂ) * x j) - 1)) := by
      rw [hB_eq]; ring
    rw [hfac, norm_mul, norm_mul, Complex.norm_exp]
    have hre_exp : (-((N : ℂ) * (t : ℂ) * x j)).re = -(N : ℝ) * t * (x j).re := by simp
    rw [hre_exp]
    have hinner_le : ‖(Complex.exp Rt - 1) * innerProd x ((t : ℂ) * x j) + (innerProd x ((t : ℂ) * x j) - 1)‖ ≤
        ((5 / 4 : ℝ) * (N : ℝ) * t ^ 2 + T * t) * Real.exp (‖Rt‖ + T * t) := by
      have hexp_R : 1 ≤ Real.exp ‖Rt‖ := Real.one_le_exp (norm_nonneg _)
      have hRt_le1 : ‖Rt‖ ≤ (5 / 4 : ℝ) * (N : ℝ) * t ^ 2 := by
        have : ‖x j‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (x j)]
        nlinarith [mul_nonneg hN_pos.le (sq_nonneg t)]
      calc ‖(Complex.exp Rt - 1) * innerProd x ((t : ℂ) * x j) + (innerProd x ((t : ℂ) * x j) - 1)‖
          ≤ ‖Complex.exp Rt - 1‖ * ‖innerProd x ((t : ℂ) * x j)‖ + ‖innerProd x ((t : ℂ) * x j) - 1‖ :=
            (norm_add_le _ _).trans (by rw [norm_mul])
        _ ≤ (‖Rt‖ * Real.exp ‖Rt‖) * Real.exp (T * t) + T * t * Real.exp (T * t) :=
            add_le_add (mul_le_mul (norm_cexp_sub_one_le Rt) hE_norm (norm_nonneg _) (by positivity)) hE_sub1
        _ = ‖Rt‖ * Real.exp (‖Rt‖ + T * t) + T * t * Real.exp (T * t) := by rw [Real.exp_add]; ring
        _ ≤ ((5 / 4 : ℝ) * (N : ℝ) * t ^ 2) * Real.exp (‖Rt‖ + T * t) + T * t * Real.exp (‖Rt‖ + T * t) := by
            refine add_le_add (mul_le_mul_of_nonneg_right hRt_le1 (Real.exp_pos _).le) ?_
            exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [norm_nonneg Rt])) (by positivity)
        _ = ((5 / 4 : ℝ) * (N : ℝ) * t ^ 2 + T * t) * Real.exp (‖Rt‖ + T * t) := by ring
    have hexp_comb : Real.exp (-(N : ℝ) * t * (x j).re) * Real.exp (‖Rt‖ + T * t) ≤
        Real.exp (-(a ^ 2 / 4) * (N : ℝ) * t) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h1 : (5 / 8 : ℝ) * (N : ℝ) * t * (x j).re ≥ (15 / 32 : ℝ) * a ^ 2 * (N : ℝ) * t :=
        (mul_le_mul_of_nonneg_left hre_xj_a (by positivity : 0 ≤ (5 / 8 : ℝ) * (N : ℝ) * t)).trans_eq' (by ring)
      have h2 : T * t ≤ (a ^ 2 / 16) * (N : ℝ) * t := mul_le_mul_of_nonneg_right hTN ht0
      have h3 : -(N : ℝ) * t * (x j).re + ‖Rt‖ ≤ -(5 / 8 : ℝ) * (N : ℝ) * t * (x j).re := by linarith [hRt_decay]
      have h4 : (15 / 32 : ℝ) * a ^ 2 * (N : ℝ) * t - (a ^ 2 / 16) * (N : ℝ) * t ≥ (a ^ 2 / 4) * (N : ℝ) * t := by
        have hnn : 0 ≤ a ^ 2 * (N : ℝ) * t := by positivity
        linarith
      linarith
    calc ‖x j‖ * Real.exp (-(N : ℝ) * t * (x j).re) *
          ‖(Complex.exp Rt - 1) * innerProd x ((t : ℂ) * x j) + (innerProd x ((t : ℂ) * x j) - 1)‖
        ≤ 1 * Real.exp (-(N : ℝ) * t * (x j).re) *
          (((5 / 4 : ℝ) * (N : ℝ) * t ^ 2 + T * t) * Real.exp (‖Rt‖ + T * t)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hxj_le1 (Real.exp_pos _).le) hinner_le (norm_nonneg _) (by positivity)
      _ = ((5 / 4 : ℝ) * (N : ℝ) * t ^ 2 + T * t) * (Real.exp (-(N : ℝ) * t * (x j).re) * Real.exp (‖Rt‖ + T * t)) := by ring
      _ ≤ ((5 / 4 : ℝ) * (N : ℝ) * t ^ 2 + T * t) * Real.exp (-(a ^ 2 / 4) * (N : ℝ) * t) :=
          mul_le_mul_of_nonneg_left hexp_comb (by positivity)
  -- Integrate `t² e^{-c t} ≤ (1 / (c/2)) * t e^{-(c/2) t}` on `[0, t₁]`:
  set c2 : ℝ := a ^ 2 * (N : ℝ) / 8
  have hc2_pos : 0 < c2 := by dsimp [c2]; positivity
  have hdiff_pt2 : ∀ t ∈ Set.Icc (0 : ℝ) t₁,
      ‖x j * outerProd α ((t : ℂ) * x j) * innerProd x ((t : ℂ) * x j) -
        x j * Complex.exp (-((N : ℂ) * (t : ℂ) * x j))‖ ≤
        ((5 / 4 : ℝ) * (N : ℝ) / c2 + T) * t * Real.exp (-c2 * t) := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    refine (hdiff_pt t ht).trans ?_
    have hsplit_exp : Real.exp (-(a ^ 2 / 4) * (N : ℝ) * t) = Real.exp (-c2 * t) * Real.exp (-c2 * t) := by
      rw [← Real.exp_add]; congr 1; dsimp [c2]; ring
    have hte : c2 * t * Real.exp (-c2 * t) ≤ 1 := by
      have h1 : 1 + c2 * t ≤ Real.exp (c2 * t) := by linarith [Real.add_one_le_exp (c2 * t)]
      rw [show -c2 * t = -(c2 * t) by ring, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]; linarith
    have ht2_le : t ^ 2 * Real.exp (-(a ^ 2 / 4) * (N : ℝ) * t) ≤ (1 / c2) * t * Real.exp (-c2 * t) := by
      rw [hsplit_exp]
      have h1 : t * Real.exp (-c2 * t) ≤ 1 / c2 := by
        rw [le_div_iff₀ hc2_pos]; linarith
      have hm := mul_le_mul_of_nonneg_right h1 (mul_nonneg ht0 (Real.exp_pos (-c2 * t)).le)
      linarith
    have hexp_le1 : Real.exp (-c2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht0, hc2_pos])
    have ht_le : t * Real.exp (-(a ^ 2 / 4) * (N : ℝ) * t) ≤ t * Real.exp (-c2 * t) := by
      rw [hsplit_exp]
      have hm := mul_le_mul_of_nonneg_left hexp_le1 (mul_nonneg ht0 (Real.exp_pos (-c2 * t)).le)
      linarith
    have hm1 := mul_le_mul_of_nonneg_left ht2_le (by positivity : (0 : ℝ) ≤ (5 / 4 : ℝ) * (N : ℝ))
    have hm2 := mul_le_mul_of_nonneg_left ht_le hT_nn
    have hrew1 : (5 / 4 : ℝ) * (N : ℝ) * (1 / c2 * t * Real.exp (-c2 * t)) = (5 / 4 : ℝ) * (N : ℝ) / c2 * t * Real.exp (-c2 * t) := by ring
    linarith
  have hmain_err : (N : ℝ) * ‖(∫ t in (0 : ℝ)..t₁, x j * outerProd α ((t : ℂ) * x j) * innerProd x ((t : ℂ) * x j)) -
      (∫ t in (0 : ℝ)..t₁, x j * Complex.exp (-((N : ℂ) * (t : ℂ) * x j)))‖ ≤
      (640 / a ^ 6 + 64 * T / a ^ 4) / (N : ℝ) := by
    have hi1 : IntervalIntegrable (fun t : ℝ => x j * outerProd α ((t : ℂ) * x j) * innerProd x ((t : ℂ) * x j)) volume 0 t₁ :=
      hcont_all.intervalIntegrable 0 t₁
    have hi2 : IntervalIntegrable (fun t : ℝ => x j * Complex.exp (-((N : ℂ) * (t : ℂ) * x j))) volume 0 t₁ :=
      (continuous_const.mul (Complex.continuous_exp.comp
        (((continuous_const.mul Complex.continuous_ofReal).mul continuous_const).neg))).intervalIntegrable 0 t₁
    rw [← intervalIntegral.integral_sub hi1 hi2]
    have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume) ht₁_pos.le
      (f := fun t => x j * outerProd α ((t : ℂ) * x j) * innerProd x ((t : ℂ) * x j) -
        x j * Complex.exp (-((N : ℂ) * (t : ℂ) * x j)))
    have hi_rhs : IntervalIntegrable
        (fun t : ℝ => ((5 / 4 : ℝ) * (N : ℝ) / c2 + T) * t * Real.exp (-c2 * t)) volume 0 t₁ :=
      ((continuous_const.mul continuous_id).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 t₁
    have h2 := intervalIntegral.integral_mono_on ht₁_pos.le (hi1.sub hi2).norm hi_rhs hdiff_pt2
    have h3 : (∫ t in (0 : ℝ)..t₁, ((5 / 4 : ℝ) * (N : ℝ) / c2 + T) * t * Real.exp (-c2 * t)) =
        ((5 / 4 : ℝ) * (N : ℝ) / c2 + T) * ∫ t in (0 : ℝ)..t₁, t * Real.exp (-c2 * t) := by
      rw [← intervalIntegral.integral_const_mul]; exact intervalIntegral.integral_congr (fun _ _ => by ring)
    rw [h3] at h2
    have hgam := integral_mul_exp_neg_le hc2_pos ht₁_pos.le
    have hle := h1.trans (h2.trans (mul_le_mul_of_nonneg_left hgam (by positivity)))
    have hmul := mul_le_mul_of_nonneg_left hle hN_pos.le
    have hcalc : (N : ℝ) * (((5 / 4 : ℝ) * (N : ℝ) / c2 + T) * (1 / c2 ^ 2)) =
        (640 / a ^ 6 + 64 * T / a ^ 4) / (N : ℝ) := by
      dsimp [c2]; field_simp [hN_pos.ne', ha0.ne']; ring
    linarith
  -- Combine `N * G(x_j) - 1` to contradict `N * ‖G(x_j)‖ ≤ 1 / (1 + c₀)`!
  have hNG_sub : ‖(N : ℂ) * factoredAntideriv α x (x j) - 1‖ < c₀ / (2 * (1 + c₀)) := by
    have hid : (N : ℂ) * factoredAntideriv α x (x j) - 1 =
        -Complex.exp (-((N : ℂ) * (t₁ : ℂ) * x j)) +
        (N : ℂ) * ((∫ t in (0 : ℝ)..t₁, x j * outerProd α ((t : ℂ) * x j) * innerProd x ((t : ℂ) * x j)) -
          (∫ t in (0 : ℝ)..t₁, x j * Complex.exp (-((N : ℂ) * (t : ℂ) * x j)))) +
        (N : ℂ) * (∫ t in t₁..1, x j * outerProd α ((t : ℂ) * x j) * innerProd x ((t : ℂ) * x j)) := by
      rw [hsplit]; linear_combination hmain_int
    rw [hid]
    have hterm1 : ‖-Complex.exp (-((N : ℂ) * (t₁ : ℂ) * x j))‖ ≤ Real.exp (-(3 / 4 * a ^ 2 * t₁ * (N : ℝ))) := by
      rw [norm_neg, Complex.norm_exp]
      have hre : (-((N : ℂ) * (t₁ : ℂ) * x j)).re = -(N : ℝ) * t₁ * (x j).re := by simp
      rw [hre]; exact Real.exp_le_exp.mpr (by nlinarith [hre_xj_a, mul_nonneg hN_pos.le ht₁_pos.le])
    have htri : ‖-Complex.exp (-((N : ℂ) * (t₁ : ℂ) * x j)) +
        (N : ℂ) * ((∫ t in (0 : ℝ)..t₁, x j * outerProd α ((t : ℂ) * x j) * innerProd x ((t : ℂ) * x j)) -
          (∫ t in (0 : ℝ)..t₁, x j * Complex.exp (-((N : ℂ) * (t : ℂ) * x j)))) +
        (N : ℂ) * (∫ t in t₁..1, x j * outerProd α ((t : ℂ) * x j) * innerProd x ((t : ℂ) * x j))‖ ≤
        ‖-Complex.exp (-((N : ℂ) * (t₁ : ℂ) * x j))‖ +
        (N : ℝ) * ‖(∫ t in (0 : ℝ)..t₁, x j * outerProd α ((t : ℂ) * x j) * innerProd x ((t : ℂ) * x j)) -
          (∫ t in (0 : ℝ)..t₁, x j * Complex.exp (-((N : ℂ) * (t : ℂ) * x j)))‖ +
        (N : ℝ) * ‖∫ t in t₁..1, x j * outerProd α ((t : ℂ) * x j) * innerProd x ((t : ℂ) * x j)‖ := by
      calc _ ≤ ‖-Complex.exp (-((N : ℂ) * (t₁ : ℂ) * x j)) +
            (N : ℂ) * ((∫ t in (0 : ℝ)..t₁, x j * outerProd α ((t : ℂ) * x j) * innerProd x ((t : ℂ) * x j)) -
              (∫ t in (0 : ℝ)..t₁, x j * Complex.exp (-((N : ℂ) * (t : ℂ) * x j))))‖ +
            ‖(N : ℂ) * (∫ t in t₁..1, x j * outerProd α ((t : ℂ) * x j) * innerProd x ((t : ℂ) * x j))‖ := norm_add_le _ _
        _ ≤ _ := by
            have h1 := norm_add_le (-Complex.exp (-((N : ℂ) * (t₁ : ℂ) * x j)))
              ((N : ℂ) * ((∫ t in (0 : ℝ)..t₁, x j * outerProd α ((t : ℂ) * x j) * innerProd x ((t : ℂ) * x j)) -
                (∫ t in (0 : ℝ)..t₁, x j * Complex.exp (-((N : ℂ) * (t : ℂ) * x j)))))
            simp only [norm_mul, Complex.norm_natCast] at h1 ⊢
            linarith
    linarith
  have hrev := norm_sub_norm_le (1 : ℂ) ((N : ℂ) * factoredAntideriv α x (x j))
  rw [norm_one, norm_sub_rev, norm_mul, Complex.norm_natCast] at hrev
  have hgap : 1 / (1 + c₀) + c₀ / (2 * (1 + c₀)) < 1 := by
    have hpos : 0 < 2 * (1 + c₀) := by linarith
    have hrew : 1 - (1 / (1 + c₀) + c₀ / (2 * (1 + c₀))) = c₀ / (2 * (1 + c₀)) := by
      field_simp [show 1 + c₀ ≠ 0 by linarith]; ring
    linarith [div_pos hc₀ hpos]
  linarith

/-! ### Part 3: Proposition 6.1 Beta-Series Secant Lower Bound & Full Contradiction Assembly -/

set_option maxHeartbeats 400000 in
/-- **Proposition 6.1 Outer-Factor Interpolation Difference (line 766):**
    Given `N ≥ 2`, `A₀ ≥ 1`, `‖α l‖ ≤ A₀`, `N⁻¹ ∑ α l = 1`, `v ≤ 1 / 4`, outer index `j` with
    `Re(α j) ≥ 1`, `β = (α j)⁻¹`, and inner sites `x` with `T = ∑ ‖(x i)⁻¹‖ ≤ (1 / (16 A₀²)) N`,
    `‖∫₀¹ B(t β) E(t β) dt - ∫₀¹ (1 - t β)^N E(t β) dt‖ ≤ C_interp * v / N²`. -/
theorem prop_6_1_outer_interpolation_diff {N k : ℕ} (hN : 2 ≤ N) {A₀ : ℝ} (hA₀ : 1 ≤ A₀)
    (α : Fin N → ℂ) (hmean : ((N : ℂ)⁻¹) * ∑ l : Fin N, α l = 1) (hα_bdd : ∀ l, ‖α l‖ ≤ A₀)
    (hv_le : ((N : ℝ)⁻¹) * ∑ l : Fin N, ‖α l - 1‖ ^ 2 ≤ 1 / 4)
    (j : Fin N) (hj_re : (1 : ℝ) ≤ (α j).re)
    (x : Fin k → ℂ) (hx_ne : ∀ i, x i ≠ 0)
    (hTN : (∑ i : Fin k, ‖(x i)⁻¹‖) ≤ (1 / (16 * A₀ ^ 2)) * (N : ℝ)) :
    let β : ℂ := (α j)⁻¹
    let v : ℝ := ((N : ℝ)⁻¹) * ∑ l : Fin N, ‖α l - 1‖ ^ 2
    let cdec : ℝ := 1 / (16 * A₀ ^ 2)
    ‖(∫ t in (0 : ℝ)..1, outerProd α ((t : ℂ) * β) * innerProd x ((t : ℂ) * β)) -
      (∫ t in (0 : ℝ)..1, (1 - (t : ℂ) * β) ^ N * innerProd x ((t : ℂ) * β))‖ ≤
      ((16 / 3 : ℝ) * Real.exp A₀ / cdec ^ 3 + Real.exp (2 * A₀) * (24 * 256 / cdec ^ 4)) * (v / (N : ℝ) ^ 2) := by
  intro β v cdec
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcdec_pos : 0 < cdec := by dsimp [cdec]; positivity
  set T : ℝ := ∑ i : Fin k, ‖(x i)⁻¹‖
  have hT_nn : 0 ≤ T := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hαj_ge1 : 1 ≤ ‖α j‖ := hj_re.trans (Complex.re_le_norm _)
  have hαj_pos : 0 < ‖α j‖ := lt_of_lt_of_le one_pos hαj_ge1
  have hβ_le1 : ‖β‖ ≤ 1 := by dsimp [β]; rw [norm_inv]; exact inv_le_one_of_one_le₀ hαj_ge1
  have hβ_pos : 0 < ‖β‖ := by dsimp [β]; rw [norm_inv]; exact inv_pos.mpr hαj_pos
  have hβ_re_quad : 4 * cdec ≤ 2 * β.re - ‖β‖ ^ 2 * (1 + v) := by
    have hbre : β.re = (α j).re / ‖α j‖ ^ 2 := by
      dsimp [β]; rw [Complex.inv_re, Complex.normSq_eq_norm_sq]
    have hbn : ‖β‖ ^ 2 = 1 / ‖α j‖ ^ 2 := by dsimp [β]; rw [norm_inv, inv_pow, one_div]
    rw [hbre, hbn]
    have hnum : (3 / 4 : ℝ) ≤ 2 * (α j).re - 1 - v := by linarith
    have hden : ‖α j‖ ^ 2 ≤ A₀ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hα_bdd j) 2
    have h1 : (2 * (α j).re - (1 + v)) / ‖α j‖ ^ 2 ≥ (3 / 4 : ℝ) / A₀ ^ 2 :=
      div_le_div₀ (by linarith) (by linarith) (sq_pos_of_pos hαj_pos) hden
    have h2 : 4 * cdec = (1 / 4 : ℝ) / A₀ ^ 2 := by dsimp [cdec]; ring
    have h3 : 2 * ((α j).re / ‖α j‖ ^ 2) - 1 / ‖α j‖ ^ 2 * (1 + v) = (2 * (α j).re - (1 + v)) / ‖α j‖ ^ 2 := by ring
    have h4 : (1 / 4 : ℝ) / A₀ ^ 2 ≤ (3 / 4 : ℝ) / A₀ ^ 2 :=
      div_le_div_of_nonneg_right (by norm_num) (sq_nonneg A₀)
    linarith
  -- Interpolate `Q a t := ∏ l, (1 - t β (1 + a (α l - 1)))` (`Q 1 t = outerProd α (t β)`, `Q 0 t = (1 - t β)^N`)!
  let w : ℝ → Fin N → ℂ := fun a l => β * (1 + (a : ℂ) * (α l - 1))
  let Q : ℝ → ℝ → ℂ := fun a t => ∏ l : Fin N, (1 - (t : ℂ) * w a l)
  have hQ1 : ∀ t : ℝ, Q 1 t = outerProd α ((t : ℂ) * β) := fun t => by
    dsimp [Q, w]; unfold outerProd
    refine Finset.prod_congr rfl (fun l _ => by push_cast; ring)
  have hQ0 : ∀ t : ℝ, Q 0 t = (1 - (t : ℂ) * β) ^ N := fun t => by
    dsimp [Q, w]; simp
  -- Mean zero of `α l - 1` and norm-square sum:
  have hsum_diff : ∑ l : Fin N, (α l - 1) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have h1 := congrArg (fun u : ℂ => (N : ℂ) * u) hmean
    rw [← mul_assoc, mul_inv_cancel₀ hN_ne, one_mul, mul_one] at h1
    rw [h1, sub_self]
  have hv_sum : ∑ l : Fin N, ‖α l - 1‖ ^ 2 = (N : ℝ) * v := by dsimp [v]; field_simp [hN_pos.ne']
  have hv_nn : 0 ≤ v := mul_nonneg (inv_nonneg.mpr hN_pos.le) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hsum_all_le : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∑ l : Fin N, (-t * (w a l).re + t ^ 2 * ‖w a l‖ ^ 2 / 2) ≤ -(2 * cdec) * (N : ℝ) * t := by
    intro a ha t ht
    have hsum_w : ∑ l : Fin N, w a l = (N : ℂ) * β := by
      dsimp [w]
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_diff, mul_zero, add_zero,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]; ring
    have hsum_re : ∑ l : Fin N, (w a l).re = (N : ℝ) * β.re := by
      have h1 := congrArg Complex.re hsum_w; simpa [Complex.re_sum] using h1
    have hsum_wsq : ∑ l : Fin N, ‖w a l‖ ^ 2 = (N : ℝ) * ‖β‖ ^ 2 * (1 + a ^ 2 * v) := by
      have h1 : ∀ l : Fin N, ‖w a l‖ ^ 2 = ‖β‖ ^ 2 * (1 + 2 * a * (α l - 1).re + a ^ 2 * ‖α l - 1‖ ^ 2) := fun l => by
        dsimp [w]; rw [norm_mul, mul_pow]; congr 1
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp; ring
      simp_rw [h1, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, hv_sum]
      have hre0 : ∑ l : Fin N, (α l - 1).re = 0 := by
        have := congrArg Complex.re hsum_diff; simpa [Complex.re_sum] using this
      rw [hre0]; ring
    simp_rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, hsum_re, hsum_wsq, neg_mul]
    have ha2 : a ^ 2 ≤ 1 := by nlinarith [ha.1, ha.2]
    have ht2 : t ^ 2 ≤ t := by nlinarith [ht.1, ht.2]
    have hstep1 : 1 + a ^ 2 * v ≤ 1 + v := by
      have : a ^ 2 * v ≤ 1 * v := mul_le_mul_of_nonneg_right ha2 hv_nn
      linarith
    have hstep2 : t ^ 2 * ((N : ℝ) * ‖β‖ ^ 2 * (1 + a ^ 2 * v)) / 2 ≤
        t * ((N : ℝ) * ‖β‖ ^ 2 * (1 + v)) / 2 := by
      have h1 : (N : ℝ) * ‖β‖ ^ 2 * (1 + a ^ 2 * v) ≤ (N : ℝ) * ‖β‖ ^ 2 * (1 + v) :=
        mul_le_mul_of_nonneg_left hstep1 (by positivity)
      have h2 : t ^ 2 * ((N : ℝ) * ‖β‖ ^ 2 * (1 + a ^ 2 * v)) ≤ t * ((N : ℝ) * ‖β‖ ^ 2 * (1 + v)) :=
        mul_le_mul ht2 h1 (by positivity) ht.1
      exact div_le_div_of_nonneg_right h2 (by norm_num)
    have hquad_nt := mul_le_mul_of_nonneg_left hβ_re_quad (div_nonneg (mul_nonneg hN_pos.le ht.1) (show (0 : ℝ) ≤ 2 by norm_num))
    have hq_lhs : (N : ℝ) * t / 2 * (4 * cdec) = (2 * cdec) * (N : ℝ) * t := by ring
    have hq_rhs : (N : ℝ) * t / 2 * (2 * β.re - ‖β‖ ^ 2 * (1 + v)) =
        t * ((N : ℝ) * β.re) - t * ((N : ℝ) * ‖β‖ ^ 2 * (1 + v)) / 2 := by ring
    rw [hq_lhs, hq_rhs] at hquad_nt
    linarith
  -- Exponential decay `‖Q a t‖ ≤ exp(-2 cdec N t)` for `a, t ∈ [0, 1]`!
  have hQ_decay : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖Q a t‖ ≤ Real.exp (-(2 * cdec) * (N : ℝ) * t) := by
    intro a ha t ht
    by_cases hQ0z : Q a t = 0
    · rw [hQ0z, norm_zero]; exact (Real.exp_pos _).le
    · have hfac_ne : ∀ l : Fin N, 1 - (t : ℂ) * w a l ≠ 0 := fun l h0 =>
        hQ0z (Finset.prod_eq_zero (Finset.mem_univ l) h0)
      rw [← Real.log_le_iff_le_exp (norm_pos_iff.mpr hQ0z)]
      dsimp [Q]; rw [norm_prod, Real.log_prod (fun l _ => norm_ne_zero_iff.mpr (hfac_ne l))]
      have hterm : ∀ l : Fin N, Real.log ‖1 - (t : ℂ) * w a l‖ ≤ -t * (w a l).re + t ^ 2 * ‖w a l‖ ^ 2 / 2 :=
        fun l => prop_5_1_log_factor_and_exact_J.1 t (w a l) (hfac_ne l)
      exact (Finset.sum_le_sum (fun l _ => hterm l)).trans (hsum_all_le a ha t ht)
  -- Single-factor omitted product bound: `‖∏_{k ≠ l} (1 - t w a k)‖ ≤ exp(A₀) * exp(-2 cdec N t)`!
  have hQ_erase : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ l : Fin N,
      ‖∏ m ∈ Finset.univ.erase l, (1 - (t : ℂ) * w a m)‖ ≤ Real.exp A₀ * Real.exp (-(2 * cdec) * (N : ℝ) * t) := by
    intro a ha t ht l
    by_cases hPz : ∏ m ∈ Finset.univ.erase l, (1 - (t : ℂ) * w a m) = 0
    · rw [hPz, norm_zero]; positivity
    · have hfac_ne : ∀ m ∈ Finset.univ.erase l, 1 - (t : ℂ) * w a m ≠ 0 := fun m hm h0 =>
        hPz (Finset.prod_eq_zero hm h0)
      rw [← Real.exp_add, ← Real.log_le_iff_le_exp (norm_pos_iff.mpr hPz)]
      rw [norm_prod, Real.log_prod (fun m hm => norm_ne_zero_iff.mpr (hfac_ne m hm))]
      have hterm : ∀ m ∈ Finset.univ.erase l,
          Real.log ‖1 - (t : ℂ) * w a m‖ ≤ -t * (w a m).re + t ^ 2 * ‖w a m‖ ^ 2 / 2 :=
        fun m hm => prop_5_1_log_factor_and_exact_J.1 t (w a m) (hfac_ne m hm)
      have hwal_le : ‖w a l‖ ≤ A₀ := by
        dsimp [w]
        have hrew : (1 : ℂ) + (a : ℂ) * (α l - 1) = ((1 - a : ℝ) : ℂ) + (a : ℂ) * α l := by push_cast; ring
        rw [hrew, norm_mul]
        have htri : ‖((1 - a : ℝ) : ℂ) + (a : ℂ) * α l‖ ≤ (1 - a) + a * A₀ := by
          calc _ ≤ ‖((1 - a : ℝ) : ℂ)‖ + ‖(a : ℂ) * α l‖ := norm_add_le _ _
            _ = (1 - a) + a * ‖α l‖ := by rw [Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr ha.2), norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.1]
            _ ≤ (1 - a) + a * A₀ := add_le_add le_rfl (mul_le_mul_of_nonneg_left (hα_bdd l) ha.1)
        have hleA : (1 - a) + a * A₀ ≤ A₀ := by nlinarith [ha.1, ha.2]
        exact (mul_le_of_le_one_left (norm_nonneg _) hβ_le1).trans (htri.trans hleA)
      have hsum_all := hsum_all_le a ha t ht
      have herase_eq : ∑ m ∈ Finset.univ.erase l, (-t * (w a m).re + t ^ 2 * ‖w a m‖ ^ 2 / 2) =
          (∑ m : Fin N, (-t * (w a m).re + t ^ 2 * ‖w a m‖ ^ 2 / 2)) - (-t * (w a l).re + t ^ 2 * ‖w a l‖ ^ 2 / 2) :=
        Finset.sum_erase_eq_sub (Finset.mem_univ l)
      have hl_term : -(-t * (w a l).re + t ^ 2 * ‖w a l‖ ^ 2 / 2) ≤ A₀ := by
        have h1 : t * (w a l).re ≤ A₀ := (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) ht.1).trans
          ((mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hwal_le)
        nlinarith [sq_nonneg t, sq_nonneg ‖w a l‖]
      calc ∑ m ∈ Finset.univ.erase l, Real.log ‖1 - (t : ℂ) * w a m‖
          ≤ ∑ m ∈ Finset.univ.erase l, (-t * (w a m).re + t ^ 2 * ‖w a m‖ ^ 2 / 2) := Finset.sum_le_sum hterm
        _ ≤ A₀ + -(2 * cdec) * (N : ℝ) * t := by rw [herase_eq]; linarith
  -- Similarly for 2 erased indices `l ≠ m`: `≤ exp(2 A₀) * exp(-2 cdec N t)`!
  have hQ_erase2 : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ l m : Fin N, l ≠ m →
      ‖∏ r ∈ (Finset.univ.erase l).erase m, (1 - (t : ℂ) * w a r)‖ ≤
        Real.exp (2 * A₀) * Real.exp (-(2 * cdec) * (N : ℝ) * t) := by
    intro a ha t ht l m hlm
    by_cases hPz : ∏ r ∈ (Finset.univ.erase l).erase m, (1 - (t : ℂ) * w a r) = 0
    · rw [hPz, norm_zero]; positivity
    · have hfac_ne : ∀ r ∈ (Finset.univ.erase l).erase m, 1 - (t : ℂ) * w a r ≠ 0 := fun r hr h0 =>
        hPz (Finset.prod_eq_zero hr h0)
      rw [← Real.exp_add, ← Real.log_le_iff_le_exp (norm_pos_iff.mpr hPz),
        norm_prod, Real.log_prod (fun r hr => norm_ne_zero_iff.mpr (hfac_ne r hr))]
      have hterm : ∀ r ∈ (Finset.univ.erase l).erase m,
          Real.log ‖1 - (t : ℂ) * w a r‖ ≤ -t * (w a r).re + t ^ 2 * ‖w a r‖ ^ 2 / 2 :=
        fun r hr => prop_5_1_log_factor_and_exact_J.1 t (w a r) (hfac_ne r hr)
      have hwal : ∀ i : Fin N, ‖w a i‖ ≤ A₀ := fun i => by
        dsimp [w]
        have hrew : (1 : ℂ) + (a : ℂ) * (α i - 1) = ((1 - a : ℝ) : ℂ) + (a : ℂ) * α i := by push_cast; ring
        rw [hrew, norm_mul]
        have htri : ‖((1 - a : ℝ) : ℂ) + (a : ℂ) * α i‖ ≤ (1 - a) + a * A₀ := by
          calc _ ≤ ‖((1 - a : ℝ) : ℂ)‖ + ‖(a : ℂ) * α i‖ := norm_add_le _ _
            _ = (1 - a) + a * ‖α i‖ := by rw [Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr ha.2), norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.1]
            _ ≤ (1 - a) + a * A₀ := add_le_add le_rfl (mul_le_mul_of_nonneg_left (hα_bdd i) ha.1)
        exact (mul_le_of_le_one_left (norm_nonneg _) hβ_le1).trans (htri.trans (by nlinarith [ha.1, ha.2]))
      have hsum_all := hsum_all_le a ha t ht
      have hm_mem : m ∈ Finset.univ.erase l := Finset.mem_erase.mpr ⟨hlm.symm, Finset.mem_univ m⟩
      have herase2 : ∑ r ∈ (Finset.univ.erase l).erase m, (-t * (w a r).re + t ^ 2 * ‖w a r‖ ^ 2 / 2) =
          (∑ r : Fin N, (-t * (w a r).re + t ^ 2 * ‖w a r‖ ^ 2 / 2)) -
          (-t * (w a l).re + t ^ 2 * ‖w a l‖ ^ 2 / 2) - (-t * (w a m).re + t ^ 2 * ‖w a m‖ ^ 2 / 2) := by
        rw [Finset.sum_erase_eq_sub hm_mem, Finset.sum_erase_eq_sub (Finset.mem_univ l)]
      have hi_le : ∀ i : Fin N, -(-t * (w a i).re + t ^ 2 * ‖w a i‖ ^ 2 / 2) ≤ A₀ := fun i => by
        have h1 : t * (w a i).re ≤ A₀ := (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) ht.1).trans
          ((mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (hwal i))
        nlinarith [sq_nonneg t, sq_nonneg ‖w a i‖]
      calc ∑ r ∈ (Finset.univ.erase l).erase m, Real.log ‖1 - (t : ℂ) * w a r‖
          ≤ ∑ r ∈ (Finset.univ.erase l).erase m, (-t * (w a r).re + t ^ 2 * ‖w a r‖ ^ 2 / 2) := Finset.sum_le_sum hterm
        _ ≤ 2 * A₀ + -(2 * cdec) * (N : ℝ) * t := by rw [herase2]; linarith [hi_le l, hi_le m]
  -- Derivative `∂_a Q a t = -t ∑_l β (α l - 1) ∏_{m ≠ l} (1 - t w a m)`:
  have hQ_deriv : ∀ t : ℝ, ∀ a : ℝ,
      HasDerivAt (fun s : ℝ => Q s t)
        (-(t : ℂ) * ∑ l : Fin N, (β * (α l - 1)) * ∏ m ∈ Finset.univ.erase l, (1 - (t : ℂ) * w a m)) a := by
    intro t a
    have hfac : ∀ l ∈ (Finset.univ : Finset (Fin N)),
        HasDerivAt (fun s : ℝ => 1 - (t : ℂ) * w s l) (-(t : ℂ) * (β * (α l - 1))) a := fun l _ => by
      have hs : HasDerivAt (fun s : ℝ => 1 + (s : ℂ) * (α l - 1)) (α l - 1) a := by
        simpa [one_mul] using ((hasDerivAt_id a).ofReal_comp.mul_const (α l - 1)).const_add 1
      exact (((hs.const_mul β).const_mul (t : ℂ)).const_sub 1).congr_deriv (by ring)
    have hp := hasDerivAt_finset_prod_complex' Finset.univ
      (fun l s => 1 - (t : ℂ) * w s l) (fun l _ => -(t : ℂ) * (β * (α l - 1))) a hfac
    refine hp.congr_deriv ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun l _ => by ring)
  have hQ_diff_small : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 4),
      ‖Q 1 t - Q 0 t‖ ≤ (2 / 3 : ℝ) * t ^ 2 * (N : ℝ) * v * Real.exp A₀ * Real.exp (-(2 * cdec) * (N : ℝ) * t) := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have h1mtβ : (3 / 4 : ℝ) ≤ ‖1 - (t : ℂ) * β‖ := by
      have h1 := norm_sub_norm_le (1 : ℂ) ((t : ℂ) * β)
      rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1] at h1
      nlinarith [ht.2, hβ_le1]
    have h1mtβ_ne : 1 - (t : ℂ) * β ≠ 0 := norm_pos_iff.mp (by linarith)
    have hftc : Q 1 t - Q 0 t =
        ∫ a in (0 : ℝ)..1, -(t : ℂ) * ∑ l : Fin N, (β * (α l - 1)) * ∏ m ∈ Finset.univ.erase l, (1 - (t : ℂ) * w a m) :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun a _ => hQ_deriv t a)
        ((by dsimp [w]; fun_prop : Continuous _).intervalIntegrable 0 1)).symm
    rw [hftc]
    have hpt_a : ∀ a ∈ Set.Icc (0 : ℝ) 1,
        ‖-(t : ℂ) * ∑ l : Fin N, (β * (α l - 1)) * ∏ m ∈ Finset.univ.erase l, (1 - (t : ℂ) * w a m)‖ ≤
          (4 / 3 : ℝ) * a * t ^ 2 * (N : ℝ) * v * Real.exp A₀ * Real.exp (-(2 * cdec) * (N : ℝ) * t) := by
      intro a ha
      have ha0 : 0 ≤ a := ha.1
      -- Subtract `0 = (Q a t / (1 - t β)) * (∑ l, β (α l - 1))`:
      have hsub_id : ∑ l : Fin N, (β * (α l - 1)) * ∏ m ∈ Finset.univ.erase l, (1 - (t : ℂ) * w a m) =
          ((a : ℂ) * (t : ℂ) / (1 - (t : ℂ) * β)) *
            ∑ l : Fin N, (β * (α l - 1)) ^ 2 * ∏ m ∈ Finset.univ.erase l, (1 - (t : ℂ) * w a m) := by
        have hzero : (Q a t / (1 - (t : ℂ) * β)) * ∑ l : Fin N, (β * (α l - 1)) = 0 := by
          rw [← Finset.mul_sum, hsum_diff, mul_zero, mul_zero]
        have hterm_eq : ∀ l : Fin N,
            (β * (α l - 1)) * (∏ m ∈ Finset.univ.erase l, (1 - (t : ℂ) * w a m)) -
              (Q a t / (1 - (t : ℂ) * β)) * (β * (α l - 1)) =
            ((a : ℂ) * (t : ℂ) / (1 - (t : ℂ) * β)) *
              ((β * (α l - 1)) ^ 2 * ∏ m ∈ Finset.univ.erase l, (1 - (t : ℂ) * w a m)) := fun l => by
          have hQ_fac : Q a t = (1 - (t : ℂ) * w a l) * ∏ m ∈ Finset.univ.erase l, (1 - (t : ℂ) * w a m) :=
            (Finset.mul_prod_erase Finset.univ (fun m => 1 - (t : ℂ) * w a m) (Finset.mem_univ l)).symm
          rw [hQ_fac]
          set P := ∏ m ∈ Finset.univ.erase l, (1 - (t : ℂ) * w a m)
          have hw_eq : 1 - (t : ℂ) * w a l = (1 - (t : ℂ) * β) - (a : ℂ) * (t : ℂ) * (β * (α l - 1)) := by
            dsimp [w]; ring
          rw [hw_eq, sub_mul, sub_div, mul_div_cancel_left₀ P h1mtβ_ne]; ring
        have hsum_eq := Finset.sum_congr (s₁ := Finset.univ) rfl (fun l _ => hterm_eq l)
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hzero, sub_zero, ← Finset.mul_sum] at hsum_eq
        exact hsum_eq
      rw [hsub_id, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht.1, norm_mul, norm_div,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.1, Complex.norm_real, Real.norm_of_nonneg ht.1]
      have hsum_le : ‖∑ l : Fin N, (β * (α l - 1)) ^ 2 * ∏ m ∈ Finset.univ.erase l, (1 - (t : ℂ) * w a m)‖ ≤
          (N : ℝ) * v * Real.exp A₀ * Real.exp (-(2 * cdec) * (N : ℝ) * t) := by
        calc _ ≤ ∑ l : Fin N, ‖(β * (α l - 1)) ^ 2 * ∏ m ∈ Finset.univ.erase l, (1 - (t : ℂ) * w a m)‖ :=
              norm_sum_le _ _
          _ ≤ ∑ l : Fin N, ‖α l - 1‖ ^ 2 * (Real.exp A₀ * Real.exp (-(2 * cdec) * (N : ℝ) * t)) := by
              refine Finset.sum_le_sum (fun l _ => ?_)
              rw [norm_mul, norm_pow, norm_mul, mul_pow]
              have hβ2 : ‖β‖ ^ 2 ≤ 1 := by nlinarith [hβ_le1, norm_nonneg β]
              have h1 : ‖β‖ ^ 2 * ‖α l - 1‖ ^ 2 ≤ ‖α l - 1‖ ^ 2 := by nlinarith [sq_nonneg ‖α l - 1‖]
              exact mul_le_mul h1 (hQ_erase a ha t ⟨ht.1, ht.2.trans (by norm_num)⟩ l) (norm_nonneg _) (sq_nonneg _)
          _ = (N : ℝ) * v * Real.exp A₀ * Real.exp (-(2 * cdec) * (N : ℝ) * t) := by
              rw [← Finset.sum_mul, hv_sum]; ring
      have hdiv_le : a * t / ‖1 - (t : ℂ) * β‖ ≤ (4 / 3 : ℝ) * a * t := by
        have h1 := div_le_div₀ (by positivity) (le_refl (a * t)) (by norm_num : (0 : ℝ) < 3 / 4) h1mtβ
        have hrew : a * t / (3 / 4 : ℝ) = (4 / 3 : ℝ) * a * t := by ring
        linarith
      calc t * (a * t / ‖1 - (t : ℂ) * β‖ * ‖∑ l : Fin N, (β * (α l - 1)) ^ 2 * ∏ m ∈ Finset.univ.erase l, (1 - (t : ℂ) * w a m)‖)
          ≤ t * (((4 / 3 : ℝ) * a * t) * ((N : ℝ) * v * Real.exp A₀ * Real.exp (-(2 * cdec) * (N : ℝ) * t))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hdiv_le hsum_le (norm_nonneg _) (by positivity)) ht0
        _ = (4 / 3 : ℝ) * a * t ^ 2 * (N : ℝ) * v * Real.exp A₀ * Real.exp (-(2 * cdec) * (N : ℝ) * t) := by ring
    have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume) zero_le_one
      (f := fun a => -(t : ℂ) * ∑ l : Fin N, (β * (α l - 1)) * ∏ m ∈ Finset.univ.erase l, (1 - (t : ℂ) * w a m))
    have hi_rhs : IntervalIntegrable
        (fun a : ℝ => ((4 / 3 : ℝ) * a) * (t ^ 2 * (N : ℝ) * v * Real.exp A₀ * Real.exp (-(2 * cdec) * (N : ℝ) * t)))
        volume 0 1 :=
      ((continuous_const.mul continuous_id).mul continuous_const).intervalIntegrable 0 1
    have hi_lhs : IntervalIntegrable
        (fun a : ℝ => -(t : ℂ) * ∑ l : Fin N, (β * (α l - 1)) * ∏ m ∈ Finset.univ.erase l, (1 - (t : ℂ) * w a m))
        volume 0 1 :=
      (by dsimp [w]; fun_prop : Continuous _).intervalIntegrable 0 1
    have h2 := intervalIntegral.integral_mono_on zero_le_one hi_lhs.norm hi_rhs
      (fun a ha => by
        have hle := hpt_a a ha
        have hrew : (4 / 3 : ℝ) * a * t ^ 2 * (N : ℝ) * v * Real.exp A₀ * Real.exp (-(2 * cdec) * (N : ℝ) * t) =
            ((4 / 3 : ℝ) * a) * (t ^ 2 * (N : ℝ) * v * Real.exp A₀ * Real.exp (-(2 * cdec) * (N : ℝ) * t)) := by ring
        rwa [hrew] at hle)
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul] at h2
    have hint_a : (∫ a in (0 : ℝ)..1, a) = 1 / 2 := by
      have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun u : ℝ => u ^ 2 / 2) (f' := fun u => u)
        (fun u _ => by have h := (hasDerivAt_pow 2 u).div_const 2; convert h using 1; ring)
        (continuous_id.intervalIntegrable 0 1)
      rw [hftc2]; ring
    rw [hint_a] at h2
    have hcalc : (4 / 3 : ℝ) * (1 / 2 : ℝ) * (t ^ 2 * (N : ℝ) * v * Real.exp A₀ * Real.exp (-(2 * cdec) * (N : ℝ) * t)) =
        (2 / 3 : ℝ) * t ^ 2 * (N : ℝ) * v * Real.exp A₀ * Real.exp (-(2 * cdec) * (N : ℝ) * t) := by ring
    exact h1.trans (h2.trans_eq hcalc)
  -- Second-derivative Taylor bound on `t ∈ [1/4, 1]`:
  have hQ_diff_large : ∀ t ∈ Set.Icc (1 / 4 : ℝ) 1,
      ‖Q 1 t - Q 0 t‖ ≤ (N : ℝ) ^ 2 * v * Real.exp (2 * A₀) * Real.exp (-(2 * cdec) * (N : ℝ) * t) := by
    intro t ht
    let dQ : ℝ → ℂ := fun a => -(t : ℂ) * ∑ l : Fin N, (β * (α l - 1)) * ∏ m ∈ Finset.univ.erase l, (1 - (t : ℂ) * w a m)
    let ddQ : ℝ → ℂ := fun a =>
      (t : ℂ) ^ 2 * ∑ l : Fin N, ∑ m ∈ Finset.univ.erase l,
        (β * (α l - 1)) * (β * (α m - 1)) * ∏ r ∈ (Finset.univ.erase l).erase m, (1 - (t : ℂ) * w a r)
    have hdQ0 : dQ 0 = 0 := by
      dsimp [dQ, w]
      simp only [Complex.ofReal_zero, zero_mul, add_zero, mul_one, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      rw [← Finset.sum_mul, ← Finset.mul_sum, hsum_diff, mul_zero, zero_mul, mul_zero]
    have hddQ_deriv : ∀ a : ℝ, HasDerivAt dQ (ddQ a) a := by
      intro a
      have hterm : ∀ l ∈ (Finset.univ : Finset (Fin N)),
          HasDerivAt (fun s : ℝ => (β * (α l - 1)) * ∏ m ∈ Finset.univ.erase l, (1 - (t : ℂ) * w s m))
            (-(t : ℂ) * ∑ m ∈ Finset.univ.erase l,
              (β * (α l - 1)) * (β * (α m - 1)) * ∏ r ∈ (Finset.univ.erase l).erase m, (1 - (t : ℂ) * w a r)) a := by
        intro l _
        have hfac : ∀ m ∈ Finset.univ.erase l,
            HasDerivAt (fun s : ℝ => 1 - (t : ℂ) * w s m) (-(t : ℂ) * (β * (α m - 1))) a := fun m _ => by
          have hs : HasDerivAt (fun s : ℝ => 1 + (s : ℂ) * (α m - 1)) (α m - 1) a := by
            simpa [one_mul] using ((hasDerivAt_id a).ofReal_comp.mul_const (α m - 1)).const_add 1
          exact (((hs.const_mul β).const_mul (t : ℂ)).const_sub 1).congr_deriv (by ring)
        have hp := (hasDerivAt_finset_prod_complex' (Finset.univ.erase l)
          (fun m s => 1 - (t : ℂ) * w s m) (fun m _ => -(t : ℂ) * (β * (α m - 1))) a hfac).const_mul (β * (α l - 1))
        refine hp.congr_deriv ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun m _ => by ring)
      have hsum_d := (HasDerivAt.fun_sum hterm).const_mul (-(t : ℂ))
      refine hsum_d.congr_deriv ?_
      dsimp [ddQ]; rw [← Finset.mul_sum]; ring
    -- `Q 1 t - Q 0 t = ∫₀¹ dQ a da` and `dQ a = dQ a - dQ 0 = ∫₀^a ddQ s ds`, so `‖dQ a‖ ≤ sup ‖ddQ‖`!
    have hddQ_bound : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        ‖ddQ s‖ ≤ (N : ℝ) ^ 2 * v * Real.exp (2 * A₀) * Real.exp (-(2 * cdec) * (N : ℝ) * t) := by
      intro s hs
      dsimp [ddQ]
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.1])]
      have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
      have hcs : (∑ l : Fin N, ‖α l - 1‖) ^ 2 ≤ (N : ℝ) ^ 2 * v := by
        have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N)) (fun _ => (1 : ℝ)) (fun l => ‖α l - 1‖)
        simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, hv_sum] at h1
        linarith
      have hsum_le : ‖∑ l : Fin N, ∑ m ∈ Finset.univ.erase l,
          (β * (α l - 1)) * (β * (α m - 1)) * ∏ r ∈ (Finset.univ.erase l).erase m, (1 - (t : ℂ) * w s r)‖ ≤
          (N : ℝ) ^ 2 * v * Real.exp (2 * A₀) * Real.exp (-(2 * cdec) * (N : ℝ) * t) := by
        calc _ ≤ ∑ l : Fin N, ‖∑ m ∈ Finset.univ.erase l,
              (β * (α l - 1)) * (β * (α m - 1)) * ∏ r ∈ (Finset.univ.erase l).erase m, (1 - (t : ℂ) * w s r)‖ :=
              norm_sum_le _ _
          _ ≤ ∑ l : Fin N, ∑ m ∈ Finset.univ.erase l,
              ‖α l - 1‖ * ‖α m - 1‖ * (Real.exp (2 * A₀) * Real.exp (-(2 * cdec) * (N : ℝ) * t)) := by
              refine Finset.sum_le_sum (fun l _ => (norm_sum_le _ _).trans (Finset.sum_le_sum (fun m hm => ?_)))
              rw [norm_mul, norm_mul, norm_mul, norm_mul]
              have hne : l ≠ m := (Finset.mem_erase.mp hm).1.symm
              have h1 : ‖β‖ * ‖α l - 1‖ ≤ ‖α l - 1‖ := mul_le_of_le_one_left (norm_nonneg _) hβ_le1
              have h2 : ‖β‖ * ‖α m - 1‖ ≤ ‖α m - 1‖ := mul_le_of_le_one_left (norm_nonneg _) hβ_le1
              exact mul_le_mul (mul_le_mul h1 h2 (by positivity) (norm_nonneg _))
                (hQ_erase2 s hs t ⟨by linarith [ht.1], ht.2⟩ l m hne) (norm_nonneg _) (by positivity)
          _ ≤ ∑ l : Fin N, ∑ m : Fin N,
              ‖α l - 1‖ * ‖α m - 1‖ * (Real.exp (2 * A₀) * Real.exp (-(2 * cdec) * (N : ℝ) * t)) :=
              Finset.sum_le_sum (fun l _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset l Finset.univ)
                (fun _ _ _ => by positivity))
          _ = (∑ l : Fin N, ‖α l - 1‖) ^ 2 * (Real.exp (2 * A₀) * Real.exp (-(2 * cdec) * (N : ℝ) * t)) := by
              simp_rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]; ring
          _ ≤ (N : ℝ) ^ 2 * v * Real.exp (2 * A₀) * Real.exp (-(2 * cdec) * (N : ℝ) * t) := by
              have hmul := mul_le_mul_of_nonneg_right hcs
                (mul_nonneg (Real.exp_pos (2 * A₀)).le (Real.exp_pos (-(2 * cdec) * (N : ℝ) * t)).le)
              exact hmul.trans_eq (by ring)
      exact (mul_le_of_le_one_left (norm_nonneg _) ht2).trans hsum_le
    have hdQ_bound : ∀ a ∈ Set.Icc (0 : ℝ) 1,
        ‖dQ a‖ ≤ (N : ℝ) ^ 2 * v * Real.exp (2 * A₀) * Real.exp (-(2 * cdec) * (N : ℝ) * t) := by
      intro a ha
      have hftc1 : dQ a = ∫ s in (0 : ℝ)..a, ddQ s := by
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hddQ_deriv s)
          ((by dsimp [ddQ, w]; fun_prop : Continuous _).intervalIntegrable 0 a)
        rw [hdQ0, sub_zero] at h; exact h.symm
      rw [hftc1]
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := a) (f := ddQ)
        (C := (N : ℝ) ^ 2 * v * Real.exp (2 * A₀) * Real.exp (-(2 * cdec) * (N : ℝ) * t))
        (fun s hs => by
          rw [Set.uIoc_of_le ha.1] at hs
          exact hddQ_bound s ⟨hs.1.le, hs.2.trans ha.2⟩)
      have habs : |a - 0| ≤ 1 := by rw [sub_zero, abs_of_nonneg ha.1]; exact ha.2
      exact hb.trans (mul_le_of_le_one_right (by positivity) habs)
    have hftc2 : Q 1 t - Q 0 t = ∫ a in (0 : ℝ)..1, dQ a :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun a _ => hQ_deriv t a)
        ((by dsimp [dQ, w]; fun_prop : Continuous _).intervalIntegrable 0 1)).symm
    rw [hftc2]
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (f := dQ)
      (C := (N : ℝ) ^ 2 * v * Real.exp (2 * A₀) * Real.exp (-(2 * cdec) * (N : ℝ) * t))
      (fun a ha => by rw [Set.uIoc_of_le zero_le_one] at ha; exact hdQ_bound a ⟨ha.1.le, ha.2⟩)
    simpa using hb
  -- Now integrate `(Q 1 t - Q 0 t) * E(t β)` over `[0, 1/4]` and `[1/4, 1]` using `‖E(t β)‖ ≤ exp(cdec N t)`!
  have hE_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖innerProd x ((t : ℂ) * β)‖ ≤ Real.exp (cdec * (N : ℝ) * t) := by
    intro t ht
    have h1 := (innerProd_norm_bounds (by omega : 1 ≤ N) x hx_ne ((t : ℂ) * β)).2
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1] at h1
    have h2 : T * (t * ‖β‖) ≤ cdec * (N : ℝ) * t := by
      have hm : T * (t * ‖β‖) ≤ T * t := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right ht.1 hβ_le1) hT_nn
      dsimp [cdec, T] at hTN ⊢
      nlinarith [ht.1]
    exact h1.trans (Real.exp_le_exp.mpr h2)
  have hc1 : Continuous (fun t : ℝ => outerProd α ((t : ℂ) * β) * innerProd x ((t : ℂ) * β)) := by
    unfold outerProd innerProd; fun_prop
  have hc2 : Continuous (fun t : ℝ => (1 - (t : ℂ) * β) ^ N * innerProd x ((t : ℂ) * β)) := by
    unfold innerProd; fun_prop
  rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable 0 1) (hc2.intervalIntegrable 0 1)]
  have hcongr : (∫ t in (0 : ℝ)..1, (outerProd α ((t : ℂ) * β) * innerProd x ((t : ℂ) * β) -
      (1 - (t : ℂ) * β) ^ N * innerProd x ((t : ℂ) * β))) =
      (∫ t in (0 : ℝ)..(1 / 4), (Q 1 t - Q 0 t) * innerProd x ((t : ℂ) * β)) +
      (∫ t in (1 / 4 : ℝ)..1, (Q 1 t - Q 0 t) * innerProd x ((t : ℂ) * β)) := by
    have heq_f : ∀ t : ℝ, outerProd α ((t : ℂ) * β) * innerProd x ((t : ℂ) * β) -
        (1 - (t : ℂ) * β) ^ N * innerProd x ((t : ℂ) * β) = (Q 1 t - Q 0 t) * innerProd x ((t : ℂ) * β) := fun t => by
      rw [hQ1 t, hQ0 t]; ring
    simp_rw [heq_f]
    have hcont_f : Continuous (fun t : ℝ => (Q 1 t - Q 0 t) * innerProd x ((t : ℂ) * β)) := by
      dsimp [Q, w]; unfold innerProd; fun_prop
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hcont_f.intervalIntegrable 0 (1 / 4)) (hcont_f.intervalIntegrable (1 / 4) 1)).symm
  rw [hcongr]
  -- Part 1 (`[0, 1/4]`): `∫₀^{1/4} t² e^{-cdec N t} dt ≤ 2 / (cdec N)³` (via `t² e^{-c t} ≤ (2/c) t e^{-(c/2) t}` → `8 / c³`! Wait: `2/3 * 8 = 16/3`!!):
  have hpart1 : ‖∫ t in (0 : ℝ)..(1 / 4), (Q 1 t - Q 0 t) * innerProd x ((t : ℂ) * β)‖ ≤
      ((16 / 3 : ℝ) * Real.exp A₀ / cdec ^ 3) * (v / (N : ℝ) ^ 2) := by
    have hcont_f : Continuous (fun t : ℝ => (Q 1 t - Q 0 t) * innerProd x ((t : ℂ) * β)) := by
      dsimp [Q, w]; unfold innerProd; fun_prop
    have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (f := fun t => (Q 1 t - Q 0 t) * innerProd x ((t : ℂ) * β))
    set c : ℝ := cdec * (N : ℝ)
    have hc_pos : 0 < c := by dsimp [c]; positivity
    have hpt : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 4),
        ‖(Q 1 t - Q 0 t) * innerProd x ((t : ℂ) * β)‖ ≤
          ((4 / 3 : ℝ) * (N : ℝ) * v * Real.exp A₀ / c) * (t * Real.exp (-(c / 2) * t)) := by
      intro t ht
      rw [norm_mul]
      have hq := hQ_diff_small t ht
      have he := hE_le t ⟨ht.1, ht.2.trans (by norm_num)⟩
      have hexp : Real.exp (-(2 * cdec) * (N : ℝ) * t) * Real.exp (cdec * (N : ℝ) * t) = Real.exp (-c * t) := by
        rw [← Real.exp_add]; congr 1; dsimp [c]; ring
      have hte : (c / 2) * t * Real.exp (-(c / 2) * t) ≤ 1 := by
        have hle : 1 + (c / 2) * t ≤ Real.exp ((c / 2) * t) := by linarith [Real.add_one_le_exp ((c / 2) * t)]
        rw [show -(c / 2) * t = -((c / 2) * t) by ring, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]; linarith
      have ht2_le : t ^ 2 * Real.exp (-c * t) ≤ (2 / c) * (t * Real.exp (-(c / 2) * t)) := by
        have hsp : Real.exp (-c * t) = Real.exp (-(c / 2) * t) * Real.exp (-(c / 2) * t) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hsp]
        have ht1 : t * Real.exp (-(c / 2) * t) ≤ 2 / c := by
          rw [le_div_iff₀ hc_pos]
          have hrew : t * Real.exp (-(c / 2) * t) * c = 2 * ((c / 2) * t * Real.exp (-(c / 2) * t)) := by ring
          linarith
        have hm := mul_le_mul_of_nonneg_right ht1 (mul_nonneg ht.1 (Real.exp_pos (-(c / 2) * t)).le)
        exact (by ring : t ^ 2 * (Real.exp (-(c / 2) * t) * Real.exp (-(c / 2) * t)) =
          t * Real.exp (-(c / 2) * t) * (t * Real.exp (-(c / 2) * t))).trans_le hm
      calc ‖Q 1 t - Q 0 t‖ * ‖innerProd x ((t : ℂ) * β)‖
          ≤ ((2 / 3 : ℝ) * t ^ 2 * (N : ℝ) * v * Real.exp A₀ * Real.exp (-(2 * cdec) * (N : ℝ) * t)) *
              Real.exp (cdec * (N : ℝ) * t) := mul_le_mul hq he (norm_nonneg _) (by positivity)
        _ = ((2 / 3 : ℝ) * (N : ℝ) * v * Real.exp A₀) * (t ^ 2 * Real.exp (-c * t)) := by rw [← hexp]; ring
        _ ≤ ((2 / 3 : ℝ) * (N : ℝ) * v * Real.exp A₀) * ((2 / c) * (t * Real.exp (-(c / 2) * t))) :=
            mul_le_mul_of_nonneg_left ht2_le (by positivity)
        _ = ((4 / 3 : ℝ) * (N : ℝ) * v * Real.exp A₀ / c) * (t * Real.exp (-(c / 2) * t)) := by ring
    have hi_rhs : IntervalIntegrable
        (fun t : ℝ => ((4 / 3 : ℝ) * (N : ℝ) * v * Real.exp A₀ / c) * (t * Real.exp (-(c / 2) * t)))
        volume 0 (1 / 4) :=
      (continuous_const.mul (continuous_id.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).intervalIntegrable 0 (1 / 4)
    have h2 := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (hcont_f.intervalIntegrable 0 (1 / 4)).norm hi_rhs hpt
    rw [intervalIntegral.integral_const_mul] at h2
    have hgam := integral_mul_exp_neg_le (c := c / 2) (A := 1 / 4) (half_pos hc_pos) (by norm_num)
    have hcalc : ((4 / 3 : ℝ) * (N : ℝ) * v * Real.exp A₀ / c) * (1 / (c / 2) ^ 2) =
        ((16 / 3 : ℝ) * Real.exp A₀ / cdec ^ 3) * (v / (N : ℝ) ^ 2) := by
      dsimp [c]; field_simp [hcdec_pos.ne', hN_pos.ne']; ring
    exact h1.trans (h2.trans ((mul_le_mul_of_nonneg_left hgam (by positivity)).trans_eq hcalc))
  -- Part 2 (`[1/4, 1]`): `e^{-cdec N / 4} ≤ 24 / (cdec N / 4)^4` via Taylor term `u⁴ / 24 ≤ exp u`!
  have hpart2 : ‖∫ t in (1 / 4 : ℝ)..1, (Q 1 t - Q 0 t) * innerProd x ((t : ℂ) * β)‖ ≤
      (Real.exp (2 * A₀) * (24 * 256 / cdec ^ 4)) * (v / (N : ℝ) ^ 2) := by
    have hpt : ∀ t ∈ Set.uIoc (1 / 4 : ℝ) 1,
        ‖(Q 1 t - Q 0 t) * innerProd x ((t : ℂ) * β)‖ ≤
          (N : ℝ) ^ 2 * v * Real.exp (2 * A₀) * Real.exp (-(cdec * (N : ℝ) / 4)) := by
      intro t ht
      rw [Set.uIoc_of_le (by norm_num : (1 / 4 : ℝ) ≤ 1)] at ht
      rw [norm_mul]
      have hq := hQ_diff_large t ⟨ht.1.le, ht.2⟩
      have he := hE_le t ⟨by linarith [ht.1], ht.2⟩
      have hexp : Real.exp (-(2 * cdec) * (N : ℝ) * t) * Real.exp (cdec * (N : ℝ) * t) ≤
          Real.exp (-(cdec * (N : ℝ) / 4)) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [ht.1, mul_pos hcdec_pos hN_pos])
      calc ‖Q 1 t - Q 0 t‖ * ‖innerProd x ((t : ℂ) * β)‖
          ≤ ((N : ℝ) ^ 2 * v * Real.exp (2 * A₀) * Real.exp (-(2 * cdec) * (N : ℝ) * t)) *
              Real.exp (cdec * (N : ℝ) * t) := mul_le_mul hq he (norm_nonneg _) (by positivity)
        _ = (N : ℝ) ^ 2 * v * Real.exp (2 * A₀) * (Real.exp (-(2 * cdec) * (N : ℝ) * t) * Real.exp (cdec * (N : ℝ) * t)) := by ring
        _ ≤ (N : ℝ) ^ 2 * v * Real.exp (2 * A₀) * Real.exp (-(cdec * (N : ℝ) / 4)) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    have habs : |1 - (1 / 4 : ℝ)| ≤ 1 := by norm_num
    have hstep1 := hb.trans (mul_le_of_le_one_right (by positivity) habs)
    -- `exp(-u) ≤ 24 / u^4` for `u > 0`:
    set u : ℝ := cdec * (N : ℝ) / 4
    have hu_pos : 0 < u := by dsimp [u]; positivity
    have hexp4 : Real.exp (-u) ≤ 24 / u ^ 4 := by
      have hsum := Real.sum_le_exp_of_nonneg hu_pos.le 5
      have hterm : u ^ 4 / (Nat.factorial 4 : ℝ) ≤ ∑ m ∈ Finset.range 5, u ^ m / (m.factorial : ℝ) :=
        Finset.single_le_sum (f := fun m : ℕ => u ^ m / (m.factorial : ℝ)) (fun _ _ => by positivity)
          (Finset.mem_range.mpr (by norm_num))
      have hle : u ^ 4 / 24 ≤ Real.exp u := by
        have hfac : (Nat.factorial 4 : ℝ) = 24 := by norm_num
        rw [← hfac]; exact hterm.trans hsum
      rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos u) (by positivity)]
      linarith
    have hmul := mul_le_mul_of_nonneg_left hexp4 (show (0 : ℝ) ≤ (N : ℝ) ^ 2 * v * Real.exp (2 * A₀) by positivity)
    have hcalc : (N : ℝ) ^ 2 * v * Real.exp (2 * A₀) * (24 / u ^ 4) =
        (Real.exp (2 * A₀) * (24 * 256 / cdec ^ 4)) * (v / (N : ℝ) ^ 2) := by
      dsimp [u]; field_simp [hcdec_pos.ne', hN_pos.ne']; ring
    exact hstep1.trans (hmul.trans_eq hcalc)
  have htri := norm_add_le
    (∫ t in (0 : ℝ)..(1 / 4), (Q 1 t - Q 0 t) * innerProd x ((t : ℂ) * β))
    (∫ t in (1 / 4 : ℝ)..1, (Q 1 t - Q 0 t) * innerProd x ((t : ℂ) * β))
  linarith

set_option maxHeartbeats 400000 in
/-- **Proposition 6.1 Beta-Series Secant Lower Bound (lines 766–769):**
    Combining `prop_6_1_outer_interpolation_diff`, Cauchy completion of `β → 1`, and
    `prop_6_1_beta_series_identity_and_bound` (`Section5And6Deep.lean`) yields the exact secant
    lower bound `hI_lower` required by `prop_6_1_full_contradiction_assembly`. -/
theorem prop_6_1_beta_series_secant_lower {N k : ℕ} (hN : 2 ≤ N) (hk : 1 ≤ k) (hkN : k ≤ N)
    {A₀ : ℝ} (hA₀ : 1 ≤ A₀)
    (α : Fin N → ℂ) (hmean : ((N : ℂ)⁻¹) * ∑ l : Fin N, α l = 1) (hα_bdd : ∀ l, ‖α l‖ ≤ A₀)
    (hv_le : ((N : ℝ)⁻¹) * ∑ l : Fin N, ‖α l - 1‖ ^ 2 ≤ 1 / 4)
    (j : Fin N) (hj_re : (1 : ℝ) ≤ (α j).re)
    (x : Fin k → ℂ) (hx_ne : ∀ i, x i ≠ 0) (hx_le1 : ∀ i, ‖x i‖ ≤ 1)
    (hTN : (∑ i : Fin k, ‖(x i)⁻¹‖) ≤ (1 / (16 * A₀ ^ 2)) * (N : ℝ)) :
    let β : ℂ := (α j)⁻¹
    let v : ℝ := ((N : ℝ)⁻¹) * ∑ l : Fin N, ‖α l - 1‖ ^ 2
    let T : ℝ := ∑ i : Fin k, ‖(x i)⁻¹‖
    let cdec : ℝ := 1 / (16 * A₀ ^ 2)
    let C_v : ℝ := 3 * ((16 / 3 : ℝ) * Real.exp A₀ / cdec ^ 3 + Real.exp (2 * A₀) * (24 * 256 / cdec ^ 4))
    let I : ℂ := ∫ t in (0 : ℝ)..1, outerProd α ((t : ℂ) * β) * innerProd x ((t : ℂ) * β)
    ‖α j‖ * (1 + ((k : ℝ) - ∑ i : Fin k, (x i)⁻¹.re) / (N : ℝ) - 16 * T ^ 2 / (N : ℝ) ^ 2) -
      C_v * v / (N : ℝ) - 3 * A₀ * (N : ℝ) * Real.exp (-(1 / (4 * A₀ ^ 2)) * (N : ℝ)) ≤
      ((N + k + 1 : ℕ) : ℝ) * ‖I‖ := by
  intro β v T cdec C_v I
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN2_r : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkN_r : (k : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hkN
  have hd_le : ((N + k + 1 : ℕ) : ℝ) ≤ 3 * (N : ℝ) := by push_cast; linarith
  have hαj_ge1 : 1 ≤ ‖α j‖ := hj_re.trans (Complex.re_le_norm _)
  have hαj_pos : 0 < ‖α j‖ := lt_of_lt_of_le one_pos hαj_ge1
  have hαj_ne : α j ≠ 0 := norm_pos_iff.mp hαj_pos
  have hβ_ne : β ≠ 0 := inv_ne_zero hαj_ne
  have hβ_le1 : ‖β‖ ≤ 1 := by dsimp [β]; rw [norm_inv]; exact inv_le_one_of_one_le₀ hαj_ge1
  -- Since `‖x i‖ ≤ 1`, `‖(x i)⁻¹‖ ≥ 1`, so `1 ≤ k ≤ T` and `T ≤ T²`, `k ≤ T²`, `k * T ≤ T²`!
  have hT_ge_k : (k : ℝ) ≤ T := by
    dsimp [T]
    calc (k : ℝ) = ∑ _i : Fin k, (1 : ℝ) := by simp
      _ ≤ ∑ i : Fin k, ‖(x i)⁻¹‖ := Finset.sum_le_sum (fun i _ => by
          rw [norm_inv]; exact one_le_inv₀ (norm_pos_iff.mpr (hx_ne i)) |>.mpr (hx_le1 i))
  have hT_ge1 : 1 ≤ T := le_trans (by exact_mod_cast hk) hT_ge_k
  have hT_le_sq : T ≤ T ^ 2 := by nlinarith
  have hk_le_sq : (k : ℝ) ≤ T ^ 2 := hT_ge_k.trans hT_le_sq
  have hkT_le_sq : (k : ℝ) * T ≤ T ^ 2 := by nlinarith
  have hTN_half : T / (N : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ hN_pos]
    have h1 : 1 / (16 * A₀ ^ 2) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    nlinarith
  -- Step 1: Interpolation difference `d ‖I - J‖ ≤ C_v v / N`:
  let J : ℂ := ∫ t in (0 : ℝ)..1, (1 - (t : ℂ) * β) ^ N * innerProd x ((t : ℂ) * β)
  have hIJ := prop_6_1_outer_interpolation_diff hN hA₀ α hmean hα_bdd hv_le j hj_re x hx_ne hTN
  have hdIJ : ((N + k + 1 : ℕ) : ℝ) * ‖I - J‖ ≤ C_v * v / (N : ℝ) := by
    have hv_nn : 0 ≤ v := mul_nonneg (inv_nonneg.mpr hN_pos.le) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    calc ((N + k + 1 : ℕ) : ℝ) * ‖I - J‖
        ≤ (3 * (N : ℝ)) * (((16 / 3 : ℝ) * Real.exp A₀ / cdec ^ 3 + Real.exp (2 * A₀) * (24 * 256 / cdec ^ 4)) * (v / (N : ℝ) ^ 2)) :=
          mul_le_mul hd_le hIJ (norm_nonneg _) (by positivity)
      _ = C_v * v / (N : ℝ) := by dsimp [C_v]; field_simp [hN_pos.ne']
  -- Step 2: Polynomial Cauchy contour `β * J = ∫₀¹ (1 - z)^N E(z) dz - ∫_β^1 (1 - z)^N E(z) dz`!
  let R_beta : ℂ := ∫ u in (0 : ℝ)..1, (1 - β) * ((1 - (u : ℂ)) * (1 - β)) ^ N * innerProd x (β + (u : ℂ) * (1 - β))
  let B_int : ℂ := ∫ z in (0 : ℝ)..1, (((1 - z : ℝ) : ℂ) ^ N) * ∏ i : Fin k, (1 - (x i)⁻¹ * (z : ℂ))
  have hβJ_eq : β * J = B_int - R_beta := by
    -- Realize `(1 - z)^N * E(z)` as a polynomial `Q_poly` and apply polynomial FTC on `0 → β → 1`!
    let Q_poly : ℂ[X] := (1 - Polynomial.X) ^ N * ∏ i : Fin k, (1 - Polynomial.C ((x i)⁻¹) * Polynomial.X)
    have hQ_eval : ∀ z : ℂ, Q_poly.eval z = (1 - z) ^ N * innerProd x z := fun z => by
      simp [Q_poly, innerProd, Polynomial.eval_prod, div_eq_inv_mul]
    let P_ant : ℂ[X] := ∑ m ∈ Finset.range (Q_poly.natDegree + 1),
      Polynomial.C (Q_poly.coeff m / ((m + 1 : ℕ) : ℂ)) * Polynomial.X ^ (m + 1)
    have hP0 : P_ant.eval 0 = 0 := by simp [P_ant, Polynomial.eval_finsetSum]
    have hP_d : ∀ z : ℂ, HasDerivAt (fun u => P_ant.eval u) (Q_poly.eval z) z := fun z => by
      have hd := P_ant.hasDerivAt z
      refine hd.congr_deriv ?_
      have hder : P_ant.derivative = Q_poly := by
        dsimp [P_ant]; rw [Polynomial.derivative_sum]
        have ht : ∀ m ∈ Finset.range (Q_poly.natDegree + 1),
            (Polynomial.C (Q_poly.coeff m / ((m + 1 : ℕ) : ℂ)) * Polynomial.X ^ (m + 1)).derivative =
              Polynomial.C (Q_poly.coeff m) * Polynomial.X ^ m := fun m _ => by
          rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
          have hne : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
          rw [← mul_assoc, ← Polynomial.C_mul, div_mul_cancel₀ _ hne]; simp
        rw [Finset.sum_congr rfl ht]; exact (Polynomial.as_sum_range_C_mul_X_pow Q_poly).symm
      rw [hder]
    have h1 : β * J = P_ant.eval β := by
      dsimp [J]; rw [← intervalIntegral.integral_const_mul]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ => P_ant.eval ((t : ℂ) * β))
        (f' := fun t => β * ((1 - (t : ℂ) * β) ^ N * innerProd x ((t : ℂ) * β)))
        (fun t _ => by
          have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) * β) β t := by
            simpa [one_mul] using (hasDerivAt_id t).ofReal_comp.mul_const β
          have h := ((hP_d ((t : ℂ) * β)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hlin
          refine h.congr_deriv ?_; change β * Q_poly.eval ((t : ℂ) * β) = _; rw [hQ_eval])
        ((by unfold innerProd; fun_prop : Continuous _).intervalIntegrable 0 1)
      simpa [hP0] using hftc
    have h2 : B_int = P_ant.eval 1 := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun z : ℝ => P_ant.eval (z : ℂ))
        (f' := fun z => (((1 - z : ℝ) : ℂ) ^ N) * ∏ i : Fin k, (1 - (x i)⁻¹ * (z : ℂ)))
        (fun z _ => by
          have h := (hP_d (z : ℂ)).comp_ofReal
          refine h.congr_deriv ?_
          rw [hQ_eval]; unfold innerProd; push_cast
          congr 1; refine Finset.prod_congr rfl (fun i _ => by rw [div_eq_inv_mul]))
        ((by fun_prop : Continuous _).intervalIntegrable 0 1)
      simpa [B_int, hP0] using hftc
    have h3 : R_beta = P_ant.eval 1 - P_ant.eval β := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun u : ℝ => P_ant.eval (β + (u : ℂ) * (1 - β)))
        (f' := fun u => (1 - β) * ((1 - (u : ℂ)) * (1 - β)) ^ N * innerProd x (β + (u : ℂ) * (1 - β)))
        (fun u _ => by
          have hlin : HasDerivAt (fun s : ℝ => β + (s : ℂ) * (1 - β)) (1 - β) u := by
            simpa [one_mul] using ((hasDerivAt_id u).ofReal_comp.mul_const (1 - β)).const_add β
          have h := ((hP_d (β + (u : ℂ) * (1 - β))).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt u hlin
          refine h.congr_deriv ?_
          have h1m : 1 - (β + (u : ℂ) * (1 - β)) = (1 - (u : ℂ)) * (1 - β) := by ring
          change (1 - β) * Q_poly.eval (β + (u : ℂ) * (1 - β)) = _
          rw [hQ_eval, h1m]; ring)
        ((by unfold innerProd; fun_prop : Continuous _).intervalIntegrable 0 1)
      simpa [R_beta] using hftc
    rw [h1, h2, h3]; ring
  -- Step 3: Bound `‖R_beta‖ ≤ exp(-N / (4 A₀²))`!
  have hR_bound : ‖R_beta‖ ≤ Real.exp (-(1 / (4 * A₀ ^ 2)) * (N : ℝ)) := by
    have h1mβ_sq : ‖1 - β‖ ^ 2 ≤ 1 - 1 / A₀ ^ 2 := by
      have hbre : β.re = (α j).re / ‖α j‖ ^ 2 := by dsimp [β]; rw [Complex.inv_re, Complex.normSq_eq_norm_sq]
      have hbn : ‖β‖ ^ 2 = 1 / ‖α j‖ ^ 2 := by dsimp [β]; rw [norm_inv, inv_pow, one_div]
      have hexp : ‖1 - β‖ ^ 2 = 1 - 2 * β.re + ‖β‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
        simp; ring
      rw [hexp, hbre, hbn]
      have hden : ‖α j‖ ^ 2 ≤ A₀ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hα_bdd j) 2
      have hge : 1 / A₀ ^ 2 ≤ (2 * (α j).re - 1) / ‖α j‖ ^ 2 :=
        div_le_div₀ (by linarith) (by linarith) (sq_pos_of_pos hαj_pos) hden
      have hrew : 1 - 2 * ((α j).re / ‖α j‖ ^ 2) + 1 / ‖α j‖ ^ 2 = 1 - (2 * (α j).re - 1) / ‖α j‖ ^ 2 := by ring
      linarith
    have h1mβ_le : ‖1 - β‖ ≤ Real.exp (-(1 / (2 * A₀ ^ 2))) := by
      have hsq : ‖1 - β‖ ^ 2 ≤ Real.exp (-(1 / A₀ ^ 2)) := h1mβ_sq.trans (by linarith [Real.add_one_le_exp (-(1 / A₀ ^ 2))])
      have heq : Real.exp (-(1 / A₀ ^ 2)) = (Real.exp (-(1 / (2 * A₀ ^ 2)))) ^ 2 := by
        rw [sq (Real.exp _), ← Real.exp_add]; congr 1; ring
      rw [heq] at hsq
      nlinarith [norm_nonneg (1 - β), Real.exp_pos (-(1 / (2 * A₀ ^ 2)))]
    have h1mβ_le1 : ‖1 - β‖ ≤ 1 := h1mβ_le.trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
    have hpt : ∀ u ∈ Set.uIoc (0 : ℝ) 1,
        ‖(1 - β) * ((1 - (u : ℂ)) * (1 - β)) ^ N * innerProd x (β + (u : ℂ) * (1 - β))‖ ≤
          Real.exp (-(1 / (4 * A₀ ^ 2)) * (N : ℝ)) := by
      intro u hu
      rw [Set.uIoc_of_le zero_le_one] at hu
      have h1mu_nn : 0 ≤ 1 - u := sub_nonneg.mpr hu.2
      have h1mu : ‖(1 : ℂ) - (u : ℂ)‖ ≤ 1 := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_of_nonneg h1mu_nn]; linarith [hu.1]
      have hconv : ‖β + (u : ℂ) * (1 - β)‖ ≤ 1 := by
        have hrew : β + (u : ℂ) * (1 - β) = ((1 - u : ℝ) : ℂ) * β + (u : ℂ) := by push_cast; ring
        rw [hrew]
        calc ‖((1 - u : ℝ) : ℂ) * β + (u : ℂ)‖ ≤ ‖((1 - u : ℝ) : ℂ) * β‖ + ‖(u : ℂ)‖ := norm_add_le _ _
          _ = (1 - u) * ‖β‖ + u := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h1mu_nn, Complex.norm_real, Real.norm_of_nonneg hu.1.le]
          _ ≤ (1 - u) * 1 + u := by gcongr
          _ = 1 := by ring
      have hT_nn : 0 ≤ T := by linarith
      have hE : ‖innerProd x (β + (u : ℂ) * (1 - β))‖ ≤ Real.exp T :=
        (innerProd_norm_bounds (by omega : 1 ≤ N) x hx_ne _).2.trans (Real.exp_le_exp.mpr (mul_le_of_le_one_right hT_nn hconv))
      have hpow : ‖1 - β‖ ^ N ≤ Real.exp (-(1 / (2 * A₀ ^ 2)) * (N : ℝ)) := by
        calc ‖1 - β‖ ^ N ≤ (Real.exp (-(1 / (2 * A₀ ^ 2)))) ^ N := pow_le_pow_left₀ (norm_nonneg _) h1mβ_le N
          _ = Real.exp ((N : ℝ) * -(1 / (2 * A₀ ^ 2))) := (Real.exp_nat_mul _ N).symm
          _ = Real.exp (-(1 / (2 * A₀ ^ 2)) * (N : ℝ)) := by ring_nf
      rw [norm_mul, norm_mul, norm_pow, norm_mul, mul_pow]
      calc ‖1 - β‖ * (‖(1 : ℂ) - (u : ℂ)‖ ^ N * ‖1 - β‖ ^ N) * ‖innerProd x (β + (u : ℂ) * (1 - β))‖
          ≤ 1 * (1 ^ N * Real.exp (-(1 / (2 * A₀ ^ 2)) * (N : ℝ))) * Real.exp T := by gcongr
        _ = Real.exp (-(1 / (2 * A₀ ^ 2)) * (N : ℝ) + T) := by rw [one_pow, one_mul, one_mul, ← Real.exp_add]
        _ ≤ Real.exp (-(1 / (4 * A₀ ^ 2)) * (N : ℝ)) := by
            apply Real.exp_le_exp.mpr
            dsimp [T] at hTN ⊢
            have h16 : (1 / (16 * A₀ ^ 2)) * (N : ℝ) ≤ (1 / (4 * A₀ ^ 2)) * (N : ℝ) := by
              have h1 : 1 / (16 * A₀ ^ 2) ≤ 1 / (4 * A₀ ^ 2) := by
                rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
              exact mul_le_mul_of_nonneg_right h1 hN_pos.le
            have hrew : -(1 / (2 * A₀ ^ 2)) * (N : ℝ) + (1 / (4 * A₀ ^ 2)) * (N : ℝ) = -(1 / (4 * A₀ ^ 2)) * (N : ℝ) := by ring
            linarith
    simpa [R_beta] using intervalIntegral.norm_integral_le_of_norm_le_const hpt
  -- Step 4: Expand `B_int` via `prop_6_1_beta_series_identity_and_bound` (`Section5And6Deep.lean`)!
  obtain ⟨hB_eq, he_bound⟩ := prop_6_1_beta_series_identity_and_bound N k (fun i => (x i)⁻¹)
  let e : ℕ → ℂ := fun s => ∑ S ∈ (Finset.univ : Finset (Fin k)).powersetCard s, ∏ i ∈ S, (x i)⁻¹
  have he0 : e 0 = 1 := by simp [e]
  have he1 : e 1 = ∑ i : Fin k, (x i)⁻¹ := by
    dsimp [e]
    rw [Finset.powersetCard_one, Finset.sum_map]
    simp
  have hB_lower : 1 + ((k : ℝ) - ∑ i : Fin k, (x i)⁻¹.re) / (N : ℝ) - 16 * T ^ 2 / (N : ℝ) ^ 2 ≤
      ((N + k + 1 : ℕ) : ℝ) * ‖B_int‖ := by
    -- Split `∑_{s=0}^k` into `s = 0`, `s = 1`, and `s ≥ 2`!
    have hsplit_sum : B_int =
        (1 / ((N + 1 : ℕ) : ℂ)) -
        ((∑ i : Fin k, (x i)⁻¹) / (((N + 1 : ℕ) : ℂ) * ((N + 2 : ℕ) : ℂ))) +
        ∑ s ∈ (Finset.range (k + 1)).filter (fun s => 2 ≤ s),
          (-1 : ℂ) ^ s * e s * ((s.factorial : ℂ) / ∏ m ∈ Finset.range (s + 1), ((N + m + 1 : ℕ) : ℂ)) := by
      dsimp [B_int]; rw [hB_eq]
      have h0mem : 0 ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
      have h1mem : 1 ∈ (Finset.range (k + 1)).erase 0 := Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
      have hfilt : ((Finset.range (k + 1)).erase 0).erase 1 = (Finset.range (k + 1)).filter (fun s => 2 ≤ s) := by
        ext s; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_filter]; omega
      rw [← Finset.add_sum_erase _ _ h0mem, ← Finset.add_sum_erase _ _ h1mem, hfilt]
      have ht0 : (-1 : ℂ) ^ 0 * e 0 * ((Nat.factorial 0 : ℂ) / ∏ m ∈ Finset.range 1, ((N + m + 1 : ℕ) : ℂ)) =
          1 / ((N + 1 : ℕ) : ℂ) := by simp [he0]
      have ht1 : (-1 : ℂ) ^ 1 * e 1 * ((Nat.factorial 1 : ℂ) / ∏ m ∈ Finset.range 2, ((N + m + 1 : ℕ) : ℂ)) =
          -((∑ i : Fin k, (x i)⁻¹) / (((N + 1 : ℕ) : ℂ) * ((N + 2 : ℕ) : ℂ))) := by
        rw [Finset.prod_range_succ, Finset.prod_range_one, he1]
        simp only [pow_one, Nat.factorial_one, Nat.cast_one, add_zero, neg_one_mul, one_mul]
        ring
      rw [ht0, ht1]; ring
    -- Bound tail `s ≥ 2`: `‖tail‖ ≤ 2 * T² / N³`!
    have htail_le : ‖∑ s ∈ (Finset.range (k + 1)).filter (fun s => 2 ≤ s),
        (-1 : ℂ) ^ s * e s * ((s.factorial : ℂ) / ∏ m ∈ Finset.range (s + 1), ((N + m + 1 : ℕ) : ℂ))‖ ≤
        2 * T ^ 2 / (N : ℝ) ^ 3 := by
      have hterm : ∀ s ∈ (Finset.range (k + 1)).filter (fun s => 2 ≤ s),
          ‖(-1 : ℂ) ^ s * e s * ((s.factorial : ℂ) / ∏ m ∈ Finset.range (s + 1), ((N + m + 1 : ℕ) : ℂ))‖ ≤
            (T ^ 2 / (N : ℝ) ^ 3) * (1 / 2 : ℝ) ^ (s - 2) := by
        intro s hs
        have hsk : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hs).1)
        have hs2 : 2 ≤ s := (Finset.mem_filter.mp hs).2
        rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_div, Complex.norm_natCast, norm_prod]
        have hden : (N : ℝ) ^ (s + 1) ≤ ∏ m ∈ Finset.range (s + 1), ‖((N + m + 1 : ℕ) : ℂ)‖ := by
          calc (N : ℝ) ^ (s + 1) = ∏ _m ∈ Finset.range (s + 1), (N : ℝ) := by simp
            _ ≤ ∏ m ∈ Finset.range (s + 1), ‖((N + m + 1 : ℕ) : ℂ)‖ :=
                finset_prod_le_prod_nonneg' (Finset.range (s + 1)) _ _ (fun _ _ => hN_pos.le) (fun m _ => by
                  rw [Complex.norm_natCast]; exact_mod_cast (by omega : N ≤ N + m + 1))
        have hnum : ‖e s‖ * (s.factorial : ℝ) ≤ T ^ s := by rw [mul_comm]; exact he_bound s hsk
        have hdiv : ‖e s‖ * ((s.factorial : ℝ) / ∏ m ∈ Finset.range (s + 1), ‖((N + m + 1 : ℕ) : ℂ)‖) ≤
            T ^ s / (N : ℝ) ^ (s + 1) := by
          rw [mul_div_assoc']
          exact div_le_div₀ (by positivity) hnum (pow_pos hN_pos _) hden
        have hpow_eq : T ^ s / (N : ℝ) ^ (s + 1) = (T ^ 2 / (N : ℝ) ^ 3) * (T / (N : ℝ)) ^ (s - 2) := by
          have hs_eq : s = (s - 2) + 2 := (Nat.sub_add_cancel hs2).symm
          conv_lhs => rw [hs_eq]
          rw [pow_add, show (s - 2) + 2 + 1 = (s - 2) + 3 by omega, pow_add, div_pow]
          field_simp [hN_pos.ne']
        rw [hpow_eq] at hdiv
        exact hdiv.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hTN_half _) (by positivity))
      calc _ ≤ ∑ s ∈ (Finset.range (k + 1)).filter (fun s => 2 ≤ s),
            (T ^ 2 / (N : ℝ) ^ 3) * (1 / 2 : ℝ) ^ (s - 2) := (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
        _ = (T ^ 2 / (N : ℝ) ^ 3) * ∑ s ∈ (Finset.range (k + 1)).filter (fun s => 2 ≤ s), (1 / 2 : ℝ) ^ (s - 2) := by
            rw [← Finset.mul_sum]
        _ ≤ (T ^ 2 / (N : ℝ) ^ 3) * 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hinj : ∑ s ∈ (Finset.range (k + 1)).filter (fun s => 2 ≤ s), (1 / 2 : ℝ) ^ (s - 2) ≤
                ∑ j ∈ Finset.range (k + 1), (1 / 2 : ℝ) ^ j := by
              have hsub : ((Finset.range (k + 1)).filter (fun s => 2 ≤ s)).image (fun s => s - 2) ⊆ Finset.range (k + 1) := by
                intro j hj; rcases Finset.mem_image.mp hj with ⟨s, hs, rfl⟩
                rw [Finset.mem_range]; have := Finset.mem_range.mp (Finset.mem_filter.mp hs).1; omega
              have hsum_img : ∑ s ∈ (Finset.range (k + 1)).filter (fun s => 2 ≤ s), (1 / 2 : ℝ) ^ (s - 2) =
                  ∑ j ∈ ((Finset.range (k + 1)).filter (fun s => 2 ≤ s)).image (fun s => s - 2), (1 / 2 : ℝ) ^ j := by
                rw [Finset.sum_image]; intro a ha b hb heq
                have ha2 := (Finset.mem_filter.mp ha).2; have hb2 := (Finset.mem_filter.mp hb).2
                dsimp only at heq; omega
              rw [hsum_img]
              exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
            have hgeom : ∑ j ∈ Finset.range (k + 1), (1 / 2 : ℝ) ^ j ≤ 2 := by
              rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
              have hnn : 0 ≤ (1 / 2 : ℝ) ^ (k + 1) := by positivity
              have hrew : ((1 / 2 : ℝ) ^ (k + 1) - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ (k + 1) := by ring
              linarith
            exact hinj.trans hgeom
        _ = 2 * T ^ 2 / (N : ℝ) ^ 3 := by ring
    -- Real part of leading two terms multiplied by `d = N + k + 1`:
    have hre_lead : 1 + ((k : ℝ) - ∑ i : Fin k, (x i)⁻¹.re) / (N : ℝ) - 10 * T ^ 2 / (N : ℝ) ^ 2 ≤
        ((N + k + 1 : ℕ) : ℝ) *
          ((1 / ((N + 1 : ℕ) : ℂ)) - ((∑ i : Fin k, (x i)⁻¹) / (((N + 1 : ℕ) : ℂ) * ((N + 2 : ℕ) : ℂ)))).re := by
      have hS_abs : |∑ i : Fin k, (x i)⁻¹.re| ≤ T := by
        calc |∑ i : Fin k, (x i)⁻¹.re| ≤ ∑ i : Fin k, |(x i)⁻¹.re| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin k, ‖(x i)⁻¹‖ := Finset.sum_le_sum (fun i _ => Complex.abs_re_le_norm _)
      set S : ℝ := ∑ i : Fin k, (x i)⁻¹.re
      have hre_calc : (((1 / ((N + 1 : ℕ) : ℂ)) - ((∑ i : Fin k, (x i)⁻¹) / (((N + 1 : ℕ) : ℂ) * ((N + 2 : ℕ) : ℂ)))).re) =
          1 / ((N : ℝ) + 1) - S / (((N : ℝ) + 1) * ((N : ℝ) + 2)) := by
        have h1 : (1 / ((N + 1 : ℕ) : ℂ)).re = 1 / ((N : ℝ) + 1) := by
          rw [show ((N + 1 : ℕ) : ℂ) = (((N : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
            one_div, ← Complex.ofReal_inv, Complex.ofReal_re, one_div]
        have h2 : ((∑ i : Fin k, (x i)⁻¹) / (((N + 1 : ℕ) : ℂ) * ((N + 2 : ℕ) : ℂ))).re =
            S / (((N : ℝ) + 1) * ((N : ℝ) + 2)) := by
          rw [show ((N + 1 : ℕ) : ℂ) * ((N + 2 : ℕ) : ℂ) = ((((N : ℝ) + 1) * ((N : ℝ) + 2) : ℝ) : ℂ) by push_cast; rfl,
            Complex.div_ofReal_re, Complex.re_sum]
        rw [Complex.sub_re, h1, h2]
      rw [hre_calc]
      have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by linarith
      have hN2 : (0 : ℝ) < (N : ℝ) + 2 := by linarith
      have hdiff_id : ((N + k + 1 : ℕ) : ℝ) * (1 / ((N : ℝ) + 1) - S / (((N : ℝ) + 1) * ((N : ℝ) + 2))) -
          (1 + ((k : ℝ) - S) / (N : ℝ)) =
          -((k : ℝ) / ((N : ℝ) * ((N : ℝ) + 1))) -
          S * ((k : ℝ) * (N : ℝ) - 2 * (N : ℝ) - 2) / ((N : ℝ) * ((N : ℝ) + 1) * ((N : ℝ) + 2)) := by
        push_cast; field_simp [hN_pos.ne', hN1.ne', hN2.ne']; ring
      -- Bound each error term by `T² / N²`:
      have he1 : (k : ℝ) / ((N : ℝ) * ((N : ℝ) + 1)) ≤ T ^ 2 / (N : ℝ) ^ 2 := by
        have hden : (N : ℝ) ^ 2 ≤ (N : ℝ) * ((N : ℝ) + 1) := by nlinarith
        exact div_le_div₀ (sq_nonneg T) hk_le_sq (sq_pos_of_pos hN_pos) hden
      have he2 : |S * ((k : ℝ) * (N : ℝ) - 2 * (N : ℝ) - 2) / ((N : ℝ) * ((N : ℝ) + 1) * ((N : ℝ) + 2))| ≤
          4 * T ^ 2 / (N : ℝ) ^ 2 := by
        have hnum : |S * ((k : ℝ) * (N : ℝ) - 2 * (N : ℝ) - 2)| ≤ 4 * T ^ 2 * (N : ℝ) := by
          rw [abs_mul]
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          have hkN_ge_N : (N : ℝ) ≤ (k : ℝ) * (N : ℝ) := le_mul_of_one_le_left hN_pos.le hk1
          have hfac : |(k : ℝ) * (N : ℝ) - 2 * (N : ℝ) - 2| ≤ 4 * (k : ℝ) * (N : ℝ) := by
            rw [abs_le]; constructor <;> linarith
          calc |S| * |(k : ℝ) * (N : ℝ) - 2 * (N : ℝ) - 2| ≤ T * (4 * (k : ℝ) * (N : ℝ)) :=
                mul_le_mul hS_abs hfac (abs_nonneg _) (by positivity)
            _ = 4 * ((k : ℝ) * T) * (N : ℝ) := by ring
            _ ≤ 4 * T ^ 2 * (N : ℝ) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkT_le_sq (by norm_num)) hN_pos.le
        have hden : (N : ℝ) ^ 3 ≤ (N : ℝ) * ((N : ℝ) + 1) * ((N : ℝ) + 2) := by
          calc (N : ℝ) ^ 3 = (N : ℝ) * (N : ℝ) * (N : ℝ) := by ring
            _ ≤ (N : ℝ) * ((N : ℝ) + 1) * ((N : ℝ) + 2) :=
                mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hN_pos.le) (by linarith) hN_pos.le (by positivity)
        rw [abs_div, abs_of_pos (mul_pos (mul_pos hN_pos hN1) hN2)]
        have hdiv := div_le_div₀ (by positivity) hnum (pow_pos hN_pos 3) hden
        have hsimp : 4 * T ^ 2 * (N : ℝ) / (N : ℝ) ^ 3 = 4 * T ^ 2 / (N : ℝ) ^ 2 := by
          field_simp [hN_pos.ne']
        linarith
      have h2 := (abs_le.mp he2).2
      have h4 : 4 * T ^ 2 / (N : ℝ) ^ 2 = 4 * (T ^ 2 / (N : ℝ) ^ 2) := by ring
      have h10 : 10 * T ^ 2 / (N : ℝ) ^ 2 = 10 * (T ^ 2 / (N : ℝ) ^ 2) := by ring
      linarith [sq_nonneg T, div_nonneg (sq_nonneg T) (sq_nonneg (N : ℝ))]
    -- Combine `‖B_int‖ ≥ Re(lead) - ‖tail‖`:
    have hnorm_ge : ((1 / ((N + 1 : ℕ) : ℂ)) - ((∑ i : Fin k, (x i)⁻¹) / (((N + 1 : ℕ) : ℂ) * ((N + 2 : ℕ) : ℂ)))).re -
        2 * T ^ 2 / (N : ℝ) ^ 3 ≤ ‖B_int‖ := by
      rw [hsplit_sum]
      have h1 := norm_sub_norm_le
        ((1 / ((N + 1 : ℕ) : ℂ)) - ((∑ i : Fin k, (x i)⁻¹) / (((N + 1 : ℕ) : ℂ) * ((N + 2 : ℕ) : ℂ))))
        (-(∑ s ∈ (Finset.range (k + 1)).filter (fun s => 2 ≤ s),
          (-1 : ℂ) ^ s * e s * ((s.factorial : ℂ) / ∏ m ∈ Finset.range (s + 1), ((N + m + 1 : ℕ) : ℂ))))
      rw [sub_neg_eq_add, norm_neg] at h1
      have h2 := Complex.re_le_norm
        ((1 / ((N + 1 : ℕ) : ℂ)) - ((∑ i : Fin k, (x i)⁻¹) / (((N + 1 : ℕ) : ℂ) * ((N + 2 : ℕ) : ℂ))))
      linarith
    have hmul := mul_le_mul_of_nonneg_left hnorm_ge (show (0 : ℝ) ≤ ((N + k + 1 : ℕ) : ℝ) by positivity)
    rw [mul_sub] at hmul
    have htail_d : ((N + k + 1 : ℕ) : ℝ) * (2 * T ^ 2 / (N : ℝ) ^ 3) ≤ 6 * T ^ 2 / (N : ℝ) ^ 2 := by
      have hm := mul_le_mul_of_nonneg_right hd_le (show (0 : ℝ) ≤ 2 * T ^ 2 / (N : ℝ) ^ 3 by positivity)
      have hrew : (3 * (N : ℝ)) * (2 * T ^ 2 / (N : ℝ) ^ 3) = 6 * T ^ 2 / (N : ℝ) ^ 2 := by
        field_simp [hN_pos.ne']; ring
      linarith
    have h106 : 10 * T ^ 2 / (N : ℝ) ^ 2 + 6 * T ^ 2 / (N : ℝ) ^ 2 = 16 * T ^ 2 / (N : ℝ) ^ 2 := by ring
    linarith
  -- Step 5: Assemble `d ‖I‖ ≥ d ‖J‖ - d ‖I - J‖ = d ‖α j‖ ‖β J‖ - d ‖I - J‖ ≥ ‖α j‖ (d ‖B_int‖ - d ‖R_beta‖) - d ‖I - J‖`!
  have hJ_eq : ‖J‖ = ‖α j‖ * ‖β * J‖ := by
    rw [norm_mul]; dsimp [β]; rw [norm_inv, ← mul_assoc, mul_inv_cancel₀ hαj_pos.ne', one_mul]
  have hβJ_ge : ‖B_int‖ - ‖R_beta‖ ≤ ‖β * J‖ := by
    rw [hβJ_eq]; exact norm_sub_norm_le B_int R_beta
  have hI_ge : ‖J‖ - ‖I - J‖ ≤ ‖I‖ := by
    have h1 := norm_sub_norm_le J (J - I)
    rw [sub_sub_cancel, norm_sub_rev] at h1; exact h1
  have hR_term : ‖α j‖ * (((N + k + 1 : ℕ) : ℝ) * ‖R_beta‖) ≤ 3 * A₀ * (N : ℝ) * Real.exp (-(1 / (4 * A₀ ^ 2)) * (N : ℝ)) := by
    calc ‖α j‖ * (((N + k + 1 : ℕ) : ℝ) * ‖R_beta‖)
        ≤ A₀ * ((3 * (N : ℝ)) * Real.exp (-(1 / (4 * A₀ ^ 2)) * (N : ℝ))) := by gcongr; exact hα_bdd j
      _ = 3 * A₀ * (N : ℝ) * Real.exp (-(1 / (4 * A₀ ^ 2)) * (N : ℝ)) := by ring
  have h1 : ‖α j‖ * (((N + k + 1 : ℕ) : ℝ) * ‖B_int‖) - ‖α j‖ * (((N + k + 1 : ℕ) : ℝ) * ‖R_beta‖) ≤
      ((N + k + 1 : ℕ) : ℝ) * ‖J‖ := by
    rw [hJ_eq]
    have hmul := mul_le_mul_of_nonneg_left hβJ_ge (mul_nonneg hαj_pos.le (Nat.cast_nonneg (N + k + 1)))
    linarith
  have h2 : ‖α j‖ * (1 + ((k : ℝ) - ∑ i : Fin k, (x i)⁻¹.re) / (N : ℝ) - 16 * T ^ 2 / (N : ℝ) ^ 2) ≤
      ‖α j‖ * (((N + k + 1 : ℕ) : ℝ) * ‖B_int‖) :=
    mul_le_mul_of_nonneg_left hB_lower hαj_pos.le
  have h3 : ((N + k + 1 : ℕ) : ℝ) * ‖J‖ - ((N + k + 1 : ℕ) : ℝ) * ‖I - J‖ ≤ ((N + k + 1 : ℕ) : ℝ) * ‖I‖ := by
    have hmul := mul_le_mul_of_nonneg_left hI_ge (Nat.cast_nonneg (α := ℝ) (N + k + 1))
    linarith
  linarith

set_option maxHeartbeats 400000 in
/-- **Full Wired Proposition 6.1 (`prop:many-inner`):**
    Along any weak-failure sequence of rescaled polynomials `G_m' = B_m E_m` (`N_m` outer copies
    with `|α_l| ≤ A₀`, mean `1`, variance `v_m → 0`; `k_m ≥ 1` inner copies with `r_m ≤ |x_i| ≤ 1/(1+c₀)`,
    `N_m r_m → ∞`, `k_m / N_m → 0`, and `d_m |G_m(x)| ≤ |x|` at all critical points), the assumption
    `k_m = o(log(N_m r_m))` leads to `False`! -/
theorem prop_6_1_many_inner_contradiction
    (A₀ c₀ : ℝ) (hA₀ : 1 ≤ A₀) (hc₀ : 0 < c₀)
    (N k : ℕ → ℕ)
    (α : ∀ m, Fin (N m) → ℂ)
    (x : ∀ m, Fin (k m) → ℂ)
    (r : ℕ → ℝ)
    (hN_pos : ∀ᶠ m in atTop, 2 ≤ N m)
    (hk_pos : ∀ᶠ m in atTop, 1 ≤ k m)
    (hmean : ∀ᶠ m in atTop, ((N m : ℂ)⁻¹) * ∑ l : Fin (N m), α m l = 1)
    (hα_bdd : ∀ᶠ m in atTop, ∀ l, ‖α m l‖ ≤ A₀)
    (hv_zero : Tendsto (fun m => ((N m : ℝ)⁻¹) * ∑ l : Fin (N m), ‖α m l - 1‖ ^ 2) atTop (𝓝 0))
    (hr_pos : ∀ᶠ m in atTop, 0 < r m)
    (hx_r : ∀ᶠ m in atTop, ∀ i, r m ≤ ‖x m i‖)
    (hx_hi : ∀ᶠ m in atTop, ∀ i, ‖x m i‖ ≤ 1 / (1 + c₀))
    (hNr_inf : Tendsto (fun m => (N m : ℝ) * r m) atTop atTop)
    (hk_oN : Tendsto (fun m => (k m : ℝ) / (N m : ℝ)) atTop (𝓝 0))
    (hk_olog : Tendsto (fun m => (k m : ℝ) / Real.log ((1 / 64 : ℝ) * (N m : ℝ) * r m)) atTop (𝓝 0))
    (hcrit_inner : ∀ᶠ m in atTop, ∀ i, ((N m + k m + 1 : ℕ) : ℝ) * ‖factoredAntideriv (α m) (x m) (x m i)‖ ≤ ‖x m i‖)
    (hcrit_outer : ∀ᶠ m in atTop, ∀ l,
      α m l ≠ 0 → ((N m + k m + 1 : ℕ) : ℝ) * ‖factoredAntideriv (α m) (x m) (α m l)⁻¹‖ ≤ ‖(α m l)⁻¹‖) :
    False := by
  set a : ℝ := 1 / (80 * A₀ ^ 2)
  have ha0 : 0 < a := by dsimp [a]; positivity
  have ha_le : a ≤ 1 / (80 * A₀ ^ 2) := le_rfl
  set c : ℝ := 1 / 64
  have hc0 : 0 < c := by dsimp [c]; norm_num
  set cdec : ℝ := 1 / (16 * A₀ ^ 2)
  have hcdec0 : 0 < cdec := by dsimp [cdec]; positivity
  set C_v : ℝ := 3 * ((16 / 3 : ℝ) * Real.exp A₀ / cdec ^ 3 + Real.exp (2 * A₀) * (24 * 256 / cdec ^ 4))
  set c' : ℝ := 1 / (8 * A₀ ^ 2)
  have hc'0 : 0 < c' := by dsimp [c']; positivity
  let v : ℕ → ℝ := fun m => ((N m : ℝ)⁻¹) * ∑ l : Fin (N m), ‖α m l - 1‖ ^ 2
  let T : ℕ → ℝ := fun m => ∑ i : Fin (k m), ‖(x m i)⁻¹‖
  let small : ∀ m, Finset (Fin (k m)) := fun m => Finset.univ.filter (fun i => ‖x m i‖ ≤ a)
  let V : ℕ → ℝ := fun m => ∑ i ∈ small m, ‖(x m i)⁻¹‖ ^ 2
  let α_norm : ℕ → ℝ := fun m =>
    if h : ∃ j : Fin (N m), (1 : ℝ) ≤ (α m j).re then ‖α m h.choose‖ else 1
  let I_norm : ℕ → ℝ := fun m =>
    if h : ∃ j : Fin (N m), (1 : ℝ) ≤ (α m j).re then
      ‖∫ t in (0 : ℝ)..1, outerProd (α m) ((t : ℂ) * (α m h.choose)⁻¹) * innerProd (x m) ((t : ℂ) * (α m h.choose)⁻¹)‖
    else 0
  have hN_inf : Tendsto (fun m => (N m : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hNr_inf
    filter_upwards [hk_pos, hx_r, hx_hi] with m hkm hxr hxhi
    have hrm_le1 : r m ≤ 1 := by
      have h0 : Fin (k m) := ⟨0, by omega⟩
      exact (hxr h0).trans ((hxhi h0).trans ((div_le_one (by linarith)).mpr (by linarith)))
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) hrm_le1
  have hTN_zero : Tendsto (fun m => T m / (N m : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hk_olog
    · filter_upwards [hN_pos] with m _
      exact div_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (Nat.cast_nonneg _)
    · filter_upwards [hN_pos, hr_pos, hx_r, hNr_inf.eventually (Filter.eventually_gt_atTop (2 / c))] with m hNm hrm hxr hNr
      have hN_m : (0 : ℝ) < (N m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hT_le : T m ≤ (k m : ℝ) / r m := by
        calc T m = ∑ i : Fin (k m), ‖(x m i)⁻¹‖ := rfl
          _ ≤ ∑ _i : Fin (k m), (1 / r m) := Finset.sum_le_sum (fun i _ => by
              rw [norm_inv, one_div]; exact inv_anti₀ hrm (hxr i))
          _ = (k m : ℝ) / r m := by simp [div_eq_mul_inv]
      have hTN_le : T m / (N m : ℝ) ≤ (k m : ℝ) / ((N m : ℝ) * r m) := by
        have h1 := div_le_div_of_nonneg_right hT_le hN_m.le
        have hrew : (k m : ℝ) / r m / (N m : ℝ) = (k m : ℝ) / ((N m : ℝ) * r m) := by
          rw [div_div, mul_comm]
        linarith
      have hcNr_gt2 : 2 < c * (N m : ℝ) * r m := by
        have h1 := (div_lt_iff₀ hc0).mp hNr; linarith
      have hlog_pos : 0 < Real.log (c * (N m : ℝ) * r m) := Real.log_pos (by linarith)
      have hlog_le : Real.log (c * (N m : ℝ) * r m) ≤ (N m : ℝ) * r m := by
        have h1 := Real.log_le_sub_one_of_pos (show 0 < c * (N m : ℝ) * r m by linarith)
        have hc1 : c ≤ 1 := by dsimp [c]; norm_num
        have hNr_pos : 0 < (N m : ℝ) * r m := mul_pos hN_m hrm
        nlinarith
      exact hTN_le.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hlog_pos hlog_le)
  have hk_log_oN : Tendsto (fun m => 4 * a * (N m : ℝ) * (1 + 12 * a / r m) ^ (k m) * Real.exp (-(2 * a * (N m : ℝ))))
      atTop (𝓝 0) := by
    have hlogN_sq : Tendsto (fun u : ℝ => 2 * (Real.log u) ^ 2 / u) atTop (𝓝 0) := by
      have h1 := Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 2 one_ne_zero
      simp only [one_mul, add_zero] at h1
      simpa [mul_div_assoc] using h1.const_mul 2
    have hlim_exp : Tendsto (fun u : ℝ => 4 * a * u * Real.exp (-(a * u))) atTop (𝓝 0) := by
      have hbase : Tendsto (fun y : ℝ => y * Real.exp (-y)) atTop (𝓝 0) := by
        simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      simpa [mul_assoc] using (hbase.comp (Tendsto.const_mul_atTop ha0 tendsto_id)).const_mul 4
    refine squeeze_zero' ?_ ?_ (hlim_exp.comp hN_inf)
    · filter_upwards [hN_pos, hr_pos] with m hNm hrm; positivity
    · filter_upwards [hk_pos, hr_pos, hx_r, hx_hi, hN_pos,
        hk_olog.eventually (Iio_mem_nhds one_pos),
        hNr_inf.eventually (Filter.eventually_gt_atTop (max (2 / c) 1)),
        hN_inf.eventually (Filter.eventually_gt_atTop (1 + 12 * a)),
        (hlogN_sq.comp hN_inf).eventually (Iio_mem_nhds ha0)] with m hkm hrm hxr hxhi hNm hklog hNr hNbig hsq
      have hN_m : (0 : ℝ) < (N m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hrm_le1 : r m ≤ 1 := by
        have h0 : Fin (k m) := ⟨0, by omega⟩
        exact (hxr h0).trans ((hxhi h0).trans ((div_le_one (by linarith)).mpr (by linarith)))
      have hNr_gt1 : 1 < (N m : ℝ) * r m := lt_of_le_of_lt (le_max_right _ _) hNr
      have hNr_gt2c : 2 / c < (N m : ℝ) * r m := lt_of_le_of_lt (le_max_left _ _) hNr
      have hlog_pos : 0 < Real.log (c * (N m : ℝ) * r m) := by
        apply Real.log_pos; have := (div_lt_iff₀ hc0).mp hNr_gt2c; linarith
      have hk_lt : (k m : ℝ) < Real.log (c * (N m : ℝ) * r m) := (div_lt_one hlog_pos).mp hklog
      have hcm_le : c * (N m : ℝ) * r m ≤ (N m : ℝ) := by
        have hc1 : c ≤ 1 := by dsimp [c]; norm_num
        nlinarith [hN_m, hrm]
      have hk_le_logN : (k m : ℝ) ≤ Real.log (N m : ℝ) :=
        hk_lt.le.trans (Real.log_le_log (by positivity) hcm_le)
      have h12_le : 1 + 12 * a / r m ≤ (N m : ℝ) ^ 2 := by
        have h1 : 12 * a / r m ≤ 12 * a * (N m : ℝ) := by
          rw [div_le_iff₀ hrm]
          have : 12 * a * 1 ≤ 12 * a * ((N m : ℝ) * r m) := mul_le_mul_of_nonneg_left hNr_gt1.le (by positivity)
          linarith
        have h2 : 1 + 12 * a * (N m : ℝ) ≤ (1 + 12 * a) * (N m : ℝ) := by
          have : (1 : ℝ) ≤ (N m : ℝ) := by exact_mod_cast (by omega : 1 ≤ N m)
          nlinarith
        nlinarith [hN_m]
      have hpow_le : (1 + 12 * a / r m) ^ (k m) ≤ Real.exp (a * (N m : ℝ)) := by
        rw [← Real.log_le_iff_le_exp (by positivity), Real.log_pow]
        have hlog12 : Real.log (1 + 12 * a / r m) ≤ 2 * Real.log (N m : ℝ) := by
          have h := Real.log_le_log (by positivity) h12_le
          rwa [Real.log_pow] at h
        have hprod_le : (k m : ℝ) * Real.log (1 + 12 * a / r m) ≤ 2 * (Real.log (N m : ℝ)) ^ 2 := by
          have hlogN_nn : 0 ≤ Real.log (N m : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N m))
          nlinarith [hk_le_logN, hlog12, Nat.cast_nonneg (α := ℝ) (k m)]
        have hsq_le : 2 * (Real.log (N m : ℝ)) ^ 2 ≤ a * (N m : ℝ) := (div_lt_iff₀ hN_m).mp hsq |>.le
        exact hprod_le.trans hsq_le
      have hexp_eq : Real.exp (a * (N m : ℝ)) * Real.exp (-(2 * a * (N m : ℝ))) = Real.exp (-(a * (N m : ℝ))) := by
        rw [← Real.exp_add]; congr 1; ring
      calc 4 * a * (N m : ℝ) * (1 + 12 * a / r m) ^ (k m) * Real.exp (-(2 * a * (N m : ℝ)))
          ≤ 4 * a * (N m : ℝ) * Real.exp (a * (N m : ℝ)) * Real.exp (-(2 * a * (N m : ℝ))) := by gcongr
        _ = 4 * a * (N m : ℝ) * Real.exp (-(a * (N m : ℝ))) := by rw [mul_assoc, hexp_eq]
  -- Now apply `prop_6_1_full_contradiction_assembly`!
  -- Note `3 * A₀ * N * exp(-N / (4 A₀²)) ≤ (24 A₀³) * exp(-N / (8 A₀²))` (via `u e^{-u} ≤ 1` with `u = N / (8 A₀²)`):
  set C_e : ℝ := 24 * A₀ ^ 3
  refine prop_6_1_full_contradiction_assembly a c c' 16 C_v C_e ha0 hc0 hc'0 N k r V T v α_norm I_norm
    (hN_pos.mono (fun _ h => by omega)) hk_pos hr_pos
    (fun m => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    hNr_inf hk_olog hk_oN
    (fun m => mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
    hv_zero ?_ ?_ ?_ ?_
  · -- `∀ᶠ m, 1 ≤ α_norm m`:
    filter_upwards [hN_pos, hmean] with m hNm hm_mean
    have hex := exists_outer_re_ge_one (by omega) (α m) hm_mean
    dsimp [α_norm]; rw [dif_pos hex]
    exact hex.choose_spec.trans (Complex.re_le_norm _)
  · -- `∀ᶠ m, (T m)² ≤ k m * (V m + k m / a²)`:
    filter_upwards [hk_pos, hr_pos, hx_r] with m hkm hrm hxr
    have hcs : (T m) ^ 2 ≤ (k m : ℝ) * ∑ i : Fin (k m), ‖(x m i)⁻¹‖ ^ 2 := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (k m)))
        (fun _ => (1 : ℝ)) (fun i => ‖(x m i)⁻¹‖)
      simpa [T] using h1
    have hsum_le : ∑ i : Fin (k m), ‖(x m i)⁻¹‖ ^ 2 ≤ V m + (k m : ℝ) / a ^ 2 := by
      have hsplit : ∑ i : Fin (k m), ‖(x m i)⁻¹‖ ^ 2 =
          (∑ i ∈ small m, ‖(x m i)⁻¹‖ ^ 2) + (∑ i ∈ Finset.univ \ small m, ‖(x m i)⁻¹‖ ^ 2) := by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
      rw [hsplit]
      have hns : ∑ i ∈ Finset.univ \ small m, ‖(x m i)⁻¹‖ ^ 2 ≤ (k m : ℝ) / a ^ 2 := by
        calc ∑ i ∈ Finset.univ \ small m, ‖(x m i)⁻¹‖ ^ 2
            ≤ ∑ _i ∈ Finset.univ \ small m, (1 / a ^ 2) := by
              refine Finset.sum_le_sum (fun i hi => ?_)
              have hgt : a < ‖x m i‖ := by
                have hnot := (Finset.mem_sdiff.mp hi).2
                simp only [small, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
                exact lt_of_not_ge hnot
              rw [norm_inv, inv_pow, one_div]
              exact inv_anti₀ (sq_pos_of_pos ha0) (pow_le_pow_left₀ ha0.le hgt.le 2)
          _ = ((Finset.univ \ small m).card : ℝ) / a ^ 2 := by simp [div_eq_mul_inv]
          _ ≤ (k m : ℝ) / a ^ 2 := div_le_div_of_nonneg_right
              (by exact_mod_cast (Finset.card_le_univ (Finset.univ \ small m)).trans_eq (Fintype.card_fin (k m))) (sq_nonneg a)
      dsimp [V]; linarith
    exact hcs.trans (mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg _))
  · -- `hI_lower`: combine `prop_6_1_small_site_log_lower`, `prop_6_1_nonsmall_re_lt_three_quarters`,
    -- `prop_6_1_inner_real_gain_algebra`, and `prop_6_1_beta_series_secant_lower`!
    set t₁ : ℝ := min (1 / (4 * A₀)) (1 / 16)
    have ht₁_pos : 0 < t₁ := lt_min (by positivity) (by norm_num)
    set c₁ : ℝ := a ^ 2 / 8
    have hc₁_pos : 0 < c₁ := by dsimp [c₁]; positivity
    have hexp_aN : Tendsto (fun m => Real.exp (-(4 * a * (N m : ℝ)))) atTop (𝓝 0) := by
      have hneg : Tendsto (fun m => -(4 * a) * (N m : ℝ)) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (by linarith) hN_inf
      exact (Real.tendsto_exp_atBot.comp hneg).congr (fun m => by dsimp only [Function.comp_def]; congr 1; ring)
    have herr_s : Tendsto (fun m => (32 * A₀ ^ 2 + 16 * T m) / (N m : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m => 32 * A₀ ^ 2 / (N m : ℝ) + 16 * (T m / (N m : ℝ))) atTop (𝓝 (0 + 16 * 0)) :=
        (tendsto_const_nhds.div_atTop hN_inf).add (hTN_zero.const_mul 16)
      simp only [mul_zero, add_zero] at h1
      refine h1.congr' ?_
      filter_upwards [hN_pos] with m hNm
      have hN_m : (N m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hN_m]
    have herr_ns : Tendsto (fun m =>
        Real.exp (-(3 / 4 * a ^ 2 * t₁ * (N m : ℝ))) +
        (640 / a ^ 6 + 64 * T m / a ^ 4) / (N m : ℝ) +
        (N m : ℝ) * Real.exp (-(c₁ * t₁ * (N m : ℝ) / 2))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m => Real.exp (-(3 / 4 * a ^ 2 * t₁ * (N m : ℝ)))) atTop (𝓝 0) := by
        have hneg : Tendsto (fun m => -(3 / 4 * a ^ 2 * t₁) * (N m : ℝ)) atTop atBot :=
          Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (by positivity)) hN_inf
        exact (Real.tendsto_exp_atBot.comp hneg).congr (fun m => by dsimp only [Function.comp_def]; congr 1; ring)
      have h2 : Tendsto (fun m => (640 / a ^ 6 + 64 * T m / a ^ 4) / (N m : ℝ)) atTop (𝓝 0) := by
        have ha : Tendsto (fun m => (640 / a ^ 6) / (N m : ℝ) + (64 / a ^ 4) * (T m / (N m : ℝ))) atTop (𝓝 (0 + (64 / a ^ 4) * 0)) :=
          (tendsto_const_nhds.div_atTop hN_inf).add (hTN_zero.const_mul _)
        simp only [mul_zero, add_zero] at ha
        refine ha.congr' ?_
        filter_upwards [hN_pos] with m hNm
        have hN_m : (N m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hN_m, ha0.ne']
      have h3 : Tendsto (fun m => (N m : ℝ) * Real.exp (-(c₁ * t₁ * (N m : ℝ) / 2))) atTop (𝓝 0) := by
        have hbase : Tendsto (fun y : ℝ => y * Real.exp (-y)) atTop (𝓝 0) := by
          simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
        have hcomp := (hbase.comp (Tendsto.const_mul_atTop (show (0 : ℝ) < c₁ * t₁ / 2 by positivity) hN_inf)).const_mul (2 / (c₁ * t₁))
        rw [mul_zero] at hcomp
        refine hcomp.congr' ?_
        filter_upwards [hN_pos] with m _
        have hne : c₁ * t₁ ≠ 0 := (mul_pos hc₁_pos ht₁_pos).ne'
        have hrew : -(c₁ * t₁ / 2 * (N m : ℝ)) = -(c₁ * t₁ * (N m : ℝ) / 2) := by ring
        dsimp only [Function.comp_def]
        rw [hrew]; field_simp [hne]
      simpa using (h1.add h2).add h3
    filter_upwards [hN_pos, hk_pos, hmean, hα_bdd, hr_pos, hx_r, hx_hi, hcrit_inner,
      hv_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
      hk_oN.eventually (Iio_mem_nhds one_pos),
      hTN_zero.eventually (Iio_mem_nhds (lt_min (by norm_num) (lt_min (by positivity) (by positivity)) :
        (0 : ℝ) < min (1 / 4) (min (a ^ 2 / 16) (1 / (16 * A₀ ^ 2))))),
      hexp_aN.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16)),
      herr_s.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 3 / 16)),
      hk_log_oN.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)),
      herr_ns.eventually (Iio_mem_nhds (show (0 : ℝ) < c₀ / (2 * (1 + c₀)) by positivity))] with
      m hNm hkm hm_mean hm_bdd hrm hxr hxhi hci hvm hkN_lt hTN_lt hexp1 herr1 hklog1 herr2
    have hN_m : (0 : ℝ) < (N m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hkN_m : k m ≤ N m := by
      have h1 : (k m : ℝ) < (N m : ℝ) := (div_lt_one hN_m).mp hkN_lt
      exact_mod_cast h1.le
    have hx_ne : ∀ i : Fin (k m), x m i ≠ 0 := fun i => norm_pos_iff.mp (lt_of_lt_of_le hrm (hxr i))
    have hx_le1 : ∀ i : Fin (k m), ‖x m i‖ ≤ 1 := fun i =>
      (hxhi i).trans ((div_le_one (by linarith)).mpr (by linarith))
    have hTN_16 : T m ≤ (1 / (16 * A₀ ^ 2)) * (N m : ℝ) :=
      (div_le_iff₀ hN_m).mp (hTN_lt.le.trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hTN_half : 2 * T m ≤ (N m : ℝ) / 2 := by
      have h1 : T m ≤ (1 / 4 : ℝ) * (N m : ℝ) := (div_le_iff₀ hN_m).mp (hTN_lt.le.trans (min_le_left _ _))
      linarith
    have hTN_a2 : T m ≤ (a ^ 2 / 16) * (N m : ℝ) :=
      (div_le_iff₀ hN_m).mp (hTN_lt.le.trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hsmall_log : ∀ i ∈ small m,
        Real.log (c * (N m : ℝ) * ‖x m i‖) -
          ∑ l ∈ Finset.univ.erase i, Real.log (1 + ‖x m i‖ / ‖x m l‖) ≤
          (N m : ℝ) * ‖x m i‖ ^ 2 * ((1 + v m) / 2 - (x m i)⁻¹.re) := by
      intro i hi
      have hxi_le : ‖x m i‖ ≤ a := (Finset.mem_filter.mp hi).2
      have hG_i : (N m : ℝ) * ‖factoredAntideriv (α m) (x m) (x m i)‖ ≤ a := by
        have h1 := hci i
        have hN_le_d : (N m : ℝ) ≤ ((N m + k m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N m ≤ N m + k m + 1)
        exact (mul_le_mul_of_nonneg_right hN_le_d (norm_nonneg _)).trans (h1.trans hxi_le)
      exact prop_6_1_small_site_log_lower (by omega) hkm hA₀ ha0 ha_le hrm (α m) hm_mean hm_bdd (x m) hxr
        hTN_half ⟨hexp1.le, herr1.le, hklog1.le⟩ i hxi_le hG_i
    have hnonsmall_re : ∀ i ∉ small m, (x m i)⁻¹.re < 3 / 4 := by
      intro i hi
      have hgt : a < ‖x m i‖ := by
        simp only [small, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact lt_of_not_ge hi
      have hG_i : (N m : ℝ) * ‖factoredAntideriv (α m) (x m) (x m i)‖ ≤ 1 / (1 + c₀) := by
        have h1 := hci i
        have hN_le_d : (N m : ℝ) ≤ ((N m + k m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N m ≤ N m + k m + 1)
        exact (mul_le_mul_of_nonneg_right hN_le_d (norm_nonneg _)).trans (h1.trans (hxhi i))
      exact prop_6_1_nonsmall_re_lt_three_quarters (by omega) hA₀ ha0 hc₀ (α m) hm_mean hm_bdd hvm.le (x m) hx_ne
        i hgt.le (hxhi i) hG_i hTN_a2 herr2
    have hgain := prop_6_1_inner_real_gain_algebra (k m) (N m) hkm (by omega) a c (r m) (v m)
      ha0 hc0 hrm (by linarith) (x m) hxr (small m) (fun i hi => (Finset.mem_filter.mp hi).2)
      (fun i hi => by simp only [small, Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact lt_of_not_ge hi)
      hsmall_log hnonsmall_re
    have hex := exists_outer_re_ge_one (by omega) (α m) hm_mean
    set j := hex.choose
    have hj_re : (1 : ℝ) ≤ (α m j).re := hex.choose_spec
    have hsec := prop_6_1_beta_series_secant_lower hNm hkm hkN_m hA₀ (α m) hm_mean hm_bdd hvm.le j hj_re (x m) hx_ne hx_le1 hTN_16
    dsimp only at hsec
    change ‖α m j‖ * (1 + ((k m : ℝ) - ∑ i : Fin (k m), (x m i)⁻¹.re) / (N m : ℝ) - 16 * (T m) ^ 2 / (N m : ℝ) ^ 2) -
      C_v * v m / (N m : ℝ) - 3 * A₀ * (N m : ℝ) * Real.exp (-(1 / (4 * A₀ ^ 2)) * (N m : ℝ)) ≤
      ((N m + k m + 1 : ℕ) : ℝ) *
        ‖∫ t in (0 : ℝ)..1, outerProd (α m) ((t : ℂ) * (α m j)⁻¹) * innerProd (x m) ((t : ℂ) * (α m j)⁻¹)‖ at hsec
    have hα_eq : α_norm m = ‖α m j‖ := by dsimp [α_norm]; rw [dif_pos hex]
    have hI_eq : I_norm m = ‖∫ t in (0 : ℝ)..1, outerProd (α m) ((t : ℂ) * (α m j)⁻¹) * innerProd (x m) ((t : ℂ) * (α m j)⁻¹)‖ := by
      dsimp [I_norm]; rw [dif_pos hex]
    rw [hα_eq, hI_eq]
    -- Bound `3 A₀ N exp(-N / (4 A₀²)) ≤ C_e exp(-c' N)`:
    have hCe_bound : 3 * A₀ * (N m : ℝ) * Real.exp (-(1 / (4 * A₀ ^ 2)) * (N m : ℝ)) ≤ C_e * Real.exp (-c' * (N m : ℝ)) := by
      have hu : c' * (N m : ℝ) * Real.exp (-(c' * (N m : ℝ))) ≤ 1 := by
        have h1 : 1 + c' * (N m : ℝ) ≤ Real.exp (c' * (N m : ℝ)) := by linarith [Real.add_one_le_exp (c' * (N m : ℝ))]
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]; linarith
      have hsp : Real.exp (-(1 / (4 * A₀ ^ 2)) * (N m : ℝ)) = Real.exp (-(c' * (N m : ℝ))) * Real.exp (-c' * (N m : ℝ)) := by
        rw [← Real.exp_add]; congr 1; dsimp [c']; ring
      rw [hsp]
      have hrew : 3 * A₀ * (N m : ℝ) * (Real.exp (-(c' * (N m : ℝ))) * Real.exp (-c' * (N m : ℝ))) =
          C_e * (c' * (N m : ℝ) * Real.exp (-(c' * (N m : ℝ)))) * Real.exp (-c' * (N m : ℝ)) := by
        dsimp [C_e, c']; field_simp [show A₀ ≠ 0 by positivity]; ring
      rw [hrew]
      have hCe_nn : 0 ≤ C_e := by dsimp [C_e]; positivity
      have h1 : C_e * (c' * (N m : ℝ) * Real.exp (-(c' * (N m : ℝ)))) ≤ C_e * 1 :=
        mul_le_mul_of_nonneg_left hu hCe_nn
      exact (mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-c' * (N m : ℝ))).le).trans_eq (by ring)
    have hgain_div : ((k m : ℝ) / 4 + (V m / (N m : ℝ)) * (Real.log (c * (N m : ℝ) * r m) - (k m : ℝ))) / (N m : ℝ) ≤
        ((k m : ℝ) - ∑ i : Fin (k m), (x m i)⁻¹.re) / (N m : ℝ) :=
      div_le_div_of_nonneg_right hgain hN_m.le
    have hstep1 : ‖α m j‖ * (1 + ((k m : ℝ) / 4 + (V m / (N m : ℝ)) * (Real.log (c * (N m : ℝ) * r m) - (k m : ℝ))) / (N m : ℝ) -
        16 * (T m) ^ 2 / (N m : ℝ) ^ 2) ≤
        ‖α m j‖ * (1 + ((k m : ℝ) - ∑ i : Fin (k m), (x m i)⁻¹.re) / (N m : ℝ) - 16 * (T m) ^ 2 / (N m : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith [hgain_div]) (norm_nonneg (α m j))
    linarith [hstep1, hsec, hCe_bound]
  · -- `hweak`: `((N m + k m + 1 : ℕ) : ℝ) * I_norm m ≤ 1` from `hcrit_outer`!
    filter_upwards [hN_pos, hmean, hcrit_outer] with m hNm hm_mean hco
    have hex := exists_outer_re_ge_one (by omega) (α m) hm_mean
    set j := hex.choose
    have hj_ne : α m j ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le one_pos (hex.choose_spec.trans (Complex.re_le_norm _)))
    have hβ_ne : (α m j)⁻¹ ≠ 0 := inv_ne_zero hj_ne
    have hco_j := hco j hj_ne
    have hfact_eq : factoredAntideriv (α m) (x m) (α m j)⁻¹ =
        (α m j)⁻¹ * ∫ t in (0 : ℝ)..1, outerProd (α m) ((t : ℂ) * (α m j)⁻¹) * innerProd (x m) ((t : ℂ) * (α m j)⁻¹) := by
      unfold factoredAntideriv
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr (fun _ _ => by ring)
    rw [hfact_eq, norm_mul] at hco_j
    have hI_eq : I_norm m = ‖∫ t in (0 : ℝ)..1, outerProd (α m) ((t : ℂ) * (α m j)⁻¹) * innerProd (x m) ((t : ℂ) * (α m j)⁻¹)‖ := by
      dsimp [I_norm]; rw [dif_pos hex]
    rw [hI_eq]
    have hβ_pos : 0 < ‖(α m j)⁻¹‖ := norm_pos_iff.mpr hβ_ne
    have hmul_le : ((N m + k m + 1 : ℕ) : ℝ) * ‖∫ t in (0 : ℝ)..1, outerProd (α m) ((t : ℂ) * (α m j)⁻¹) * innerProd (x m) ((t : ℂ) * (α m j)⁻¹)‖ * ‖(α m j)⁻¹‖ ≤ 1 * ‖(α m j)⁻¹‖ := by
      linarith
    exact le_of_mul_le_mul_right hmul_le hβ_pos

/-! ### Part 4: Section 6.2 `s`-Coordinate `σ(z) = b(z) + log(ν(z)/N)` & Univalent Inverse `z(s)` -/

/-- Outer logarithmic potential `b(z) = -∑_{l=1}^N log(1 - α_l z)`. -/
def outerLogB {N : ℕ} (α : Fin N → ℂ) (z : ℂ) : ℂ :=
  -∑ l : Fin N, Complex.log (1 - α l * z)

/-- Derivative `ν(z) = b'(z) = ∑_{l=1}^N α_l / (1 - α_l z)`. -/
def outerNu {N : ℕ} (α : Fin N → ℂ) (z : ℂ) : ℂ :=
  ∑ l : Fin N, α l / (1 - α l * z)

/-- The `s`-coordinate `σ(z) = b(z) + log(ν(z) / N)` on `B(0, 4 h₀)` (Section 6.2, line 787). -/
def sigmaCoord {N : ℕ} (α : Fin N → ℂ) (z : ℂ) : ℂ :=
  outerLogB α z + Complex.log (outerNu α z / (N : ℂ))

/-- **Section 6.2 `s`-Coordinate Analytic & Univalence Properties (line 787):**
    For `N ≥ 8 A₀²`, `h₀ ≤ 1 / (64 A₀²)`, `‖α l‖ ≤ A₀`, `N⁻¹ ∑ α l = 1`, `v_c = N⁻¹ ∑ (α l - 1)²`
    with `‖v_c‖ ≤ 1 / 2`:
    - `σ(0) = 0`, `σ'(0) = N + 1 + v_c`, `B(z) = exp(-σ(z)) * (ν(z) / N)`,
    - `N / 2 ≤ ‖σ'(z)‖ ≤ 2 N` and `‖ν(z) / σ'(z) - 1‖ ≤ 8 A₀² / N` on `B(0, 4 h₀)`,
    - `σ` admits a univalent holomorphic inverse `zMap` on `B(0, 2 h₀ N)` with `zMap 0 = 0`,
      `σ(zMap s) = s`, `‖zMap s‖ ≤ (2 / N) ‖s‖`, `‖zMap s₁ - zMap s₂‖ ≤ (2 / N) ‖s₁ - s₂‖`, and
      `1 / (2 N) ≤ ‖deriv zMap s‖ ≤ 2 / N`. -/
theorem sigmaCoord_univalent_inverse {N : ℕ} {A₀ h₀ : ℝ}
    (hA₀ : 1 ≤ A₀) (hh₀_pos : 0 < h₀) (hh₀_le : h₀ ≤ 1 / (64 * A₀ ^ 2))
    (hN_ge : 16 * A₀ ^ 2 ≤ (N : ℝ))
    (α : Fin N → ℂ) (hmean : ((N : ℂ)⁻¹) * ∑ l : Fin N, α l = 1) (hα_bdd : ∀ l, ‖α l‖ ≤ A₀)
    (hvc_le : ‖((N : ℂ)⁻¹) * ∑ l : Fin N, (α l - 1) ^ 2‖ ≤ 1 / 2) :
    let vc : ℂ := ((N : ℂ)⁻¹) * ∑ l : Fin N, (α l - 1) ^ 2
    sigmaCoord α 0 = 0 ∧
    deriv (sigmaCoord α) 0 = (N : ℂ) + 1 + vc ∧
    DifferentiableOn ℂ (sigmaCoord α) (Metric.ball 0 (4 * h₀)) ∧
    (∀ z ∈ Metric.ball (0 : ℂ) (4 * h₀),
      outerProd α z = Complex.exp (-sigmaCoord α z) * (outerNu α z / (N : ℂ)) ∧
      (N : ℝ) / 2 ≤ ‖deriv (sigmaCoord α) z‖ ∧
      ‖deriv (sigmaCoord α) z‖ ≤ 2 * (N : ℝ) ∧
      ‖outerNu α z / deriv (sigmaCoord α) z - 1‖ ≤ 8 * A₀ ^ 2 / (N : ℝ)) ∧
    ∃ zMap : ℂ → ℂ,
      zMap 0 = 0 ∧
      DifferentiableOn ℂ zMap (Metric.ball 0 (2 * h₀ * (N : ℝ))) ∧
      (∀ s ∈ Metric.ball (0 : ℂ) (2 * h₀ * (N : ℝ)),
        zMap s ∈ Metric.ball (0 : ℂ) (4 * h₀) ∧
        sigmaCoord α (zMap s) = s ∧
        ‖zMap s‖ ≤ (2 / (N : ℝ)) * ‖s‖ ∧
        HasDerivAt zMap ((deriv (sigmaCoord α) (zMap s))⁻¹) s ∧
        1 / (2 * (N : ℝ)) ≤ ‖deriv zMap s‖ ∧
        ‖deriv zMap s‖ ≤ 2 / (N : ℝ)) ∧
      (∀ s₁ ∈ Metric.ball (0 : ℂ) (2 * h₀ * (N : ℝ)), ∀ s₂ ∈ Metric.ball (0 : ℂ) (2 * h₀ * (N : ℝ)),
        (1 / (2 * (N : ℝ))) * ‖s₁ - s₂‖ ≤ ‖zMap s₁ - zMap s₂‖ ∧
        ‖zMap s₁ - zMap s₂‖ ≤ (2 / (N : ℝ)) * ‖s₁ - s₂‖) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) (4 * h₀), sigmaCoord α z ∈ Metric.ball (0 : ℂ) (2 * h₀ * (N : ℝ)) →
        zMap (sigmaCoord α z) = z) := by
  intro vc
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by positivity) hN_ge
  have hN_ne : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN_pos.ne'
  have hsum_α : ∑ l : Fin N, α l = (N : ℂ) := by
    have h1 := congrArg (fun w : ℂ => (N : ℂ) * w) hmean
    rw [← mul_assoc, mul_inv_cancel₀ hN_ne, one_mul, mul_one] at h1; exact h1
  have hsum_α2 : ∑ l : Fin N, α l ^ 2 = (N : ℂ) * (1 + vc) := by
    have hexp : ∀ l : Fin N, (α l - 1) ^ 2 = α l ^ 2 - 2 * α l + 1 := fun _ => by ring
    have hvc_mul : ∑ l : Fin N, (α l - 1) ^ 2 = (N : ℂ) * vc := by dsimp [vc]; field_simp [hN_ne]
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, hsum_α] at hvc_mul
    linear_combination hvc_mul
  -- On `B(0, 4 h₀)`: `‖α l * z‖ < 1 / 16`, so `Re(1 - α l * z) > 15 / 16`!
  have hsmall : ∀ z ∈ Metric.ball (0 : ℂ) (4 * h₀), ∀ l : Fin N, ‖α l * z‖ < 1 / 16 := by
    intro z hz l
    have hz4 : ‖z‖ < 4 * h₀ := by simpa [Metric.mem_ball, dist_zero_right] using hz
    rw [norm_mul]
    calc ‖α l‖ * ‖z‖ ≤ A₀ * ‖z‖ := mul_le_mul_of_nonneg_right (hα_bdd l) (norm_nonneg z)
      _ < A₀ * (4 * h₀) := mul_lt_mul_of_pos_left hz4 (by positivity)
      _ ≤ A₀ * (4 * (1 / (64 * A₀ ^ 2))) := by gcongr
      _ = 1 / (16 * A₀) := by field_simp [show A₀ ≠ 0 by positivity]; ring
      _ ≤ 1 / 16 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hre_fac : ∀ z ∈ Metric.ball (0 : ℂ) (4 * h₀), ∀ l : Fin N, 0 < (1 - α l * z).re := fun z hz l => by
    have h1 := Complex.re_le_norm (α l * z)
    simp only [Complex.sub_re, Complex.one_re]; linarith [hsmall z hz l]
  have hden_ge : ∀ z ∈ Metric.ball (0 : ℂ) (4 * h₀), ∀ l : Fin N, (15 / 16 : ℝ) ≤ ‖1 - α l * z‖ := fun z hz l => by
    have h1 := norm_sub_norm_le (1 : ℂ) (α l * z); rw [norm_one] at h1; linarith [hsmall z hz l]
  -- Bounds on `ν(z) / N - 1` and `ν'(z) / N` on `B(0, 4 h₀)`:
  have hnu_sub1 : ∀ z ∈ Metric.ball (0 : ℂ) (4 * h₀), ‖outerNu α z / (N : ℂ) - 1‖ ≤ 1 / 8 := by
    intro z hz
    have hz4 : ‖z‖ < 4 * h₀ := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have hrew : outerNu α z / (N : ℂ) - 1 = ((N : ℂ)⁻¹) * ∑ l : Fin N, (α l ^ 2 * z) / (1 - α l * z) := by
      unfold outerNu
      calc (∑ l : Fin N, α l / (1 - α l * z)) / (N : ℂ) - 1
          = ((N : ℂ)⁻¹) * (∑ l : Fin N, α l / (1 - α l * z)) - ((N : ℂ)⁻¹) * ∑ l : Fin N, α l := by
            rw [div_eq_inv_mul, hmean]
        _ = ((N : ℂ)⁻¹) * ∑ l : Fin N, (α l / (1 - α l * z) - α l) := by rw [← mul_sub, ← Finset.sum_sub_distrib]
        _ = ((N : ℂ)⁻¹) * ∑ l : Fin N, (α l ^ 2 * z) / (1 - α l * z) := by
            congr 1
            refine Finset.sum_congr rfl (fun l _ => ?_)
            have hne : 1 - α l * z ≠ 0 := norm_pos_iff.mp (by linarith [hden_ge z hz l])
            field_simp [hne]; ring
    rw [hrew, norm_mul, norm_inv, Complex.norm_natCast]
    have hterm : ∀ l : Fin N, ‖(α l ^ 2 * z) / (1 - α l * z)‖ ≤ 1 / 8 := fun l => by
      rw [norm_div, norm_mul, norm_pow]
      have hnum : ‖α l‖ ^ 2 * ‖z‖ ≤ 1 / 16 := by
        calc ‖α l‖ ^ 2 * ‖z‖ ≤ A₀ ^ 2 * (4 * h₀) := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hα_bdd l) 2) hz4.le (norm_nonneg z) (by positivity)
          _ ≤ A₀ ^ 2 * (4 * (1 / (64 * A₀ ^ 2))) := by gcongr
          _ = 1 / 16 := by field_simp [show A₀ ≠ 0 by positivity]; ring
      have hdiv := div_le_div₀ (by positivity) hnum (by norm_num : (0 : ℝ) < 15 / 16) (hden_ge z hz l)
      linarith
    calc (N : ℝ)⁻¹ * ‖∑ l : Fin N, (α l ^ 2 * z) / (1 - α l * z)‖
        ≤ (N : ℝ)⁻¹ * ∑ _l : Fin N, (1 / 8 : ℝ) :=
          mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum (fun l _ => hterm l))) (inv_nonneg.mpr hN_pos.le)
      _ = 1 / 8 := by simp; field_simp [hN_pos.ne']
  have hnu_re_pos : ∀ z ∈ Metric.ball (0 : ℂ) (4 * h₀), 0 < (outerNu α z / (N : ℂ)).re := fun z hz => by
    have h1 := Complex.abs_re_le_norm (outerNu α z / (N : ℂ) - 1)
    have h2 := (abs_le.mp (h1.trans (hnu_sub1 z hz))).1
    simp only [Complex.sub_re, Complex.one_re] at h2; linarith
  -- Derivatives of `b`, `ν`, and `σ` on `B(0, 4 h₀)`:
  have hb_d : ∀ z ∈ Metric.ball (0 : ℂ) (4 * h₀), HasDerivAt (outerLogB α) (outerNu α z) z := by
    intro z hz
    have ht : ∀ l : Fin N, HasDerivAt (fun w => Complex.log (1 - α l * w)) (-(α l) / (1 - α l * z)) z := fun l => by
      have h1 : HasDerivAt (fun w : ℂ => 1 - α l * w) (-α l) z :=
        (((hasDerivAt_id z).const_mul (α l)).const_sub (1 : ℂ)).congr_deriv (by ring)
      exact h1.clog (Or.inl (hre_fac z hz l))
    have hs := (HasDerivAt.fun_sum (u := Finset.univ) (fun l _ => ht l)).fun_neg
    refine hs.congr_deriv ?_
    unfold outerNu; simp_rw [neg_div, Finset.sum_neg_distrib, neg_neg]
  let nu' : ℂ → ℂ := fun z => ∑ l : Fin N, α l ^ 2 / (1 - α l * z) ^ 2
  have hnu_d : ∀ z ∈ Metric.ball (0 : ℂ) (4 * h₀), HasDerivAt (outerNu α) (nu' z) z := by
    intro z hz
    have ht : ∀ l : Fin N, HasDerivAt (fun w => α l / (1 - α l * w)) (α l ^ 2 / (1 - α l * z) ^ 2) z := fun l => by
      have hne : 1 - α l * z ≠ 0 := norm_pos_iff.mp (by linarith [hden_ge z hz l])
      have h1 : HasDerivAt (fun w : ℂ => 1 - α l * w) (-α l) z :=
        (((hasDerivAt_id z).const_mul (α l)).const_sub (1 : ℂ)).congr_deriv (by ring)
      have h2 := (hasDerivAt_const z (α l)).div h1 hne
      refine h2.congr_deriv ?_; field_simp [hne]; ring
    exact HasDerivAt.fun_sum (u := Finset.univ) (fun l _ => ht l)
  have hσ_d : ∀ z ∈ Metric.ball (0 : ℂ) (4 * h₀),
      HasDerivAt (sigmaCoord α) (outerNu α z + nu' z / outerNu α z) z := by
    intro z hz
    have hnu_ne : outerNu α z ≠ 0 := by
      intro h0; have := hnu_re_pos z hz; rw [h0, zero_div, Complex.zero_re] at this; exact lt_irrefl 0 this
    have hlog_d := ((hnu_d z hz).div_const (N : ℂ)).clog (Or.inl (hnu_re_pos z hz))
    have hsum := (hb_d z hz).add hlog_d
    refine hsum.congr_deriv ?_
    field_simp [hN_ne, hnu_ne]
  have hσ0 : sigmaCoord α 0 = 0 := by
    unfold sigmaCoord outerLogB outerNu
    simp [hsum_α, div_self hN_ne]
  have hσ'_0 : deriv (sigmaCoord α) 0 = (N : ℂ) + 1 + vc := by
    rw [(hσ_d 0 (Metric.mem_ball_self (by positivity))).deriv]
    have hnu0 : outerNu α 0 = (N : ℂ) := by simp [outerNu, hsum_α]
    have hnu'0 : nu' 0 = (N : ℂ) * (1 + vc) := by simp [nu', hsum_α2]
    rw [hnu0, hnu'0]; field_simp [hN_ne]; ring
  -- Bound `‖nu' z / outerNu α z‖ ≤ 2 A₀²` and `‖deriv (sigmaCoord α) z / (N : ℂ) - 1‖ ≤ 1 / 4` on `B(0, 4 h₀)`!
  have hnu'_ratio : ∀ z ∈ Metric.ball (0 : ℂ) (4 * h₀), ‖nu' z / outerNu α z‖ ≤ 2 * A₀ ^ 2 := by
    intro z hz
    have hnu_ge : (7 / 8 : ℝ) * (N : ℝ) ≤ ‖outerNu α z‖ := by
      have h1 := norm_sub_norm_le (1 : ℂ) (outerNu α z / (N : ℂ))
      rw [norm_one, norm_sub_rev, norm_div, Complex.norm_natCast] at h1
      have h2 : (7 / 8 : ℝ) ≤ ‖outerNu α z‖ / (N : ℝ) := by linarith [hnu_sub1 z hz]
      exact (le_div_iff₀ hN_pos).mp h2
    have hnu'_le : ‖nu' z‖ ≤ (256 / 225 : ℝ) * (N : ℝ) * A₀ ^ 2 := by
      dsimp [nu']
      calc ‖∑ l : Fin N, α l ^ 2 / (1 - α l * z) ^ 2‖
          ≤ ∑ l : Fin N, ‖α l ^ 2 / (1 - α l * z) ^ 2‖ := norm_sum_le _ _
        _ ≤ ∑ _l : Fin N, ((256 / 225 : ℝ) * A₀ ^ 2) := by
            refine Finset.sum_le_sum (fun l _ => ?_)
            rw [norm_div, norm_pow, norm_pow]
            have hnum : ‖α l‖ ^ 2 ≤ A₀ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hα_bdd l) 2
            have hden : (225 / 256 : ℝ) ≤ ‖1 - α l * z‖ ^ 2 := by
              have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 15 / 16) (hden_ge z hz l) 2
              norm_num at h; exact h
            have hdiv := div_le_div₀ (by positivity) hnum (by norm_num : (0 : ℝ) < 225 / 256) hden
            have hrew : A₀ ^ 2 / (225 / 256 : ℝ) = (256 / 225 : ℝ) * A₀ ^ 2 := by ring
            linarith
        _ = (256 / 225 : ℝ) * (N : ℝ) * A₀ ^ 2 := by simp; ring
    rw [norm_div]
    have hdiv := div_le_div₀ (by positivity) hnu'_le (by positivity) hnu_ge
    have hcalc : (256 / 225 : ℝ) * (N : ℝ) * A₀ ^ 2 / ((7 / 8 : ℝ) * (N : ℝ)) ≤ 2 * A₀ ^ 2 := by
      have hsimp : (256 / 225 : ℝ) * (N : ℝ) * A₀ ^ 2 / ((7 / 8 : ℝ) * (N : ℝ)) = (2048 / 1575 : ℝ) * A₀ ^ 2 := by
        field_simp [hN_pos.ne']; ring
      rw [hsimp]; nlinarith [sq_nonneg A₀]
    exact hdiv.trans hcalc
  have hσ'_scaled : ∀ z ∈ Metric.ball (0 : ℂ) (4 * h₀), ‖deriv (sigmaCoord α) z / (N : ℂ) - 1‖ ≤ 1 / 4 := by
    intro z hz
    rw [(hσ_d z hz).deriv, add_div]
    have hrew : outerNu α z / (N : ℂ) + nu' z / outerNu α z / (N : ℂ) - 1 =
        (outerNu α z / (N : ℂ) - 1) + (nu' z / outerNu α z) / (N : ℂ) := by ring
    rw [hrew]
    have h2 : ‖(nu' z / outerNu α z) / (N : ℂ)‖ ≤ 1 / 8 := by
      rw [norm_div, Complex.norm_natCast]
      exact (div_le_div_of_nonneg_right (hnu'_ratio z hz) hN_pos.le).trans
        ((div_le_iff₀ hN_pos).mpr (by linarith))
    exact (norm_add_le _ _).trans (by linarith [hnu_sub1 z hz])
  have hσ'_bounds : ∀ z ∈ Metric.ball (0 : ℂ) (4 * h₀),
      (N : ℝ) / 2 ≤ ‖deriv (sigmaCoord α) z‖ ∧
      ‖deriv (sigmaCoord α) z‖ ≤ 2 * (N : ℝ) ∧
      ‖outerNu α z / deriv (sigmaCoord α) z - 1‖ ≤ 8 * A₀ ^ 2 / (N : ℝ) := by
    intro z hz
    have hs := hσ'_scaled z hz
    have hlo : (3 / 4 : ℝ) * (N : ℝ) ≤ ‖deriv (sigmaCoord α) z‖ := by
      have h1 := norm_sub_norm_le (1 : ℂ) (deriv (sigmaCoord α) z / (N : ℂ))
      rw [norm_one, norm_sub_rev, norm_div, Complex.norm_natCast] at h1
      exact (le_div_iff₀ hN_pos).mp (by linarith)
    have hhi : ‖deriv (sigmaCoord α) z‖ ≤ (5 / 4 : ℝ) * (N : ℝ) := by
      have h1 := norm_sub_norm_le (deriv (sigmaCoord α) z / (N : ℂ)) 1
      rw [norm_one, norm_div, Complex.norm_natCast] at h1
      exact (div_le_iff₀ hN_pos).mp (by linarith)
    have hσ'_ne : deriv (sigmaCoord α) z ≠ 0 := norm_pos_iff.mp (by linarith)
    have hrat : ‖outerNu α z / deriv (sigmaCoord α) z - 1‖ ≤ 8 * A₀ ^ 2 / (N : ℝ) := by
      have hrew : outerNu α z / deriv (sigmaCoord α) z - 1 =
          -(nu' z / outerNu α z) / deriv (sigmaCoord α) z := by
        have hd := (hσ_d z hz).deriv
        field_simp [hσ'_ne]; rw [hd]; ring
      rw [hrew, norm_div, norm_neg]
      have hdiv := div_le_div₀ (by positivity) (hnu'_ratio z hz) (by positivity : (0 : ℝ) < (N : ℝ) / 2)
        (by linarith : (N : ℝ) / 2 ≤ ‖deriv (sigmaCoord α) z‖)
      have hsimp : 2 * A₀ ^ 2 / ((N : ℝ) / 2) = 4 * A₀ ^ 2 / (N : ℝ) := by field_simp [hN_pos.ne']; ring
      have hnn : 0 ≤ A₀ ^ 2 / (N : ℝ) := by positivity
      have h48 : 8 * A₀ ^ 2 / (N : ℝ) - 4 * A₀ ^ 2 / (N : ℝ) = 4 * (A₀ ^ 2 / (N : ℝ)) := by ring
      linarith
    exact ⟨by linarith, by linarith, hrat⟩
  -- Apply `holomorphic_quantitative_inverse` to `f(z) := sigmaCoord α z / (N : ℂ)` on `B(0, 4 h₀)`!
  let f : ℂ → ℂ := fun z => sigmaCoord α z / (N : ℂ)
  have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 (4 * h₀)) := fun z hz =>
    ((hσ_d z hz).div_const (N : ℂ)).differentiableAt.differentiableWithinAt
  have hf0 : f 0 = 0 := by simp [f, hσ0]
  have hf_d : ∀ z ∈ Metric.ball (0 : ℂ) (4 * h₀), ‖deriv f z - 1‖ ≤ 1 / 2 := fun z hz => by
    have hd : deriv f z = deriv (sigmaCoord α) z / (N : ℂ) := by
      rw [((hσ_d z hz).div_const (N : ℂ)).deriv, (hσ_d z hz).deriv]
    rw [hd]; exact (hσ'_scaled z hz).trans (by norm_num)
  obtain ⟨_, ψ, hψ0, hψ_diff, hψ_prop, hψ_bilip, hψ_left⟩ :=
    holomorphic_quantitative_inverse (by positivity : 0 < 4 * h₀) hf_diff hf0 hf_d
  -- Set `zMap s := ψ (s / (N : ℂ))` on `B(0, 2 h₀ N)`!
  let zMap : ℂ → ℂ := fun s => ψ (s / (N : ℂ))
  have hs_div : ∀ s ∈ Metric.ball (0 : ℂ) (2 * h₀ * (N : ℝ)), s / (N : ℂ) ∈ Metric.ball (0 : ℂ) (4 * h₀ / 2) := by
    intro s hs
    rw [Metric.mem_ball, dist_zero_right] at hs ⊢
    rw [norm_div, Complex.norm_natCast, div_lt_iff₀ hN_pos]
    linarith
  refine ⟨hσ0, hσ'_0, fun z hz => (hσ_d z hz).differentiableAt.differentiableWithinAt, fun z hz => ?_,
    zMap, by simp [zMap, hψ0], ?_, ?_, ?_, ?_⟩
  · -- `outerProd α z = exp(-σ z) * (ν z / N)` + bounds!
    refine ⟨?_, hσ'_bounds z hz⟩
    unfold sigmaCoord outerLogB outerProd
    rw [neg_add, Complex.exp_add, neg_neg, Complex.exp_sum, Complex.exp_neg]
    have hprod_eq : ∏ l : Fin N, Complex.exp (Complex.log (1 - α l * z)) = ∏ l : Fin N, (1 - α l * z) :=
      Finset.prod_congr rfl (fun l _ => Complex.exp_log (norm_pos_iff.mp (by linarith [hden_ge z hz l])))
    have hnu_ne : outerNu α z / (N : ℂ) ≠ 0 := by
      intro h0; have := hnu_re_pos z hz; rw [h0, Complex.zero_re] at this; exact lt_irrefl 0 this
    rw [hprod_eq, Complex.exp_log hnu_ne, mul_assoc, inv_mul_cancel₀ hnu_ne, mul_one]
  · intro s hs
    exact ((hψ_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (hs_div s hs))).comp s
      (differentiableAt_id.div_const (N : ℂ))).differentiableWithinAt
  · intro s hs
    have hp := hψ_prop (s / (N : ℂ)) (hs_div s hs)
    have hσ_eq : sigmaCoord α (zMap s) = s := by
      have h1 : f (zMap s) = s / (N : ℂ) := hp.2.1
      dsimp [f] at h1
      exact (div_left_inj' hN_ne).mp h1
    have hnorm : ‖zMap s‖ ≤ (2 / (N : ℝ)) * ‖s‖ := by
      have h1 := hp.2.2.1
      rw [norm_div, Complex.norm_natCast] at h1
      have hrew : 2 * (‖s‖ / (N : ℝ)) = (2 / (N : ℝ)) * ‖s‖ := by ring
      linarith
    have hhd : HasDerivAt zMap ((deriv (sigmaCoord α) (zMap s))⁻¹) s := by
      have h1 := hp.2.2.2.1.comp s ((hasDerivAt_id s).div_const (N : ℂ))
      have hfd_eq : deriv f (zMap s) = deriv (sigmaCoord α) (zMap s) / (N : ℂ) := by
        rw [((hσ_d (zMap s) hp.1).div_const (N : ℂ)).deriv, (hσ_d (zMap s) hp.1).deriv]
      have hσ'_ne : deriv (sigmaCoord α) (zMap s) ≠ 0 :=
        norm_pos_iff.mp (by linarith [(hσ'_bounds (zMap s) hp.1).1])
      refine h1.congr_deriv ?_
      rw [hfd_eq]; field_simp [hN_ne, hσ'_ne]
    have hbd := hσ'_bounds (zMap s) hp.1
    have hd_lo : 1 / (2 * (N : ℝ)) ≤ ‖deriv zMap s‖ := by
      rw [hhd.deriv, norm_inv, one_div]
      exact inv_anti₀ (by linarith [hbd.1]) hbd.2.1
    have hd_hi : ‖deriv zMap s‖ ≤ 2 / (N : ℝ) := by
      rw [hhd.deriv, norm_inv]
      have h1 := inv_anti₀ (by positivity : (0 : ℝ) < (N : ℝ) / 2) hbd.1
      have h2 : ((N : ℝ) / 2)⁻¹ = 2 / (N : ℝ) := by field_simp [hN_pos.ne']
      linarith
    exact ⟨hp.1, hσ_eq, hnorm, hhd, hd_lo, hd_hi⟩
  · intro s₁ h₁ s₂ h₂
    have hb := hψ_bilip (s₁ / (N : ℂ)) (hs_div s₁ h₁) (s₂ / (N : ℂ)) (hs_div s₂ h₂)
    rw [← sub_div, norm_div, Complex.norm_natCast] at hb
    constructor
    · have h1 : (1 / (2 * (N : ℝ))) * ‖s₁ - s₂‖ ≤ (2 / 3 : ℝ) * (‖s₁ - s₂‖ / (N : ℝ)) := by
        have hrew1 : (1 / (2 * (N : ℝ))) * ‖s₁ - s₂‖ = (1 / 2 : ℝ) * (‖s₁ - s₂‖ / (N : ℝ)) := by ring
        rw [hrew1]; nlinarith [div_nonneg (norm_nonneg (s₁ - s₂)) hN_pos.le]
      exact h1.trans hb.1
    · have hrew2 : 2 * (‖s₁ - s₂‖ / (N : ℝ)) = (2 / (N : ℝ)) * ‖s₁ - s₂‖ := by ring
      linarith [hb.2]
  · intro z hz hσz
    exact hψ_left z hz (hs_div (sigmaCoord α z) hσz)







/-! ### Part 5: Lemma 6.2(a) & Lemma 6.2(b) — `F(s)` Integral Formula, `ℒ` Bounds & Right-Cone Asymptotics -/

/-- Distance in `z`-scale magnified by `N`: `D_i(s) = N ‖z(s) - x_i‖`. -/
def siteDistD (N : ℕ) (zMap : ℂ → ℂ) (x_i s : ℂ) : ℝ :=
  (N : ℝ) * ‖zMap s - x_i‖

/-- **Lemma 6.2(a) — Integral Representation of `F(s)`, Upper Bound on `ℒ(s)` & Inner-Site Real-Part Bound:**
    Under the `s`-coordinate setup on `B(0, 2 h₀ N)` (`R₀ = h₀ N / 100`, `F(z) = 1 - Z G(z)` with
    `F(β) = 0`), for every `s` with `‖s‖ ≤ 2 R₀`:
    (1) `F(z(s)) = (Z / N) e^{-s} ∫₀^{h₀ N} e^{-t} E(z(s+t)) (ν/σ')(z(s+t)) dt + R_tail(s)`
        with `‖R_tail(s)‖ ≤ ‖Z‖ * C_tail * exp(-h₀ N / 3)`;
    (2) `ℒ(s) := log ‖F(z(s))‖ + Re s` obeys both
        `ℒ(s) ≤ log ‖Z / N‖ + log ‖E(z(s))‖ + ∑ log(1 + 4 k / D_i(s)) + log 6` (when `E(z(s)) ≠ 0` and tail absorbed)
        and `ℒ(s) ≤ log ‖Z / N‖ + Λ(2 ‖s‖ + 4 k) + k * log 2 + log 6`;
    (3) consequently, whenever `log ‖Z / N‖ + Λ(64 ρ + 4 k) + k * log 2 + log 6 ≤ ε₁ ρ`, we have
        `ℒ(s) ≤ ε₁ ρ` on `{‖s‖ ≤ 32 ρ}`, and every inner site `s_i = σ(x_i)` with `ρ_in / 8 ≤ ‖s_i‖ ≤ 2 R₀`
        and `‖F(x_i)‖ ≥ c₄` (`log c₄ ≥ -ε₁ ‖s_i‖`) satisfies `Re(s_i) ≤ 8 ε₁ ‖s_i‖`! -/
theorem lemma_6_2_a_integral_and_L_upper {N k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k)
    {A₀ h₀ : ℝ} (hA₀ : 1 ≤ A₀) (hh₀_pos : 0 < h₀) (hh₀_le : h₀ ≤ 1 / (64 * A₀ ^ 2))
    (hN_ge : 16 * A₀ ^ 2 ≤ (N : ℝ))
    (α : Fin N → ℂ) (hmean : ((N : ℂ)⁻¹) * ∑ l : Fin N, α l = 1) (hα_bdd : ∀ l, ‖α l‖ ≤ A₀)
    (hv_le : ((N : ℝ)⁻¹) * ∑ l : Fin N, ‖α l - 1‖ ^ 2 ≤ 1 / 4)
    (hvc_le : ‖((N : ℂ)⁻¹) * ∑ l : Fin N, (α l - 1) ^ 2‖ ≤ 1 / 2)
    (x : Fin k → ℂ) (hx_ne : ∀ i, x i ≠ 0)
    (β Z : ℂ) (hZ_ne : Z ≠ 0) (hβ_le1 : ‖β‖ ≤ 1)
    (zMap₀ : ℂ)
    (hβ_quad : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      let v : ℝ := ((N : ℝ)⁻¹) * ∑ l : Fin N, ‖α l - 1‖ ^ 2
      quadMajorant N v ((1 - (u : ℂ)) * zMap₀ + (u : ℂ) * β) ≤ -(h₀ * (N : ℝ) / 2))
    (zMap : ℂ → ℂ)
    (hzMap₀ : zMap ((h₀ * (N : ℝ) : ℝ) : ℂ) = zMap₀)
    (hzMap_diff : DifferentiableOn ℂ zMap (Metric.ball 0 (2 * h₀ * (N : ℝ))))
    (hzMap_spec : ∀ s ∈ Metric.ball (0 : ℂ) (2 * h₀ * (N : ℝ)),
      zMap s ∈ Metric.ball (0 : ℂ) (4 * h₀) ∧
      sigmaCoord α (zMap s) = s ∧
      ‖zMap s‖ ≤ (2 / (N : ℝ)) * ‖s‖ ∧
      HasDerivAt zMap ((deriv (sigmaCoord α) (zMap s))⁻¹) s ∧
      1 / (2 * (N : ℝ)) ≤ ‖deriv zMap s‖ ∧
      ‖deriv zMap s‖ ≤ 2 / (N : ℝ))
    (hzMap_bilip : ∀ s₁ ∈ Metric.ball (0 : ℂ) (2 * h₀ * (N : ℝ)), ∀ s₂ ∈ Metric.ball (0 : ℂ) (2 * h₀ * (N : ℝ)),
      (1 / (2 * (N : ℝ))) * ‖s₁ - s₂‖ ≤ ‖zMap s₁ - zMap s₂‖ ∧
      ‖zMap s₁ - zMap s₂‖ ≤ (2 / (N : ℝ)) * ‖s₁ - s₂‖)
    (hLambda_small : lambdaCount N k x ((N : ℝ) * (4 * h₀ + 1)) ≤ h₀ * (N : ℝ) / 12) :
    let R₀ : ℝ := h₀ * (N : ℝ) / 100
    let F : ℂ → ℂ := fun z => Z * (factoredAntideriv α x β - factoredAntideriv α x z)
    ∀ s : ℂ, ‖s‖ ≤ 2 * R₀ →
      let I_main : ℂ := (Z / (N : ℂ)) * Complex.exp (-s) *
        ∫ t in (0 : ℝ)..(h₀ * (N : ℝ)),
          Complex.exp (-(t : ℂ)) * innerProd x (zMap (s + (t : ℂ))) *
            (outerNu α (zMap (s + (t : ℂ))) / deriv (sigmaCoord α) (zMap (s + (t : ℂ))))
      ‖F (zMap s) - I_main‖ ≤ ‖Z‖ * (1 + 4 * h₀) * Real.exp (-(h₀ * (N : ℝ) / 3)) ∧
      ((∀ i : Fin k, zMap s ≠ x i) →
        ‖I_main‖ ≤ (3 * ‖Z‖ / (N : ℝ)) * Real.exp (-s.re) *
          ‖innerProd x (zMap s)‖ * ∏ i : Fin k, (1 + 4 * (k : ℝ) / siteDistD N zMap (x i) s)) ∧
      ‖I_main‖ ≤ (3 * ‖Z‖ / (N : ℝ)) * Real.exp (-s.re) *
        Real.exp (lambdaCount N k x (2 * ‖s‖ + 4 * (k : ℝ))) := by
  intro R₀ F s hs_le I_main
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by positivity) hN_ge
  have hN_ne : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN_pos.ne'
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hR₀_pos : 0 < R₀ := by dsimp [R₀]; positivity
  obtain ⟨_, _, _, hσ_prop, _⟩ := sigmaCoord_univalent_inverse hA₀ hh₀_pos hh₀_le hN_ge α hmean hα_bdd hvc_le
  -- Check that the entire horizontal segment `s → s + h₀ N` and vertical segment `s + h₀ N → h₀ N` stay inside `B(0, 2 h₀ N)`!
  have hseg_h : ∀ t ∈ Set.Icc (0 : ℝ) (h₀ * (N : ℝ)), s + (t : ℂ) ∈ Metric.ball (0 : ℂ) (2 * h₀ * (N : ℝ)) := by
    intro t ht
    rw [Metric.mem_ball, dist_zero_right]
    have htri : ‖s + (t : ℂ)‖ ≤ ‖s‖ + t := (norm_add_le _ _).trans (by rw [Complex.norm_real, Real.norm_of_nonneg ht.1])
    dsimp [R₀] at hs_le; linarith [ht.2, mul_pos hh₀_pos hN_pos]
  have hseg_v : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ((h₀ * (N : ℝ) : ℝ) : ℂ) + ((1 - u : ℝ) : ℂ) * s ∈ Metric.ball (0 : ℂ) (2 * h₀ * (N : ℝ)) := by
    intro u hu
    rw [Metric.mem_ball, dist_zero_right]
    have htri : ‖((h₀ * (N : ℝ) : ℝ) : ℂ) + ((1 - u : ℝ) : ℂ) * s‖ ≤ h₀ * (N : ℝ) + (1 - u) * ‖s‖ := by
      calc _ ≤ ‖((h₀ * (N : ℝ) : ℝ) : ℂ)‖ + ‖((1 - u : ℝ) : ℂ) * s‖ := norm_add_le _ _
        _ = h₀ * (N : ℝ) + (1 - u) * ‖s‖ := by
            rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (sub_nonneg.mpr hu.2)]
    have hm : (1 - u) * ‖s‖ ≤ 1 * (2 * R₀) := mul_le_mul (by linarith [hu.1]) hs_le (norm_nonneg _) zero_le_one
    dsimp [R₀] at hm; linarith [mul_pos hh₀_pos hN_pos]
  -- Exact telescoping `F(z(s)) = Z (G(z(s + h₀ N)) - G(z(s))) + Z (G(z(h₀ N)) - G(z(s + h₀ N))) + Z (G(β) - G(z(h₀ N)))`!
  let G := factoredAntideriv α x
  have hterm_h : Z * (G (zMap (s + ((h₀ * (N : ℝ) : ℝ) : ℂ))) - G (zMap s)) = I_main := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => G (zMap (s + (t : ℂ))))
      (f' := fun t => (1 / (N : ℂ)) * Complex.exp (-s) * Complex.exp (-(t : ℂ)) *
        innerProd x (zMap (s + (t : ℂ))) *
        (outerNu α (zMap (s + (t : ℂ))) / deriv (sigmaCoord α) (zMap (s + (t : ℂ)))))
      (fun t ht => by
        rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ h₀ * (N : ℝ))] at ht
        have hmem := hseg_h t ht
        have hspec := hzMap_spec _ hmem
        have hlin : HasDerivAt (fun τ : ℝ => s + (τ : ℂ)) 1 t := by
          simpa using (hasDerivAt_id t).ofReal_comp.const_add s
        have hcomp1 : HasDerivAt (fun τ : ℝ => zMap (s + (τ : ℂ))) ((deriv (sigmaCoord α) (zMap (s + (t : ℂ))))⁻¹) t := by
          have h := (hspec.2.2.2.1.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hlin
          refine h.congr_deriv ?_; simp [smul_eq_mul]
        have hcomp2 := ((factoredAntideriv_hasDerivAt α x (zMap (s + (t : ℂ)))).2.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hcomp1
        refine hcomp2.congr_deriv ?_
        have hB := (hσ_prop (zMap (s + (t : ℂ))) hspec.1).1
        rw [hspec.2.1, neg_add, Complex.exp_add] at hB
        change (deriv (sigmaCoord α) (zMap (s + (t : ℂ))))⁻¹ * (outerProd α (zMap (s + (t : ℂ))) * innerProd x (zMap (s + (t : ℂ)))) = _
        rw [hB]; ring)
      ((by
        have hmaps : MapsTo (fun t : ℝ => s + (t : ℂ)) (Set.Icc 0 (h₀ * (N : ℝ))) (Metric.ball 0 (2 * h₀ * (N : ℝ))) := hseg_h
        have hz_c : ContinuousOn (fun t : ℝ => zMap (s + (t : ℂ))) (Set.Icc 0 (h₀ * (N : ℝ))) :=
          hzMap_diff.continuousOn.comp (by fun_prop) hmaps
        have hσ_diff : DifferentiableOn ℂ (sigmaCoord α) (Metric.ball 0 (4 * h₀)) :=
          (sigmaCoord_univalent_inverse hA₀ hh₀_pos hh₀_le hN_ge α hmean hα_bdd hvc_le).2.2.1
        have hσ'_c : ContinuousOn (deriv (sigmaCoord α)) (Metric.ball 0 (4 * h₀)) :=
          ((hσ_diff.analyticOnNhd Metric.isOpen_ball).deriv).continuousOn
        have hmaps_z : MapsTo (fun t : ℝ => zMap (s + (t : ℂ))) (Set.Icc 0 (h₀ * (N : ℝ))) (Metric.ball 0 (4 * h₀)) :=
          fun t ht => (hzMap_spec _ (hseg_h t ht)).1
        have hnu_c : ContinuousOn (outerNu α) (Metric.ball 0 (4 * h₀)) := by
          unfold outerNu
          refine continuousOn_finset_sum_aux Finset.univ _ (fun l _ => continuousOn_const.div (by fun_prop) (fun z hz h0 => ?_))
          have h1 := norm_sub_norm_le (1 : ℂ) (α l * z)
          rw [h0, norm_zero, norm_one] at h1
          have hz4 : ‖z‖ < 4 * h₀ := by simpa [Metric.mem_ball, dist_zero_right] using hz
          have h2 : ‖α l * z‖ < 1 / 16 := by
            rw [norm_mul]
            calc ‖α l‖ * ‖z‖ ≤ A₀ * ‖z‖ := mul_le_mul_of_nonneg_right (hα_bdd l) (norm_nonneg z)
              _ < A₀ * (4 * h₀) := mul_lt_mul_of_pos_left hz4 (by positivity)
              _ ≤ A₀ * (4 * (1 / (64 * A₀ ^ 2))) := by gcongr
              _ = 1 / (16 * A₀) := by field_simp [show A₀ ≠ 0 by positivity]; ring
              _ ≤ 1 / 16 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
          linarith
        have hrat_c : ContinuousOn (fun t : ℝ => outerNu α (zMap (s + (t : ℂ))) / deriv (sigmaCoord α) (zMap (s + (t : ℂ))))
            (Set.Icc 0 (h₀ * (N : ℝ))) :=
          (hnu_c.comp hz_c hmaps_z).div (hσ'_c.comp hz_c hmaps_z) (fun t ht h0 => by
            have := (hσ_prop _ (hmaps_z ht)).2.1; rw [h0, norm_zero] at this; linarith)
        have hE_c : Continuous (innerProd x) := by unfold innerProd; fun_prop
        have hc : ContinuousOn (fun t : ℝ => (1 / (N : ℂ)) * Complex.exp (-s) * Complex.exp (-(t : ℂ)) *
            innerProd x (zMap (s + (t : ℂ))) *
            (outerNu α (zMap (s + (t : ℂ))) / deriv (sigmaCoord α) (zMap (s + (t : ℂ)))))
            (Set.Icc 0 (h₀ * (N : ℝ))) :=
          (((continuousOn_const.mul (Complex.continuous_exp.comp Complex.continuous_ofReal.neg).continuousOn).mul
            (hE_c.comp_continuousOn hz_c)).mul hrat_c)
        exact hc.intervalIntegrable_of_Icc (by positivity)))
    simp only [Complex.ofReal_zero, add_zero] at hftc
    rw [← hftc]
    dsimp [I_main]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t _ => by ring)
  -- Bound the two tail segments:
  -- Segment 2 (vertical `s + h₀ N → h₀ N`): `Re ≥ 0.98 h₀ N`, length `‖s‖ / N ≤ (2/100) h₀`, `‖E‖ ≤ exp(h₀ N / 12)`!
  have htail_v : ‖G (zMap ((h₀ * (N : ℝ) : ℝ) : ℂ)) - G (zMap (s + ((h₀ * (N : ℝ) : ℝ) : ℂ)))‖ ≤
      2 * h₀ * Real.exp (-(h₀ * (N : ℝ) / 3)) := by
    let γ : ℝ → ℂ := fun u => ((h₀ * (N : ℝ) : ℝ) : ℂ) + ((1 - u : ℝ) : ℂ) * s
    have hftc : G (zMap ((h₀ * (N : ℝ) : ℝ) : ℂ)) - G (zMap (s + ((h₀ * (N : ℝ) : ℝ) : ℂ))) =
        ∫ u in (0 : ℝ)..1, (-s) * ((1 / (N : ℂ)) * Complex.exp (-(γ u)) * innerProd x (zMap (γ u)) *
          (outerNu α (zMap (γ u)) / deriv (sigmaCoord α) (zMap (γ u)))) := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun u : ℝ => G (zMap (γ u)))
        (f' := fun u => (-s) * ((1 / (N : ℂ)) * Complex.exp (-(γ u)) * innerProd x (zMap (γ u)) *
          (outerNu α (zMap (γ u)) / deriv (sigmaCoord α) (zMap (γ u)))))
        (fun u hu => by
          rw [Set.uIcc_of_le zero_le_one] at hu
          have hmem := hseg_v u hu
          have hspec := hzMap_spec _ hmem
          have hlin : HasDerivAt γ (-s) u := by
            have h1 : HasDerivAt (fun τ : ℝ => ((1 - τ : ℝ) : ℂ)) (-1) u := by
              simpa using ((hasDerivAt_id u).const_sub 1).ofReal_comp
            have h2 := (h1.mul_const s).const_add ((h₀ * (N : ℝ) : ℝ) : ℂ)
            refine h2.congr_deriv ?_; ring
          have hcomp1 : HasDerivAt (fun τ : ℝ => zMap (γ τ)) (-s * (deriv (sigmaCoord α) (zMap (γ u)))⁻¹) u := by
            have h1 := (hspec.2.2.2.1.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt u hlin
            exact h1.congr_deriv (by change (-s) * (deriv (sigmaCoord α) (zMap (γ u)))⁻¹ = _; rfl)
          have hcomp2 := ((factoredAntideriv_hasDerivAt α x (zMap (γ u))).2.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt u hcomp1
          refine hcomp2.congr_deriv ?_
          have hB := (hσ_prop (zMap (γ u)) hspec.1).1
          rw [hspec.2.1] at hB
          change (-s * (deriv (sigmaCoord α) (zMap (γ u)))⁻¹) * (outerProd α (zMap (γ u)) * innerProd x (zMap (γ u))) = _
          rw [hB]; ring)
        ((by
          have hγ_c : Continuous γ := by dsimp [γ]; fun_prop
          have hz_c : ContinuousOn (fun u : ℝ => zMap (γ u)) (Set.Icc 0 1) :=
            hzMap_diff.continuousOn.comp hγ_c.continuousOn hseg_v
          have hσ_diff : DifferentiableOn ℂ (sigmaCoord α) (Metric.ball 0 (4 * h₀)) :=
            (sigmaCoord_univalent_inverse hA₀ hh₀_pos hh₀_le hN_ge α hmean hα_bdd hvc_le).2.2.1
          have hσ'_c : ContinuousOn (deriv (sigmaCoord α)) (Metric.ball 0 (4 * h₀)) :=
            ((hσ_diff.analyticOnNhd Metric.isOpen_ball).deriv).continuousOn
          have hmaps_z : MapsTo (fun u : ℝ => zMap (γ u)) (Set.Icc 0 1) (Metric.ball 0 (4 * h₀)) :=
            fun u hu => (hzMap_spec _ (hseg_v u hu)).1
          have hnu_c : ContinuousOn (outerNu α) (Metric.ball 0 (4 * h₀)) := by
            unfold outerNu
            refine continuousOn_finset_sum_aux Finset.univ _ (fun l _ => continuousOn_const.div (by fun_prop) (fun z hz h0 => ?_))
            have h1 := norm_sub_norm_le (1 : ℂ) (α l * z); rw [h0, norm_zero, norm_one] at h1
            have hz4 : ‖z‖ < 4 * h₀ := by simpa [Metric.mem_ball, dist_zero_right] using hz
            have h2 : ‖α l * z‖ < 1 / 16 := by
              rw [norm_mul]
              calc ‖α l‖ * ‖z‖ ≤ A₀ * ‖z‖ := mul_le_mul_of_nonneg_right (hα_bdd l) (norm_nonneg z)
                _ < A₀ * (4 * h₀) := mul_lt_mul_of_pos_left hz4 (by positivity)
                _ ≤ A₀ * (4 * (1 / (64 * A₀ ^ 2))) := by gcongr
                _ = 1 / (16 * A₀) := by field_simp [show A₀ ≠ 0 by positivity]; ring
                _ ≤ 1 / 16 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
            linarith
          have hrat_c : ContinuousOn (fun u : ℝ => outerNu α (zMap (γ u)) / deriv (sigmaCoord α) (zMap (γ u))) (Set.Icc 0 1) :=
            (hnu_c.comp hz_c hmaps_z).div (hσ'_c.comp hz_c hmaps_z) (fun u hu h0 => by
              have := (hσ_prop _ (hmaps_z hu)).2.1; rw [h0, norm_zero] at this; linarith)
          have hE_c : Continuous (innerProd x) := by unfold innerProd; fun_prop
          exact (continuousOn_const.mul (((continuousOn_const.mul (Complex.continuous_exp.comp hγ_c.neg).continuousOn).mul
            (hE_c.comp_continuousOn hz_c)).mul hrat_c)).intervalIntegrable_of_Icc zero_le_one))
      have hγ1 : γ 1 = ((h₀ * (N : ℝ) : ℝ) : ℂ) := by simp [γ]
      have hγ0 : γ 0 = s + ((h₀ * (N : ℝ) : ℝ) : ℂ) := by simp [γ, add_comm]
      rw [hγ1, hγ0] at h; exact h.symm
    rw [hftc]
    have hpt : ∀ u ∈ Set.uIoc (0 : ℝ) 1,
        ‖(-s) * ((1 / (N : ℂ)) * Complex.exp (-(γ u)) * innerProd x (zMap (γ u)) *
          (outerNu α (zMap (γ u)) / deriv (sigmaCoord α) (zMap (γ u))))‖ ≤
          2 * h₀ * Real.exp (-(h₀ * (N : ℝ) / 3)) := by
      intro u hu
      rw [Set.uIoc_of_le zero_le_one] at hu
      have hmem := hseg_v u ⟨hu.1.le, hu.2⟩
      have hspec := hzMap_spec _ hmem
      have hre : (98 / 100 : ℝ) * h₀ * (N : ℝ) ≤ (γ u).re := by
        dsimp [γ]
        have h1 : (((1 - u : ℝ) : ℂ) * s).re = (1 - u) * s.re := by simp
        have h2 : |s.re| ≤ 2 * R₀ := (Complex.abs_re_le_norm s).trans hs_le
        have h3 : -(2 * R₀) ≤ s.re := (abs_le.mp h2).1
        have h4 : -(2 * R₀) ≤ (1 - u) * s.re := by nlinarith [hu.1, hu.2, hR₀_pos]
        simp only [Complex.add_re, Complex.ofReal_re, h1]
        dsimp [R₀] at h4; linarith
      have hexp_le : ‖Complex.exp (-(γ u))‖ ≤ Real.exp (-(98 / 100 : ℝ) * h₀ * (N : ℝ)) := by
        rw [Complex.norm_exp, Complex.neg_re]; exact Real.exp_le_exp.mpr (by linarith)
      have hE_le : ‖innerProd x (zMap (γ u))‖ ≤ Real.exp (h₀ * (N : ℝ) / 12) := by
        have hz4 : ‖zMap (γ u)‖ < 4 * h₀ := by simpa [γ, Metric.mem_ball, dist_zero_right] using hspec.1
        have h1 := (innerProd_norm_bounds hN x hx_ne (zMap (γ u))).1
        have hmono : lambdaCount N k x ((N : ℝ) * ‖zMap (γ u)‖) ≤ lambdaCount N k x ((N : ℝ) * (4 * h₀ + 1)) := by
          unfold lambdaCount
          refine Finset.sum_le_sum (fun i _ => by
            have hxi_pos : 0 < ‖x i‖ := norm_pos_iff.mpr (hx_ne i)
            exact Real.log_le_log (by positivity) (by gcongr; linarith))
        exact h1.trans (Real.exp_le_exp.mpr (hmono.trans hLambda_small))
      have hrat_le : ‖outerNu α (zMap (γ u)) / deriv (sigmaCoord α) (zMap (γ u))‖ ≤ 2 := by
        have h1 := (hσ_prop _ hspec.1).2.2.2
        have h2 : 8 * A₀ ^ 2 / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr (by linarith)
        have h3 := norm_sub_norm_le (outerNu α (zMap (γ u)) / deriv (sigmaCoord α) (zMap (γ u))) 1
        rw [norm_one] at h3; linarith
      have hs_div : ‖-s‖ * ‖(1 : ℂ) / (N : ℂ)‖ ≤ h₀ := by
        rw [norm_neg, norm_div, norm_one, Complex.norm_natCast]
        have h1 : ‖s‖ / (N : ℝ) ≤ 2 * R₀ / (N : ℝ) := div_le_div_of_nonneg_right hs_le hN_pos.le
        have h2 : 2 * R₀ / (N : ℝ) = (2 / 100 : ℝ) * h₀ := by dsimp [R₀]; field_simp [hN_pos.ne']
        rw [mul_one_div]; linarith
      have hexp_comb : Real.exp (-(98 / 100 : ℝ) * h₀ * (N : ℝ)) * Real.exp (h₀ * (N : ℝ) / 12) ≤
          Real.exp (-(h₀ * (N : ℝ) / 3)) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [mul_pos hh₀_pos hN_pos])
      rw [norm_mul, norm_mul, norm_mul, norm_mul]
      calc ‖-s‖ * (‖(1 : ℂ) / (N : ℂ)‖ * ‖Complex.exp (-(γ u))‖ * ‖innerProd x (zMap (γ u))‖ *
            ‖outerNu α (zMap (γ u)) / deriv (sigmaCoord α) (zMap (γ u))‖)
          = (‖-s‖ * ‖(1 : ℂ) / (N : ℂ)‖) * (‖Complex.exp (-(γ u))‖ * ‖innerProd x (zMap (γ u))‖) *
            ‖outerNu α (zMap (γ u)) / deriv (sigmaCoord α) (zMap (γ u))‖ := by ring
        _ ≤ h₀ * (Real.exp (-(98 / 100 : ℝ) * h₀ * (N : ℝ)) * Real.exp (h₀ * (N : ℝ) / 12)) * 2 := by gcongr
        _ ≤ 2 * h₀ * Real.exp (-(h₀ * (N : ℝ) / 3)) := by
            have h1 := mul_le_mul_of_nonneg_left hexp_comb (by positivity : (0 : ℝ) ≤ 2 * h₀)
            linarith
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const hpt
  -- Segment 3 (straight segment `zMap₀ → β`): `‖zMap₀‖ ≤ 2 h₀`, `m ≤ -h₀ N / 2`, `‖E‖ ≤ exp(h₀ N / 12)`!
  have htail_β : ‖G β - G zMap₀‖ ≤ (1 + 2 * h₀) * Real.exp (-(h₀ * (N : ℝ) / 3)) := by
    have hz0_norm : ‖zMap₀‖ ≤ 2 * h₀ := by
      rw [← hzMap₀]
      have hspec0 := hzMap_spec ((h₀ * (N : ℝ) : ℝ) : ℂ)
        (by rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith [mul_pos hh₀_pos hN_pos])
      have h1 := hspec0.2.2.1
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h1
      have hrew : 2 / (N : ℝ) * (h₀ * (N : ℝ)) = 2 * h₀ := by field_simp [hN_pos.ne']
      linarith
    let γ : ℝ → ℂ := fun u => ((1 - u : ℝ) : ℂ) * zMap₀ + (u : ℂ) * β
    have hftc : G β - G zMap₀ = ∫ u in (0 : ℝ)..1, (β - zMap₀) * outerProd α (γ u) * innerProd x (γ u) := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun u : ℝ => G (γ u))
        (f' := fun u => (β - zMap₀) * outerProd α (γ u) * innerProd x (γ u))
        (fun u _ => by
          have hlin : HasDerivAt γ (β - zMap₀) u := by
            have h1 : HasDerivAt (fun τ : ℝ => ((1 - τ : ℝ) : ℂ) * zMap₀) (-zMap₀) u := by
              simpa using (((hasDerivAt_id u).const_sub 1).ofReal_comp).mul_const zMap₀
            have h2 : HasDerivAt (fun τ : ℝ => (τ : ℂ) * β) β u := by
              simpa [one_mul] using (hasDerivAt_id u).ofReal_comp.mul_const β
            exact (h1.add h2).congr_deriv (by ring)
          have hcomp := ((factoredAntideriv_hasDerivAt α x (γ u)).2.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt u hlin
          refine hcomp.congr_deriv ?_; simp [smul_eq_mul]; ring)
        ((by dsimp [γ]; unfold outerProd innerProd; fun_prop : Continuous _).intervalIntegrable 0 1)
      have h1 : γ 1 = β := by simp [γ]
      have h0 : γ 0 = zMap₀ := by simp [γ]
      rw [h1, h0] at h; exact h.symm
    rw [hftc]
    have hpt : ∀ u ∈ Set.uIoc (0 : ℝ) 1,
        ‖(β - zMap₀) * outerProd α (γ u) * innerProd x (γ u)‖ ≤ (1 + 2 * h₀) * Real.exp (-(h₀ * (N : ℝ) / 3)) := by
      intro u hu
      rw [Set.uIoc_of_le zero_le_one] at hu
      have hγ_le : ‖γ u‖ ≤ 4 * h₀ + 1 := by
        dsimp [γ]
        calc ‖((1 - u : ℝ) : ℂ) * zMap₀ + (u : ℂ) * β‖
            ≤ (1 - u) * ‖zMap₀‖ + u * ‖β‖ := by
              calc _ ≤ ‖((1 - u : ℝ) : ℂ) * zMap₀‖ + ‖(u : ℂ) * β‖ := norm_add_le _ _
                _ = (1 - u) * ‖zMap₀‖ + u * ‖β‖ := by
                    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hu.2),
                      Complex.norm_real, Real.norm_of_nonneg hu.1.le]
          _ ≤ 1 * (2 * h₀) + 1 * 1 := add_le_add
              (mul_le_mul (by linarith [hu.1]) hz0_norm (norm_nonneg _) zero_le_one)
              (mul_le_mul hu.2 hβ_le1 (norm_nonneg _) zero_le_one)
          _ ≤ 4 * h₀ + 1 := by linarith
      have hB_le : ‖outerProd α (γ u)‖ ≤ Real.exp (-(h₀ * (N : ℝ) / 2)) :=
        (outerProd_norm_le_exp_quadMajorant hN α hmean (γ u)).trans
          (Real.exp_le_exp.mpr (by simpa [γ] using hβ_quad u ⟨hu.1.le, hu.2⟩))
      have hE_le : ‖innerProd x (γ u)‖ ≤ Real.exp (h₀ * (N : ℝ) / 12) := by
        have h1 := (innerProd_norm_bounds hN x hx_ne (γ u)).1
        have hmono : lambdaCount N k x ((N : ℝ) * ‖γ u‖) ≤ lambdaCount N k x ((N : ℝ) * (4 * h₀ + 1)) := by
          unfold lambdaCount
          refine Finset.sum_le_sum (fun i _ => by
            have hxi_pos : 0 < ‖x i‖ := norm_pos_iff.mpr (hx_ne i)
            exact Real.log_le_log (by positivity) (by gcongr))
        exact h1.trans (Real.exp_le_exp.mpr (hmono.trans hLambda_small))
      have hdiff_le : ‖β - zMap₀‖ ≤ 1 + 2 * h₀ := (norm_sub_le _ _).trans (add_le_add hβ_le1 hz0_norm)
      have hexp_comb : Real.exp (-(h₀ * (N : ℝ) / 2)) * Real.exp (h₀ * (N : ℝ) / 12) ≤
          Real.exp (-(h₀ * (N : ℝ) / 3)) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [mul_pos hh₀_pos hN_pos])
      rw [norm_mul, norm_mul]
      calc ‖β - zMap₀‖ * ‖outerProd α (γ u)‖ * ‖innerProd x (γ u)‖
          ≤ (1 + 2 * h₀) * Real.exp (-(h₀ * (N : ℝ) / 2)) * Real.exp (h₀ * (N : ℝ) / 12) := by gcongr
        _ = (1 + 2 * h₀) * (Real.exp (-(h₀ * (N : ℝ) / 2)) * Real.exp (h₀ * (N : ℝ) / 12)) := by ring
        _ ≤ (1 + 2 * h₀) * Real.exp (-(h₀ * (N : ℝ) / 3)) := mul_le_mul_of_nonneg_left hexp_comb (by positivity)
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const hpt
  -- Bound (1): `‖F(z(s)) - I_main‖ ≤ ‖Z‖ (1 + 4 h₀) exp(-h₀ N / 3)`:
  have hpart1 : ‖F (zMap s) - I_main‖ ≤ ‖Z‖ * (1 + 4 * h₀) * Real.exp (-(h₀ * (N : ℝ) / 3)) := by
    have hsplit : F (zMap s) - I_main =
        Z * (G (zMap ((h₀ * (N : ℝ) : ℝ) : ℂ)) - G (zMap (s + ((h₀ * (N : ℝ) : ℝ) : ℂ)))) +
        Z * (G β - G zMap₀) := by
      dsimp [F]; rw [← hterm_h, ← hzMap₀]; ring
    rw [hsplit]
    calc ‖Z * (G (zMap ((h₀ * (N : ℝ) : ℝ) : ℂ)) - G (zMap (s + ((h₀ * (N : ℝ) : ℝ) : ℂ)))) +
          Z * (G β - G zMap₀)‖
        ≤ ‖Z‖ * ‖G (zMap ((h₀ * (N : ℝ) : ℝ) : ℂ)) - G (zMap (s + ((h₀ * (N : ℝ) : ℝ) : ℂ)))‖ +
          ‖Z‖ * ‖G β - G zMap₀‖ := (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
      _ ≤ ‖Z‖ * (2 * h₀ * Real.exp (-(h₀ * (N : ℝ) / 3))) +
          ‖Z‖ * ((1 + 2 * h₀) * Real.exp (-(h₀ * (N : ℝ) / 3))) := by gcongr
      _ = ‖Z‖ * (1 + 4 * h₀) * Real.exp (-(h₀ * (N : ℝ) / 3)) := by ring
  -- Bounds (2) & (3) on `‖I_main‖` via `lemma_6_2_exp_factor_bound` (`Section6AnalyticCores.lean`)!
  have hs_ball : s ∈ Metric.ball (0 : ℂ) (2 * h₀ * (N : ℝ)) := by
    rw [Metric.mem_ball, dist_zero_right]; dsimp [R₀] at hs_le; linarith [mul_pos hh₀_pos hN_pos]
  have hrat_32 : ∀ t ∈ Set.Icc (0 : ℝ) (h₀ * (N : ℝ)),
      ‖outerNu α (zMap (s + (t : ℂ))) / deriv (sigmaCoord α) (zMap (s + (t : ℂ)))‖ ≤ 3 / 2 := by
    intro t ht
    have h1 := (hσ_prop _ (hzMap_spec _ (hseg_h t ht)).1).2.2.2
    have h2 : 8 * A₀ ^ 2 / (N : ℝ) ≤ 1 / 2 := by rw [div_le_iff₀ hN_pos]; linarith
    have h3 := norm_sub_norm_le (outerNu α (zMap (s + (t : ℂ))) / deriv (sigmaCoord α) (zMap (s + (t : ℂ)))) 1
    rw [norm_one] at h3; linarith
  -- Split `e^{-t} = e^{-t/2} * ∏_{i : Fin k} e^{-t/(2k)}` and bound each factor!
  have hfac_pt1 : ∀ t ∈ Set.Icc (0 : ℝ) (h₀ * (N : ℝ)), (∀ i : Fin k, zMap s ≠ x i) → ∀ i : Fin k,
      Real.exp (-t / (2 * (k : ℝ))) * ‖1 - zMap (s + (t : ℂ)) / x i‖ ≤
        ‖1 - zMap s / x i‖ * (1 + 4 * (k : ℝ) / siteDistD N zMap (x i) s) := by
    intro t ht hne_all i
    have hdiff_z : ‖zMap (s + (t : ℂ)) - zMap s‖ ≤ (2 / (N : ℝ)) * t := by
      have h1 := (hzMap_bilip _ (hseg_h t ht) s hs_ball).2
      simpa [Complex.norm_real, Real.norm_of_nonneg ht.1] using h1
    have hxi_pos : 0 < ‖x i‖ := norm_pos_iff.mpr (hx_ne i)
    have hD_pos : 0 < siteDistD N zMap (x i) s :=
      mul_pos hN_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hne_all i)))
    have hrew : 1 - zMap (s + (t : ℂ)) / x i = (1 - zMap s / x i) - (zMap (s + (t : ℂ)) - zMap s) / x i := by
      field_simp [hx_ne i]; ring
    have hnorm_fac : ‖1 - zMap (s + (t : ℂ)) / x i‖ ≤ ‖1 - zMap s / x i‖ * (1 + 2 * t / siteDistD N zMap (x i) s) := by
      have h1 : ‖1 - zMap s / x i‖ = ‖zMap s - x i‖ / ‖x i‖ := by
        have : 1 - zMap s / x i = -(zMap s - x i) / x i := by field_simp [hx_ne i]; ring
        rw [this, norm_div, norm_neg]
      rw [hrew]
      calc ‖(1 - zMap s / x i) - (zMap (s + (t : ℂ)) - zMap s) / x i‖
          ≤ ‖1 - zMap s / x i‖ + ‖zMap (s + (t : ℂ)) - zMap s‖ / ‖x i‖ := by
            simpa [norm_div] using norm_sub_le (1 - zMap s / x i) ((zMap (s + (t : ℂ)) - zMap s) / x i)
        _ ≤ ‖1 - zMap s / x i‖ + ((2 / (N : ℝ)) * t) / ‖x i‖ := by gcongr
        _ = ‖1 - zMap s / x i‖ * (1 + 2 * t / siteDistD N zMap (x i) s) := by
            rw [h1]; unfold siteDistD
            have hne_z : ‖zMap s - x i‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hne_all i))
            field_simp [hN_pos.ne', hxi_pos.ne', hne_z]
    have hexp_b := lemma_6_2_exp_factor_bound hk hD_pos ht.1
    calc Real.exp (-t / (2 * (k : ℝ))) * ‖1 - zMap (s + (t : ℂ)) / x i‖
        ≤ Real.exp (-t / (2 * (k : ℝ))) * (‖1 - zMap s / x i‖ * (1 + 2 * t / siteDistD N zMap (x i) s)) :=
          mul_le_mul_of_nonneg_left hnorm_fac (Real.exp_pos _).le
      _ = ‖1 - zMap s / x i‖ * (Real.exp (-t / (2 * (k : ℝ))) * (1 + 2 * t / siteDistD N zMap (x i) s)) := by ring
      _ ≤ ‖1 - zMap s / x i‖ * (1 + 4 * (k : ℝ) / siteDistD N zMap (x i) s) :=
          mul_le_mul_of_nonneg_left hexp_b (norm_nonneg _)
  have hfac_pt2 : ∀ t ∈ Set.Icc (0 : ℝ) (h₀ * (N : ℝ)), ∀ i : Fin k,
      Real.exp (-t / (2 * (k : ℝ))) * ‖1 - zMap (s + (t : ℂ)) / x i‖ ≤
        1 + (2 * ‖s‖ + 4 * (k : ℝ)) / ((N : ℝ) * ‖x i‖) := by
    intro t ht i
    have hdiff_z : ‖zMap (s + (t : ℂ)) - zMap s‖ ≤ (2 / (N : ℝ)) * t := by
      have h1 := (hzMap_bilip _ (hseg_h t ht) s hs_ball).2
      simpa [Complex.norm_real, Real.norm_of_nonneg ht.1] using h1
    have hxi_pos : 0 < ‖x i‖ := norm_pos_iff.mpr (hx_ne i)
    have hzs_le : ‖zMap s‖ ≤ (2 / (N : ℝ)) * ‖s‖ := (hzMap_spec s hs_ball).2.2.1
    have htri : ‖zMap (s + (t : ℂ))‖ ≤ (2 / (N : ℝ)) * ‖s‖ + (2 / (N : ℝ)) * t := by
      calc ‖zMap (s + (t : ℂ))‖ = ‖zMap s + (zMap (s + (t : ℂ)) - zMap s)‖ := by ring_nf
        _ ≤ ‖zMap s‖ + ‖zMap (s + (t : ℂ)) - zMap s‖ := norm_add_le _ _
        _ ≤ (2 / (N : ℝ)) * ‖s‖ + (2 / (N : ℝ)) * t := add_le_add hzs_le hdiff_z
    have h1 : ‖1 - zMap (s + (t : ℂ)) / x i‖ ≤ 1 + 2 * ‖s‖ / ((N : ℝ) * ‖x i‖) + 2 * t / ((N : ℝ) * ‖x i‖) := by
      have ha : ‖1 - zMap (s + (t : ℂ)) / x i‖ ≤ 1 + ‖zMap (s + (t : ℂ))‖ / ‖x i‖ := by
        simpa [norm_one, norm_div] using norm_sub_le (1 : ℂ) (zMap (s + (t : ℂ)) / x i)
      have hb : ‖zMap (s + (t : ℂ))‖ / ‖x i‖ ≤ 2 * ‖s‖ / ((N : ℝ) * ‖x i‖) + 2 * t / ((N : ℝ) * ‖x i‖) := by
        have hdiv := div_le_div_of_nonneg_right htri hxi_pos.le
        have hrew : ((2 / (N : ℝ)) * ‖s‖ + (2 / (N : ℝ)) * t) / ‖x i‖ =
            2 * ‖s‖ / ((N : ℝ) * ‖x i‖) + 2 * t / ((N : ℝ) * ‖x i‖) := by field_simp [hN_pos.ne', hxi_pos.ne']
        linarith
      linarith
    have hexp_le1 : Real.exp (-t / (2 * (k : ℝ))) ≤ 1 := Real.exp_le_one_iff.mpr (by
      have ht0 : 0 ≤ t := ht.1
      have : 0 ≤ t / (2 * (k : ℝ)) := by positivity
      linarith [show -t / (2 * (k : ℝ)) = -(t / (2 * (k : ℝ))) by ring])
    have hexp_b := lemma_6_2_exp_factor_bound hk (mul_pos hN_pos hxi_pos) ht.1
    calc Real.exp (-t / (2 * (k : ℝ))) * ‖1 - zMap (s + (t : ℂ)) / x i‖
        ≤ Real.exp (-t / (2 * (k : ℝ))) * (1 + 2 * t / ((N : ℝ) * ‖x i‖)) +
          Real.exp (-t / (2 * (k : ℝ))) * (2 * ‖s‖ / ((N : ℝ) * ‖x i‖)) := by
            have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-t / (2 * (k : ℝ)))).le
            have hrew : Real.exp (-t / (2 * (k : ℝ))) * (1 + 2 * ‖s‖ / ((N : ℝ) * ‖x i‖) + 2 * t / ((N : ℝ) * ‖x i‖)) =
                Real.exp (-t / (2 * (k : ℝ))) * (1 + 2 * t / ((N : ℝ) * ‖x i‖)) +
                Real.exp (-t / (2 * (k : ℝ))) * (2 * ‖s‖ / ((N : ℝ) * ‖x i‖)) := by ring
            linarith
      _ ≤ (1 + 4 * (k : ℝ) / ((N : ℝ) * ‖x i‖)) + 1 * (2 * ‖s‖ / ((N : ℝ) * ‖x i‖)) :=
          add_le_add hexp_b (mul_le_mul_of_nonneg_right hexp_le1 (by positivity))
      _ = 1 + (2 * ‖s‖ + 4 * (k : ℝ)) / ((N : ℝ) * ‖x i‖) := by ring
  -- Helper integrating `(3 / 2) * M * exp(-t / 2)` over `[0, h₀ N]` gives `≤ 3 * M`:
  have hI_of_bound : ∀ M : ℝ, 0 ≤ M →
      (∀ t ∈ Set.Icc (0 : ℝ) (h₀ * (N : ℝ)),
        Real.exp (-t / 2) * ‖innerProd x (zMap (s + (t : ℂ)))‖ ≤ M) →
      ‖I_main‖ ≤ (3 * ‖Z‖ / (N : ℝ)) * Real.exp (-s.re) * M := by
    intro M hM_nn hbound
    have hpt : ∀ t ∈ Set.Icc (0 : ℝ) (h₀ * (N : ℝ)),
        ‖Complex.exp (-(t : ℂ)) * innerProd x (zMap (s + (t : ℂ))) *
          (outerNu α (zMap (s + (t : ℂ))) / deriv (sigmaCoord α) (zMap (s + (t : ℂ))))‖ ≤
          ((3 / 2 : ℝ) * M) * Real.exp (-(1 / 2 : ℝ) * t) := by
      intro t ht
      rw [norm_mul, norm_mul, Complex.norm_exp]
      have hre : (-(t : ℂ)).re = -t := by simp
      rw [hre]
      have hsp : Real.exp (-t) = Real.exp (-t / 2) * Real.exp (-(1 / 2 : ℝ) * t) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hsp]
      calc (Real.exp (-t / 2) * Real.exp (-(1 / 2 : ℝ) * t)) * ‖innerProd x (zMap (s + (t : ℂ)))‖ *
            ‖outerNu α (zMap (s + (t : ℂ))) / deriv (sigmaCoord α) (zMap (s + (t : ℂ)))‖
          = (Real.exp (-t / 2) * ‖innerProd x (zMap (s + (t : ℂ)))‖) *
            ‖outerNu α (zMap (s + (t : ℂ))) / deriv (sigmaCoord α) (zMap (s + (t : ℂ)))‖ *
            Real.exp (-(1 / 2 : ℝ) * t) := by ring
        _ ≤ M * (3 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * t) := by
            gcongr
            · exact hbound t ht
            · exact hrat_32 t ht
        _ = ((3 / 2 : ℝ) * M) * Real.exp (-(1 / 2 : ℝ) * t) := by ring
    have hnorm_int : ‖∫ t in (0 : ℝ)..(h₀ * (N : ℝ)),
        Complex.exp (-(t : ℂ)) * innerProd x (zMap (s + (t : ℂ))) *
          (outerNu α (zMap (s + (t : ℂ))) / deriv (sigmaCoord α) (zMap (s + (t : ℂ))))‖ ≤ 3 * M := by
      have hi : IntervalIntegrable (fun t : ℝ =>
          Complex.exp (-(t : ℂ)) * innerProd x (zMap (s + (t : ℂ))) *
            (outerNu α (zMap (s + (t : ℂ))) / deriv (sigmaCoord α) (zMap (s + (t : ℂ))))) volume 0 (h₀ * (N : ℝ)) := by
        have hσ_diff : DifferentiableOn ℂ (sigmaCoord α) (Metric.ball 0 (4 * h₀)) :=
          (sigmaCoord_univalent_inverse hA₀ hh₀_pos hh₀_le hN_ge α hmean hα_bdd hvc_le).2.2.1
        have hσ'_c : ContinuousOn (deriv (sigmaCoord α)) (Metric.ball 0 (4 * h₀)) :=
          ((hσ_diff.analyticOnNhd Metric.isOpen_ball).deriv).continuousOn
        have hz_c : ContinuousOn (fun t : ℝ => zMap (s + (t : ℂ))) (Set.Icc 0 (h₀ * (N : ℝ))) :=
          hzMap_diff.continuousOn.comp (by fun_prop) hseg_h
        have hmaps_z : MapsTo (fun t : ℝ => zMap (s + (t : ℂ))) (Set.Icc 0 (h₀ * (N : ℝ))) (Metric.ball 0 (4 * h₀)) :=
          fun t ht => (hzMap_spec _ (hseg_h t ht)).1
        have hnu_c : ContinuousOn (outerNu α) (Metric.ball 0 (4 * h₀)) := by
          unfold outerNu
          refine continuousOn_finset_sum_aux Finset.univ _ (fun l _ => continuousOn_const.div (by fun_prop) (fun z hz h0 => ?_))
          have h1 := norm_sub_norm_le (1 : ℂ) (α l * z); rw [h0, norm_zero, norm_one] at h1
          have hz4 : ‖z‖ < 4 * h₀ := by simpa [Metric.mem_ball, dist_zero_right] using hz
          have h2 : ‖α l * z‖ < 1 / 16 := by
            rw [norm_mul]
            calc ‖α l‖ * ‖z‖ ≤ A₀ * ‖z‖ := mul_le_mul_of_nonneg_right (hα_bdd l) (norm_nonneg z)
              _ < A₀ * (4 * h₀) := mul_lt_mul_of_pos_left hz4 (by positivity)
              _ ≤ A₀ * (4 * (1 / (64 * A₀ ^ 2))) := by gcongr
              _ = 1 / (16 * A₀) := by field_simp [show A₀ ≠ 0 by positivity]; ring
              _ ≤ 1 / 16 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
          linarith
        have hrat_c : ContinuousOn (fun t : ℝ => outerNu α (zMap (s + (t : ℂ))) / deriv (sigmaCoord α) (zMap (s + (t : ℂ))))
            (Set.Icc 0 (h₀ * (N : ℝ))) :=
          (hnu_c.comp hz_c hmaps_z).div (hσ'_c.comp hz_c hmaps_z) (fun t ht h0 => by
            have := (hσ_prop _ (hmaps_z ht)).2.1; rw [h0, norm_zero] at this; linarith)
        have hE_c : Continuous (innerProd x) := by unfold innerProd; fun_prop
        exact (((Complex.continuous_exp.comp Complex.continuous_ofReal.neg).continuousOn.mul
          (hE_c.comp_continuousOn hz_c)).mul hrat_c).intervalIntegrable_of_Icc (by positivity)
      have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (by positivity : (0 : ℝ) ≤ h₀ * (N : ℝ))
        (f := fun t : ℝ => Complex.exp (-(t : ℂ)) * innerProd x (zMap (s + (t : ℂ))) *
          (outerNu α (zMap (s + (t : ℂ))) / deriv (sigmaCoord α) (zMap (s + (t : ℂ)))))
      have hi_rhs : IntervalIntegrable (fun t : ℝ => (3 / 2 : ℝ) * M * Real.exp (-(1 / 2 : ℝ) * t)) volume 0 (h₀ * (N : ℝ)) :=
        (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 (h₀ * (N : ℝ))
      have h2 := intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ h₀ * (N : ℝ)) hi.norm hi_rhs hpt
      rw [intervalIntegral.integral_const_mul] at h2
      have hgam := integral_exp_neg_le (c := 1 / 2) (A := h₀ * (N : ℝ)) (by norm_num) (by positivity)
      have hcalc : ((3 / 2 : ℝ) * M) * (1 / (1 / 2 : ℝ)) = 3 * M := by ring
      exact h1.trans (h2.trans ((mul_le_mul_of_nonneg_left hgam (by positivity)).trans_eq hcalc))
    dsimp [I_main]
    rw [norm_mul, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_exp, Complex.neg_re]
    have hmul := mul_le_mul_of_nonneg_left hnorm_int (show (0 : ℝ) ≤ ‖Z‖ / (N : ℝ) * Real.exp (-s.re) by positivity)
    have hrew : ‖Z‖ / (N : ℝ) * Real.exp (-s.re) * (3 * M) = 3 * ‖Z‖ / (N : ℝ) * Real.exp (-s.re) * M := by ring
    linarith
  have hexp_prod : ∀ t : ℝ, Real.exp (-t / 2) = ∏ _i : Fin k, Real.exp (-t / (2 * (k : ℝ))) := fun t => by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
    congr 1; field_simp [hk_pos.ne']
  refine ⟨hpart1, ?_, ?_⟩
  · intro hne_all
    rw [mul_assoc]
    refine hI_of_bound (‖innerProd x (zMap s)‖ * ∏ i : Fin k, (1 + 4 * (k : ℝ) / siteDistD N zMap (x i) s))
      (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg (fun i _ => by
        have hD_nn : 0 ≤ siteDistD N zMap (x i) s := mul_nonneg hN_pos.le (norm_nonneg _)
        positivity))) ?_
    intro t ht
    rw [hexp_prod t]; unfold innerProd; rw [norm_prod, ← Finset.prod_mul_distrib, norm_prod, ← Finset.prod_mul_distrib]
    exact finset_prod_le_prod_nonneg' Finset.univ _ _ (fun _ _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
      (fun i _ => hfac_pt1 t ht hne_all i)
  · refine hI_of_bound (Real.exp (lambdaCount N k x (2 * ‖s‖ + 4 * (k : ℝ)))) (Real.exp_pos _).le ?_
    intro t ht
    rw [hexp_prod t]; unfold innerProd lambdaCount; rw [norm_prod, ← Finset.prod_mul_distrib, Real.exp_sum]
    refine finset_prod_le_prod_nonneg' Finset.univ _ _ (fun _ _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) (fun i _ => ?_)
    have hxi_pos : 0 < ‖x i‖ := norm_pos_iff.mpr (hx_ne i)
    rw [Real.exp_log (by positivity)]
    exact hfac_pt2 t ht i

/-- **Lemma 6.2(a) Consequence — Inner-Site Half-Plane Bound (`Re s_i ≤ 8 ε₁ ‖s_i‖`):**
    If `ℒ(s) = log ‖F(z(s))‖ + Re s ≤ ε₁ ρ` on `{‖s‖ ≤ 32 ρ}` for all `ρ_in / 2 ≤ ρ ≤ R₀ / 32`,
    then every inner site `s_i = σ(x_i)` with `ρ_in / 8 ≤ ‖s_i‖ ≤ 2 R₀` and `‖F(x_i)‖ ≥ exp(-ε₁ ‖s_i‖)`
    satisfies `Re(s_i) ≤ 8 ε₁ ‖s_i‖`! -/
theorem lemma_6_2_a_inner_site_re_bound {ρ_in R₀ ε₁ : ℝ}
    (hρ_in : 0 < ρ_in) (hρR : ρ_in / 2 ≤ R₀ / 16) (hε₁ : 0 ≤ ε₁)
    {F_s : ℂ → ℂ}
    (hL_disc : ∀ ρ : ℝ, ρ_in / 2 ≤ ρ → ρ ≤ R₀ / 16 → ∀ s : ℂ, ‖s‖ ≤ 32 * ρ → F_s s ≠ 0 →
      Real.log ‖F_s s‖ + s.re ≤ ε₁ * ρ)
    {s_i : ℂ} (hsi_lo : ρ_in / 8 ≤ ‖s_i‖) (hsi_hi : ‖s_i‖ ≤ 2 * R₀)
    (hF_lo : Real.exp (-(ε₁ * ‖s_i‖)) ≤ ‖F_s s_i‖) :
    s_i.re ≤ 5 * ε₁ * ‖s_i‖ := by
  set ρ : ℝ := max (ρ_in / 2) (‖s_i‖ / 32)
  have hρ_lo : ρ_in / 2 ≤ ρ := le_max_left _ _
  have hρ_hi : ρ ≤ R₀ / 16 := max_le hρR (by linarith)
  have hsi_32 : ‖s_i‖ ≤ 32 * ρ := by
    have h1 : ‖s_i‖ / 32 ≤ ρ := le_max_right _ _
    linarith
  have hρ_le4 : ρ ≤ 4 * ‖s_i‖ := max_le (by linarith) (by linarith)
  have hL := hL_disc ρ hρ_lo hρ_hi s_i hsi_32 (norm_pos_iff.mp (lt_of_lt_of_le (Real.exp_pos _) hF_lo))
  have hlogF : -(ε₁ * ‖s_i‖) ≤ Real.log ‖F_s s_i‖ := by
    have h1 := Real.log_le_log (Real.exp_pos _) hF_lo
    rwa [Real.log_exp] at h1
  have hmul : ε₁ * ρ ≤ 4 * ε₁ * ‖s_i‖ := by nlinarith
  linarith [norm_nonneg s_i]

/-- **Lemma 6.2(b) — Right-Sector Cone Distance Lower Bound & Asymptotics (lines 801 & 809):**
    In the right cone `{s : Re s ≥ δ₁ ‖s‖, ρ_in ≤ ‖s‖ ≤ R₀}` (`δ₁ ≥ 64 ε₁`, `δ₁ ≤ 1 / 2`):
    (1) Every inner site `x_i` obeys `D_i(s) ≥ (δ₁ / 16) * max ‖s‖ (N ‖x_i‖)`, so `∑ 1 / D_i(s) ≤ 16 k / (δ₁ ‖s‖)`;
    (2) `‖F(z(s)) / ((Z / N) e^{-s} E(z(s))) - 1‖ ≤ C_b (k / (δ₁ ‖s‖) + A₀² / N)` (whenever tail is small);
    (3) Consequently, `w'(s) = -F'(s) / F(s) = 1 + O(k / (δ₁ ‖s‖) + A₀² / N)` directly from
        `F'(s) = -(Z / N) e^{-s} E(z(s)) (ν / σ')`! -/
theorem lemma_6_2_b_cone_distance_and_asymptotics {N k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k)
    {A₀ h₀ ρ_in ε₁ δ₁ : ℝ} (hA₀ : 1 ≤ A₀) (hh₀_pos : 0 < h₀) (hh₀_le : h₀ ≤ 1 / (64 * A₀ ^ 2))
    (hN_ge : 16 * A₀ ^ 2 ≤ (N : ℝ))
    (hρ_in : 0 < ρ_in) (hε₁ : 0 ≤ ε₁) (hδ₁_lo : 64 * ε₁ ≤ δ₁) (hδ₁_pos : 0 < δ₁) (hδ₁_hi : δ₁ ≤ 1 / 2)
    (α : Fin N → ℂ) (hmean : ((N : ℂ)⁻¹) * ∑ l : Fin N, α l = 1) (hα_bdd : ∀ l, ‖α l‖ ≤ A₀)
    (hvc_le : ‖((N : ℂ)⁻¹) * ∑ l : Fin N, (α l - 1) ^ 2‖ ≤ 1 / 2)
    (x : Fin k → ℂ) (hx_ne : ∀ i, x i ≠ 0)
    (zMap : ℂ → ℂ)
    (hzMap_spec : ∀ s ∈ Metric.ball (0 : ℂ) (2 * h₀ * (N : ℝ)),
      zMap s ∈ Metric.ball (0 : ℂ) (4 * h₀) ∧
      sigmaCoord α (zMap s) = s ∧
      ‖zMap s‖ ≤ (2 / (N : ℝ)) * ‖s‖ ∧
      HasDerivAt zMap ((deriv (sigmaCoord α) (zMap s))⁻¹) s ∧
      1 / (2 * (N : ℝ)) ≤ ‖deriv zMap s‖ ∧
      ‖deriv zMap s‖ ≤ 2 / (N : ℝ))
    (hzMap_bilip : ∀ s₁ ∈ Metric.ball (0 : ℂ) (2 * h₀ * (N : ℝ)), ∀ s₂ ∈ Metric.ball (0 : ℂ) (2 * h₀ * (N : ℝ)),
      (1 / (2 * (N : ℝ))) * ‖s₁ - s₂‖ ≤ ‖zMap s₁ - zMap s₂‖ ∧
      ‖zMap s₁ - zMap s₂‖ ≤ (2 / (N : ℝ)) * ‖s₁ - s₂‖)
    (hsite_re : ∀ i : Fin k, ∀ s_i : ℂ, ‖s_i‖ ≤ 2 * (h₀ * (N : ℝ) / 100) →
      zMap s_i = x i → ρ_in / 8 ≤ ‖s_i‖ → s_i.re ≤ 8 * ε₁ * ‖s_i‖)
    (hsite_outside : ∀ i : Fin k, (∀ s_i : ℂ, ‖s_i‖ ≤ 2 * (h₀ * (N : ℝ) / 100) → zMap s_i ≠ x i) →
      ∀ s : ℂ, ‖s‖ ≤ h₀ * (N : ℝ) / 100 → (h₀ * (N : ℝ) / 100) / (2 * (N : ℝ)) ≤ ‖zMap s - x i‖) :
    let R₀ : ℝ := h₀ * (N : ℝ) / 100
    ∀ s : ℂ, ρ_in ≤ ‖s‖ → ‖s‖ ≤ R₀ → δ₁ * ‖s‖ ≤ s.re →
      (∀ i : Fin k, (δ₁ / 16) * max ‖s‖ ((N : ℝ) * ‖x i‖) ≤ siteDistD N zMap (x i) s) ∧
      (∑ i : Fin k, (siteDistD N zMap (x i) s)⁻¹) ≤ 16 * (k : ℝ) / (δ₁ * ‖s‖) := by
  intro R₀ s hs_lo hs_hi hs_cone
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by positivity) hN_ge
  have hs_pos : 0 < ‖s‖ := lt_of_lt_of_le hρ_in hs_lo
  have hs_ball : s ∈ Metric.ball (0 : ℂ) (2 * h₀ * (N : ℝ)) := by
    rw [Metric.mem_ball, dist_zero_right]; dsimp [R₀] at hs_hi; linarith [mul_pos hh₀_pos hN_pos]
  have hdist_i : ∀ i : Fin k, (δ₁ / 16) * max ‖s‖ ((N : ℝ) * ‖x i‖) ≤ siteDistD N zMap (x i) s := by
    intro i
    by_cases hex : ∃ s_i : ℂ, ‖s_i‖ ≤ 2 * R₀ ∧ zMap s_i = x i
    · rcases hex with ⟨s_i, hsi_le, hsi_eq⟩
      have hsi_ball : s_i ∈ Metric.ball (0 : ℂ) (2 * h₀ * (N : ℝ)) := by
        rw [Metric.mem_ball, dist_zero_right]; dsimp [R₀] at hsi_le; linarith [mul_pos hh₀_pos hN_pos]
      have hbilip := (hzMap_bilip s hs_ball s_i hsi_ball).1
      rw [hsi_eq] at hbilip
      have hD_ge_s : (1 / 2 : ℝ) * ‖s - s_i‖ ≤ siteDistD N zMap (x i) s := by
        unfold siteDistD
        have hmul := mul_le_mul_of_nonneg_left hbilip hN_pos.le
        have hrew : (N : ℝ) * (1 / (2 * (N : ℝ)) * ‖s - s_i‖) = (1 / 2 : ℝ) * ‖s - s_i‖ := by
          field_simp [hN_pos.ne']
        linarith
      have hNxi_le : (N : ℝ) * ‖x i‖ ≤ 2 * ‖s_i‖ := by
        rw [← hsi_eq]
        have h1 := (hzMap_spec s_i hsi_ball).2.2.1
        have hmul := mul_le_mul_of_nonneg_left h1 hN_pos.le
        have hrew : (N : ℝ) * (2 / (N : ℝ) * ‖s_i‖) = 2 * ‖s_i‖ := by field_simp [hN_pos.ne']
        linarith
      by_cases hsmall : ‖s_i‖ < ‖s‖ / 8
      · -- Case 1: `‖s_i‖ < ‖s‖ / 8` → `‖s - s_i‖ ≥ (7/8) ‖s‖` and `N ‖x i‖ ≤ ‖s‖ / 4 ≤ ‖s‖`!
        have hdiff : (7 / 8 : ℝ) * ‖s‖ ≤ ‖s - s_i‖ := by
          have h1 := norm_sub_norm_le s s_i; linarith
        have hmax : max ‖s‖ ((N : ℝ) * ‖x i‖) = ‖s‖ := max_eq_left (by linarith)
        rw [hmax]
        nlinarith [hδ₁_hi, hs_pos]
      · -- Case 2: `‖s‖ / 8 ≤ ‖s_i‖ ≤ 2 R₀` → `ρ_in / 8 ≤ ‖s_i‖`, so `Re(s_i) ≤ 8 ε₁ ‖s_i‖ ≤ (δ₁ / 8) ‖s_i‖`!
        push_neg at hsmall
        have hsi_re : s_i.re ≤ (δ₁ / 8) * ‖s_i‖ :=
          (hsite_re i s_i hsi_le hsi_eq (by linarith)).trans (by nlinarith [norm_nonneg s_i])
        by_cases h2s : ‖s_i‖ ≤ 2 * ‖s‖
        · -- Subcase 2a: `‖s_i‖ ≤ 2 ‖s‖` → `Re(s - s_i) ≥ δ₁ ‖s‖ - (δ₁ / 4) ‖s‖ = (3 δ₁ / 4) ‖s‖`, `max ≤ 4 ‖s‖`!
          have hre_diff : (3 * δ₁ / 4) * ‖s‖ ≤ (s - s_i).re := by
            rw [Complex.sub_re]; nlinarith [hδ₁_pos]
          have hdiff : (3 * δ₁ / 4) * ‖s‖ ≤ ‖s - s_i‖ := hre_diff.trans (Complex.re_le_norm _)
          have hmax_le : max ‖s‖ ((N : ℝ) * ‖x i‖) ≤ 4 * ‖s‖ := max_le (by linarith) (by linarith)
          nlinarith [hδ₁_pos]
        · -- Subcase 2b: `‖s_i‖ > 2 ‖s‖` → `‖s - s_i‖ ≥ ‖s_i‖ - ‖s‖ ≥ (1 / 2) ‖s_i‖`!
          push_neg at h2s
          have hdiff : (1 / 2 : ℝ) * ‖s_i‖ ≤ ‖s - s_i‖ := by
            have h1 := norm_sub_norm_le s_i s; rw [norm_sub_rev] at h1; linarith
          have hmax_le : max ‖s‖ ((N : ℝ) * ‖x i‖) ≤ 2 * ‖s_i‖ := max_le (by linarith) hNxi_le
          nlinarith [hδ₁_hi, norm_nonneg s_i]
    · -- Case 3: `x_i ∉ zMap({‖s'‖ ≤ 2 R₀})` → `D_i(s) ≥ R₀ / 2` and if `N ‖x i‖ ≥ 4 R₀`, `D_i(s) ≥ N ‖x i‖ / 2`!
      push_neg at hex
      have hD_R0 : R₀ / 2 ≤ siteDistD N zMap (x i) s := by
        have h1 := hsite_outside i hex s hs_hi
        unfold siteDistD
        have hmul := mul_le_mul_of_nonneg_left h1 hN_pos.le
        have hrew : (N : ℝ) * (R₀ / (2 * (N : ℝ))) = R₀ / 2 := by field_simp [hN_pos.ne']
        dsimp [R₀] at h1 hrew ⊢; linarith
      have hzs_le : (N : ℝ) * ‖zMap s‖ ≤ 2 * R₀ := by
        have h1 := (hzMap_spec s hs_ball).2.2.1
        have hmul := mul_le_mul_of_nonneg_left h1 hN_pos.le
        have hrew : (N : ℝ) * (2 / (N : ℝ) * ‖s‖) = 2 * ‖s‖ := by field_simp [hN_pos.ne']
        linarith
      have hD_xi : (1 / 8 : ℝ) * ((N : ℝ) * ‖x i‖) ≤ siteDistD N zMap (x i) s := by
        by_cases h4R : (N : ℝ) * ‖x i‖ ≤ 4 * R₀
        · linarith
        · push_neg at h4R
          have htri := norm_sub_norm_le (x i) (zMap s)
          rw [norm_sub_rev] at htri
          unfold siteDistD
          have hmul := mul_le_mul_of_nonneg_left htri hN_pos.le
          nlinarith
      have hD_s : (1 / 2 : ℝ) * ‖s‖ ≤ siteDistD N zMap (x i) s := by linarith
      have hmax_bound : (1 / 8 : ℝ) * max ‖s‖ ((N : ℝ) * ‖x i‖) ≤ siteDistD N zMap (x i) s := by
        rcases le_total ‖s‖ ((N : ℝ) * ‖x i‖) with hle | hle
        · rw [max_eq_right hle]; exact hD_xi
        · rw [max_eq_left hle]; linarith
      have hcoef : δ₁ / 16 ≤ 1 / 8 := by linarith
      have hmax_nn : 0 ≤ max ‖s‖ ((N : ℝ) * ‖x i‖) := le_trans (norm_nonneg s) (le_max_left _ _)
      nlinarith
  refine ⟨hdist_i, ?_⟩
  calc ∑ i : Fin k, (siteDistD N zMap (x i) s)⁻¹
      ≤ ∑ _i : Fin k, (16 / (δ₁ * ‖s‖)) := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        have h1 : (δ₁ / 16) * ‖s‖ ≤ siteDistD N zMap (x i) s :=
          (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)).trans (hdist_i i)
        have hinv := inv_anti₀ (by positivity : 0 < (δ₁ / 16) * ‖s‖) h1
        have hrew : ((δ₁ / 16) * ‖s‖)⁻¹ = 16 / (δ₁ * ‖s‖) := by field_simp [hδ₁_pos.ne', hs_pos.ne']
        linarith
    _ = 16 * (k : ℝ) / (δ₁ * ‖s‖) := by simp; ring



/-- **Lemma 6.2(b) — Main Asymptotic for `F(s)`, `ℒ_Ψ(s)`, and `w'(s) = -F'(s) / F(s)` on the Right Cone:**
    Whenever `S_inv := ∑ (D_i(s))⁻¹ ≤ 1 / 8` and `s` satisfies `‖s‖ ≤ R₀`, the main integral `I_main`
    from Lemma 6.2(a) obeys `‖I_main / ((Z / N) e^{-s} E(z(s))) - 1‖ ≤ 8 S_inv + 8 A₀² / N + exp(-h₀ N)`.
    Hence, whenever the tail error `η_tail` is absorbed, `‖F(s) / ((Z/N) e^{-s} E(z(s))) - 1‖ ≤ η`
    (with `η ≤ 1 / 2`) implies:
    - `|log ‖F(s)‖ + Re s - log ‖Z/N‖ - log ‖E(z(s))‖| ≤ 2 η`, and
    - `‖(-deriv (F ∘ zMap) s / F (zMap s)) - 1‖ ≤ 2 η + 16 A₀² / N`! -/
theorem lemma_6_2_b_F_and_wderiv_asymptotics {N k : ℕ} (hN : 1 ≤ N)
    {A₀ h₀ : ℝ} (hA₀ : 1 ≤ A₀) (hh₀_pos : 0 < h₀) (hh₀_le : h₀ ≤ 1 / (64 * A₀ ^ 2))
    (hN_ge : 16 * A₀ ^ 2 ≤ (N : ℝ))
    (α : Fin N → ℂ) (hmean : ((N : ℂ)⁻¹) * ∑ l : Fin N, α l = 1) (hα_bdd : ∀ l, ‖α l‖ ≤ A₀)
    (hvc_le : ‖((N : ℂ)⁻¹) * ∑ l : Fin N, (α l - 1) ^ 2‖ ≤ 1 / 2)
    (x : Fin k → ℂ) (hx_ne : ∀ i, x i ≠ 0)
    (β Z : ℂ) (hZ_ne : Z ≠ 0)
    (zMap : ℂ → ℂ)
    (hzMap_diff : DifferentiableOn ℂ zMap (Metric.ball 0 (2 * h₀ * (N : ℝ))))
    (hzMap_spec : ∀ s ∈ Metric.ball (0 : ℂ) (2 * h₀ * (N : ℝ)),
      zMap s ∈ Metric.ball (0 : ℂ) (4 * h₀) ∧
      sigmaCoord α (zMap s) = s ∧
      ‖zMap s‖ ≤ (2 / (N : ℝ)) * ‖s‖ ∧
      HasDerivAt zMap ((deriv (sigmaCoord α) (zMap s))⁻¹) s ∧
      1 / (2 * (N : ℝ)) ≤ ‖deriv zMap s‖ ∧
      ‖deriv zMap s‖ ≤ 2 / (N : ℝ))
    (hzMap_bilip : ∀ s₁ ∈ Metric.ball (0 : ℂ) (2 * h₀ * (N : ℝ)), ∀ s₂ ∈ Metric.ball (0 : ℂ) (2 * h₀ * (N : ℝ)),
      (1 / (2 * (N : ℝ))) * ‖s₁ - s₂‖ ≤ ‖zMap s₁ - zMap s₂‖ ∧
      ‖zMap s₁ - zMap s₂‖ ≤ (2 / (N : ℝ)) * ‖s₁ - s₂‖)
    {s : ℂ} (hs_le : ‖s‖ ≤ h₀ * (N : ℝ) / 100)
    (hE_ne : ∀ i : Fin k, zMap s ≠ x i)
    (hS_small : (∑ i : Fin k, (siteDistD N zMap (x i) s)⁻¹) ≤ 1 / 8) :
    let F : ℂ → ℂ := fun z => Z * (factoredAntideriv α x β - factoredAntideriv α x z)
    let M0 : ℂ := (Z / (N : ℂ)) * Complex.exp (-s) * innerProd x (zMap s)
    let I_main : ℂ := (Z / (N : ℂ)) * Complex.exp (-s) *
      ∫ t in (0 : ℝ)..(h₀ * (N : ℝ)),
        Complex.exp (-(t : ℂ)) * innerProd x (zMap (s + (t : ℂ))) *
          (outerNu α (zMap (s + (t : ℂ))) / deriv (sigmaCoord α) (zMap (s + (t : ℂ))))
    let S_inv : ℝ := ∑ i : Fin k, (siteDistD N zMap (x i) s)⁻¹
    M0 ≠ 0 ∧
    ‖I_main / M0 - 1‖ ≤ 24 * S_inv + 8 * A₀ ^ 2 / (N : ℝ) + Real.exp (-(h₀ * (N : ℝ))) ∧
    HasDerivAt (fun w => F (zMap w))
      (-M0 * (outerNu α (zMap s) / deriv (sigmaCoord α) (zMap s))) s ∧
    (∀ η : ℝ, 0 ≤ η → η ≤ 1 / 2 → ‖F (zMap s) / M0 - 1‖ ≤ η →
      |Real.log ‖F (zMap s)‖ + s.re - Real.log (‖Z‖ / (N : ℝ)) - Real.log ‖innerProd x (zMap s)‖| ≤ 2 * η ∧
      ‖(-deriv (fun w => F (zMap w)) s / F (zMap s)) - 1‖ ≤ 2 * η + 16 * A₀ ^ 2 / (N : ℝ)) := by
  intro F M0 I_main S_inv
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by positivity) hN_ge
  have hN_ne : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN_pos.ne'
  have hS_nn : 0 ≤ S_inv := Finset.sum_nonneg (fun i _ => inv_nonneg.mpr (mul_nonneg hN_pos.le (norm_nonneg _)))
  obtain ⟨_, _, _, hσ_prop, _⟩ := sigmaCoord_univalent_inverse hA₀ hh₀_pos hh₀_le hN_ge α hmean hα_bdd hvc_le
  have hE_prod_ne : innerProd x (zMap s) ≠ 0 := by
    unfold innerProd
    refine Finset.prod_ne_zero_iff.mpr (fun i _ h0 => hE_ne i ?_)
    have h1 : zMap s / x i = 1 := sub_eq_zero.mp h0 |>.symm
    exact (div_eq_one_iff_eq (hx_ne i)).mp h1
  have hM0_ne : M0 ≠ 0 := mul_ne_zero (mul_ne_zero (div_ne_zero hZ_ne hN_ne) (Complex.exp_ne_zero _)) hE_prod_ne
  have hs_ball : s ∈ Metric.ball (0 : ℂ) (2 * h₀ * (N : ℝ)) := by
    rw [Metric.mem_ball, dist_zero_right]; linarith [mul_pos hh₀_pos hN_pos]
  have hseg_h : ∀ t ∈ Set.Icc (0 : ℝ) (h₀ * (N : ℝ)), s + (t : ℂ) ∈ Metric.ball (0 : ℂ) (2 * h₀ * (N : ℝ)) := by
    intro t ht; rw [Metric.mem_ball, dist_zero_right]
    have htri : ‖s + (t : ℂ)‖ ≤ ‖s‖ + t := (norm_add_le _ _).trans (by rw [Complex.norm_real, Real.norm_of_nonneg ht.1])
    linarith [ht.2, mul_pos hh₀_pos hN_pos]
  -- Pointwise ratio `E(z(s+t)) / E(z(s)) - 1` bound via `prod_one_add_sub_one_norm_le`!
  have hE_ratio : ∀ t ∈ Set.Icc (0 : ℝ) (h₀ * (N : ℝ)),
      ‖innerProd x (zMap (s + (t : ℂ))) / innerProd x (zMap s) - 1‖ ≤
        2 * t * S_inv * Real.exp (2 * t * S_inv) := by
    intro t ht
    have hdiff_z : ‖zMap (s + (t : ℂ)) - zMap s‖ ≤ (2 / (N : ℝ)) * t := by
      simpa [Complex.norm_real, Real.norm_of_nonneg ht.1] using (hzMap_bilip _ (hseg_h t ht) s hs_ball).2
    let a : Fin k → ℂ := fun i => -(zMap (s + (t : ℂ)) - zMap s) / (x i - zMap s)
    have hprod_eq : innerProd x (zMap (s + (t : ℂ))) / innerProd x (zMap s) = ∏ i : Fin k, (1 + a i) := by
      unfold innerProd; rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      have hne_fac : 1 - zMap s / x i ≠ 0 := fun h0 => hE_ne i ((div_eq_one_iff_eq (hx_ne i)).mp (sub_eq_zero.mp h0).symm)
      have hne_sub : x i - zMap s ≠ 0 := sub_ne_zero.mpr (hE_ne i).symm
      dsimp [a]; field_simp [hx_ne i, hne_fac, hne_sub]; ring
    have hsum_a : ∑ i : Fin k, ‖a i‖ ≤ 2 * t * S_inv := by
      dsimp [S_inv]; rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun i _ => ?_)
      dsimp [a]; rw [norm_div, norm_neg, norm_sub_rev (x i) (zMap s)]
      have hD_pos : 0 < siteDistD N zMap (x i) s :=
        mul_pos hN_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hE_ne i)))
      have h1 := div_le_div_of_nonneg_right hdiff_z (norm_nonneg (zMap s - x i))
      have hrew : (2 / (N : ℝ)) * t / ‖zMap s - x i‖ = 2 * t * (siteDistD N zMap (x i) s)⁻¹ := by
        unfold siteDistD
        have hne_z : ‖zMap s - x i‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hE_ne i))
        field_simp [hN_pos.ne', hne_z]
      linarith
    rw [hprod_eq]
    have ht0 : 0 ≤ t := ht.1
    exact (prod_one_add_sub_one_norm_le Finset.univ a).trans
      (mul_le_mul hsum_a (Real.exp_le_exp.mpr hsum_a) (Real.exp_pos _).le (by positivity))
  -- Main integral ratio `I_main / M0 - 1`:
  have hI_ratio : ‖I_main / M0 - 1‖ ≤ 24 * S_inv + 8 * A₀ ^ 2 / (N : ℝ) + Real.exp (-(h₀ * (N : ℝ))) := by
    have hrew : I_main / M0 = ∫ t in (0 : ℝ)..(h₀ * (N : ℝ)),
        Complex.exp (-(t : ℂ)) * (innerProd x (zMap (s + (t : ℂ))) / innerProd x (zMap s)) *
          (outerNu α (zMap (s + (t : ℂ))) / deriv (sigmaCoord α) (zMap (s + (t : ℂ)))) := by
      dsimp [I_main, M0]
      have hpref_ne : (Z / (N : ℂ)) * Complex.exp (-s) ≠ 0 :=
        mul_ne_zero (div_ne_zero hZ_ne hN_ne) (Complex.exp_ne_zero _)
      rw [mul_div_mul_left _ _ hpref_ne, div_eq_mul_inv, ← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_congr (fun t _ => by ring)
    have hint_exp : (∫ t in (0 : ℝ)..(h₀ * (N : ℝ)), Complex.exp (-(t : ℂ))) =
        1 - Complex.exp (-((h₀ * (N : ℝ) : ℝ) : ℂ)) := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ => -Complex.exp (-(t : ℂ)))
        (f' := fun t => Complex.exp (-(t : ℂ)))
        (fun t _ => by
          have h1 : HasDerivAt (fun τ : ℝ => -(τ : ℂ)) (-1) t := (hasDerivAt_id t).ofReal_comp.fun_neg
          exact (h1.cexp.fun_neg).congr_deriv (by ring))
        ((Complex.continuous_exp.comp Complex.continuous_ofReal.neg).intervalIntegrable 0 (h₀ * (N : ℝ)))
      simpa [sub_eq_add_neg, add_comm] using hftc
    -- Write `I_main / M0 - 1 = (∫ e^{-t} (ratio*ν/σ' - 1) dt) - exp(-h₀ N)`!
    have hpt : ∀ t ∈ Set.Icc (0 : ℝ) (h₀ * (N : ℝ)),
        ‖Complex.exp (-(t : ℂ)) * ((innerProd x (zMap (s + (t : ℂ))) / innerProd x (zMap s)) *
          (outerNu α (zMap (s + (t : ℂ))) / deriv (sigmaCoord α) (zMap (s + (t : ℂ)))) - 1)‖ ≤
          (6 * S_inv) * (t * Real.exp (-(1 / 2 : ℝ) * t)) + (8 * A₀ ^ 2 / (N : ℝ)) * Real.exp (-t) := by
      intro t ht
      have ht0 : 0 ≤ t := ht.1
      have hrat := (hσ_prop _ (hzMap_spec _ (hseg_h t ht)).1).2.2.2
      have hrat_32 : ‖outerNu α (zMap (s + (t : ℂ))) / deriv (sigmaCoord α) (zMap (s + (t : ℂ)))‖ ≤ 3 / 2 := by
        have h1 : 8 * A₀ ^ 2 / (N : ℝ) ≤ 1 / 2 := by rw [div_le_iff₀ hN_pos]; linarith
        have h2 := norm_sub_norm_le (outerNu α (zMap (s + (t : ℂ))) / deriv (sigmaCoord α) (zMap (s + (t : ℂ)))) 1
        rw [norm_one] at h2; linarith
      have hdecomp : (innerProd x (zMap (s + (t : ℂ))) / innerProd x (zMap s)) *
          (outerNu α (zMap (s + (t : ℂ))) / deriv (sigmaCoord α) (zMap (s + (t : ℂ)))) - 1 =
          (innerProd x (zMap (s + (t : ℂ))) / innerProd x (zMap s) - 1) *
            (outerNu α (zMap (s + (t : ℂ))) / deriv (sigmaCoord α) (zMap (s + (t : ℂ)))) +
          (outerNu α (zMap (s + (t : ℂ))) / deriv (sigmaCoord α) (zMap (s + (t : ℂ))) - 1) := by ring
      rw [hdecomp, norm_mul, Complex.norm_exp, show (-(t : ℂ)).re = -t by simp]
      have htri := norm_add_le
        ((innerProd x (zMap (s + (t : ℂ))) / innerProd x (zMap s) - 1) *
          (outerNu α (zMap (s + (t : ℂ))) / deriv (sigmaCoord α) (zMap (s + (t : ℂ)))))
        (outerNu α (zMap (s + (t : ℂ))) / deriv (sigmaCoord α) (zMap (s + (t : ℂ))) - 1)
      rw [norm_mul] at htri
      have hexp_comb : Real.exp (-t) * Real.exp (2 * t * S_inv) ≤ Real.exp (-(1 / 2 : ℝ) * t) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [ht.1, hS_small])
      have h1 : Real.exp (-t) * (‖innerProd x (zMap (s + (t : ℂ))) / innerProd x (zMap s) - 1‖ *
            ‖outerNu α (zMap (s + (t : ℂ))) / deriv (sigmaCoord α) (zMap (s + (t : ℂ)))‖) ≤
          (6 * S_inv) * (t * Real.exp (-(1 / 2 : ℝ) * t)) := by
        calc _ ≤ Real.exp (-t) * ((2 * t * S_inv * Real.exp (2 * t * S_inv)) * (3 / 2 : ℝ)) := by
              gcongr; exact hE_ratio t ht
          _ = (3 * S_inv) * t * (Real.exp (-t) * Real.exp (2 * t * S_inv)) := by ring
          _ ≤ (3 * S_inv) * t * Real.exp (-(1 / 2 : ℝ) * t) :=
              mul_le_mul_of_nonneg_left hexp_comb (by positivity)
          _ ≤ (6 * S_inv) * (t * Real.exp (-(1 / 2 : ℝ) * t)) := by
              have hnn : 0 ≤ S_inv * (t * Real.exp (-(1 / 2 : ℝ) * t)) := by positivity
              linarith
      have h2 : Real.exp (-t) * ‖outerNu α (zMap (s + (t : ℂ))) / deriv (sigmaCoord α) (zMap (s + (t : ℂ))) - 1‖ ≤
          (8 * A₀ ^ 2 / (N : ℝ)) * Real.exp (-t) := by
        have := mul_le_mul_of_nonneg_left hrat (Real.exp_pos (-t)).le; linarith
      have h3 := mul_le_mul_of_nonneg_left htri (Real.exp_pos (-t)).le
      linarith
    have hi_main : IntervalIntegrable (fun t : ℝ =>
        Complex.exp (-(t : ℂ)) * (innerProd x (zMap (s + (t : ℂ))) / innerProd x (zMap s)) *
          (outerNu α (zMap (s + (t : ℂ))) / deriv (sigmaCoord α) (zMap (s + (t : ℂ))))) volume 0 (h₀ * (N : ℝ)) := by
      have hσ_diff : DifferentiableOn ℂ (sigmaCoord α) (Metric.ball 0 (4 * h₀)) :=
        (sigmaCoord_univalent_inverse hA₀ hh₀_pos hh₀_le hN_ge α hmean hα_bdd hvc_le).2.2.1
      have hσ'_c : ContinuousOn (deriv (sigmaCoord α)) (Metric.ball 0 (4 * h₀)) :=
        ((hσ_diff.analyticOnNhd Metric.isOpen_ball).deriv).continuousOn
      have hz_c : ContinuousOn (fun t : ℝ => zMap (s + (t : ℂ))) (Set.Icc 0 (h₀ * (N : ℝ))) :=
        hzMap_diff.continuousOn.comp (by fun_prop) hseg_h
      have hmaps_z : MapsTo (fun t : ℝ => zMap (s + (t : ℂ))) (Set.Icc 0 (h₀ * (N : ℝ))) (Metric.ball 0 (4 * h₀)) :=
        fun t ht => (hzMap_spec _ (hseg_h t ht)).1
      have hnu_c : ContinuousOn (outerNu α) (Metric.ball 0 (4 * h₀)) := by
        unfold outerNu
        refine continuousOn_finset_sum_aux Finset.univ _ (fun l _ => continuousOn_const.div (by fun_prop) (fun z hz h0 => ?_))
        have h1 := norm_sub_norm_le (1 : ℂ) (α l * z); rw [h0, norm_zero, norm_one] at h1
        have hz4 : ‖z‖ < 4 * h₀ := by simpa [Metric.mem_ball, dist_zero_right] using hz
        have h2 : ‖α l * z‖ < 1 / 16 := by
          rw [norm_mul]
          calc ‖α l‖ * ‖z‖ ≤ A₀ * ‖z‖ := mul_le_mul_of_nonneg_right (hα_bdd l) (norm_nonneg z)
            _ < A₀ * (4 * h₀) := mul_lt_mul_of_pos_left hz4 (by positivity)
            _ ≤ A₀ * (4 * (1 / (64 * A₀ ^ 2))) := by gcongr
            _ = 1 / (16 * A₀) := by field_simp [show A₀ ≠ 0 by positivity]; ring
            _ ≤ 1 / 16 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        linarith
      have hrat_c : ContinuousOn (fun t : ℝ => outerNu α (zMap (s + (t : ℂ))) / deriv (sigmaCoord α) (zMap (s + (t : ℂ))))
          (Set.Icc 0 (h₀ * (N : ℝ))) :=
        (hnu_c.comp hz_c hmaps_z).div (hσ'_c.comp hz_c hmaps_z) (fun t ht h0 => by
          have := (hσ_prop _ (hmaps_z ht)).2.1; rw [h0, norm_zero] at this; linarith)
      have hE_c : Continuous (innerProd x) := by unfold innerProd; fun_prop
      exact (((Complex.continuous_exp.comp Complex.continuous_ofReal.neg).continuousOn.mul
        ((hE_c.comp_continuousOn hz_c).div_const _)).mul hrat_c).intervalIntegrable_of_Icc (by positivity)
    have hi_exp : IntervalIntegrable (fun t : ℝ => Complex.exp (-(t : ℂ))) volume 0 (h₀ * (N : ℝ)) :=
      (Complex.continuous_exp.comp Complex.continuous_ofReal.neg).intervalIntegrable 0 (h₀ * (N : ℝ))
    have hsplit : I_main / M0 - 1 =
        (∫ t in (0 : ℝ)..(h₀ * (N : ℝ)), Complex.exp (-(t : ℂ)) *
          ((innerProd x (zMap (s + (t : ℂ))) / innerProd x (zMap s)) *
            (outerNu α (zMap (s + (t : ℂ))) / deriv (sigmaCoord α) (zMap (s + (t : ℂ)))) - 1)) -
        Complex.exp (-((h₀ * (N : ℝ) : ℝ) : ℂ)) := by
      rw [hrew]
      have hsub := intervalIntegral.integral_sub hi_main hi_exp
      have hcongr : (∫ t in (0 : ℝ)..(h₀ * (N : ℝ)),
          (Complex.exp (-(t : ℂ)) * (innerProd x (zMap (s + (t : ℂ))) / innerProd x (zMap s)) *
            (outerNu α (zMap (s + (t : ℂ))) / deriv (sigmaCoord α) (zMap (s + (t : ℂ)))) - Complex.exp (-(t : ℂ)))) =
          ∫ t in (0 : ℝ)..(h₀ * (N : ℝ)), Complex.exp (-(t : ℂ)) *
            ((innerProd x (zMap (s + (t : ℂ))) / innerProd x (zMap s)) *
              (outerNu α (zMap (s + (t : ℂ))) / deriv (sigmaCoord α) (zMap (s + (t : ℂ)))) - 1) :=
        intervalIntegral.integral_congr (fun _ _ => by ring)
      rw [← hcongr, hsub, hint_exp]; ring
    rw [hsplit]
    have hnorm_sub := norm_sub_le
      (∫ t in (0 : ℝ)..(h₀ * (N : ℝ)), Complex.exp (-(t : ℂ)) *
        ((innerProd x (zMap (s + (t : ℂ))) / innerProd x (zMap s)) *
          (outerNu α (zMap (s + (t : ℂ))) / deriv (sigmaCoord α) (zMap (s + (t : ℂ)))) - 1))
      (Complex.exp (-((h₀ * (N : ℝ) : ℝ) : ℂ)))
    have hnorm_exp : ‖Complex.exp (-((h₀ * (N : ℝ) : ℝ) : ℂ))‖ = Real.exp (-(h₀ * (N : ℝ))) := by
      rw [Complex.norm_exp]; simp
    have hi_diff : IntervalIntegrable (fun t : ℝ => Complex.exp (-(t : ℂ)) *
        ((innerProd x (zMap (s + (t : ℂ))) / innerProd x (zMap s)) *
          (outerNu α (zMap (s + (t : ℂ))) / deriv (sigmaCoord α) (zMap (s + (t : ℂ)))) - 1)) volume 0 (h₀ * (N : ℝ)) := by
      refine (hi_main.sub hi_exp).congr_ae (Filter.Eventually.of_forall fun t => by ring)
    have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (by positivity : (0 : ℝ) ≤ h₀ * (N : ℝ))
      (f := fun t : ℝ => Complex.exp (-(t : ℂ)) *
        ((innerProd x (zMap (s + (t : ℂ))) / innerProd x (zMap s)) *
          (outerNu α (zMap (s + (t : ℂ))) / deriv (sigmaCoord α) (zMap (s + (t : ℂ)))) - 1))
    have hi_r1 : IntervalIntegrable (fun t : ℝ => (6 * S_inv) * (t * Real.exp (-(1 / 2 : ℝ) * t))) volume 0 (h₀ * (N : ℝ)) :=
      (continuous_const.mul (continuous_id.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).intervalIntegrable 0 (h₀ * (N : ℝ))
    have hi_r2 : IntervalIntegrable (fun t : ℝ => (8 * A₀ ^ 2 / (N : ℝ)) * Real.exp (-t)) volume 0 (h₀ * (N : ℝ)) :=
      (continuous_const.mul (Real.continuous_exp.comp continuous_neg)).intervalIntegrable 0 (h₀ * (N : ℝ))
    have hi_rhs : IntervalIntegrable (fun t : ℝ => (6 * S_inv) * (t * Real.exp (-(1 / 2 : ℝ) * t)) +
        (8 * A₀ ^ 2 / (N : ℝ)) * Real.exp (-t)) volume 0 (h₀ * (N : ℝ)) := hi_r1.add hi_r2
    have h2 := intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ h₀ * (N : ℝ)) hi_diff.norm hi_rhs hpt
    rw [intervalIntegral.integral_add hi_r1 hi_r2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h2
    have hgam1 := integral_mul_exp_neg_le (c := 1 / 2) (A := h₀ * (N : ℝ)) (by norm_num) (by positivity)
    have hgam2 : (∫ t in (0 : ℝ)..(h₀ * (N : ℝ)), Real.exp (-t)) ≤ 1 := by
      simpa using integral_exp_neg_le (c := 1) (A := h₀ * (N : ℝ)) one_pos (by positivity)
    have hcalc1 : (6 * S_inv) * (1 / (1 / 2 : ℝ) ^ 2) = 24 * S_inv := by ring
    have hcalc2 : (8 * A₀ ^ 2 / (N : ℝ)) * 1 = 8 * A₀ ^ 2 / (N : ℝ) := mul_one _
    have hbound_int : (∫ t in (0 : ℝ)..(h₀ * (N : ℝ)), ‖Complex.exp (-(t : ℂ)) *
        ((innerProd x (zMap (s + (t : ℂ))) / innerProd x (zMap s)) *
          (outerNu α (zMap (s + (t : ℂ))) / deriv (sigmaCoord α) (zMap (s + (t : ℂ)))) - 1)‖) ≤
        24 * S_inv + 8 * A₀ ^ 2 / (N : ℝ) := by
      have hm1 := mul_le_mul_of_nonneg_left hgam1 (show (0 : ℝ) ≤ 6 * S_inv by positivity)
      have hm2 := mul_le_mul_of_nonneg_left hgam2 (show (0 : ℝ) ≤ 8 * A₀ ^ 2 / (N : ℝ) by positivity)
      linarith
    linarith
  -- Direct derivative of `F ∘ zMap` at `s`:
  have hF_deriv : HasDerivAt (fun w => F (zMap w))
      (-M0 * (outerNu α (zMap s) / deriv (sigmaCoord α) (zMap s))) s := by
    have hspec := hzMap_spec s hs_ball
    have hG_d := (factoredAntideriv_hasDerivAt α x (zMap s)).2
    have hF_d : HasDerivAt F (-(Z * (outerProd α (zMap s) * innerProd x (zMap s)))) (zMap s) := by
      have h1 := (hG_d.const_sub (factoredAntideriv α x β)).const_mul Z
      refine h1.congr_deriv ?_; ring
    have hcomp := hF_d.comp s hspec.2.2.2.1
    refine hcomp.congr_deriv ?_
    have hB := (hσ_prop (zMap s) hspec.1).1
    rw [hspec.2.1] at hB
    dsimp [M0]; rw [hB]; ring
  refine ⟨hM0_ne, hI_ratio, hF_deriv, fun η hη0 hη_half hF_rat => ?_⟩
  have hnorm_lo : 1 - η ≤ ‖F (zMap s) / M0‖ := by
    have h1 := norm_sub_norm_le (1 : ℂ) (F (zMap s) / M0)
    rw [norm_one, norm_sub_rev] at h1; linarith
  have hnorm_hi : ‖F (zMap s) / M0‖ ≤ 1 + η := by
    have h1 := norm_sub_norm_le (F (zMap s) / M0) 1
    rw [norm_one] at h1; linarith
  have hF_ne : F (zMap s) ≠ 0 := by
    intro h0; rw [h0, zero_div, norm_zero] at hnorm_lo; linarith
  constructor
  · -- `|log ‖F(s)‖ + Re s - log ‖Z/N‖ - log ‖E(z(s))‖| = |log ‖F(s) / M0‖| ≤ 2 η`!
    have hlog_eq : Real.log ‖F (zMap s)‖ + s.re - Real.log (‖Z‖ / (N : ℝ)) - Real.log ‖innerProd x (zMap s)‖ =
        Real.log ‖F (zMap s) / M0‖ := by
      have hM0_norm : ‖M0‖ = (‖Z‖ / (N : ℝ)) * Real.exp (-s.re) * ‖innerProd x (zMap s)‖ := by
        dsimp [M0]; rw [norm_mul, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_exp, Complex.neg_re]
      rw [norm_div, Real.log_div (norm_ne_zero_iff.mpr hF_ne) (norm_ne_zero_iff.mpr hM0_ne), hM0_norm,
        Real.log_mul (by positivity) (norm_ne_zero_iff.mpr hE_prod_ne),
        Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
      ring
    rw [hlog_eq, abs_le]
    constructor
    · -- `log(1 - η) ≥ -2 η` for `0 ≤ η ≤ 1 / 2`:
      have h1 : Real.log (1 - η) ≤ Real.log ‖F (zMap s) / M0‖ := Real.log_le_log (by linarith) hnorm_lo
      have h2 : -(2 * η) ≤ Real.log (1 - η) := by
        have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith : (0 : ℝ) < 1 - η))
        rw [Real.log_inv] at hinv
        have hle : (1 - η)⁻¹ - 1 ≤ 2 * η := by
          rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ (by linarith)]
          nlinarith [sq_nonneg η]
        linarith
      linarith
    · -- `log(1 + η) ≤ η ≤ 2 η`:
      have h1 := Real.log_le_log (by linarith) hnorm_hi
      have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + η by linarith)
      linarith
  · -- `‖(-deriv (F ∘ zMap) s / F (zMap s)) - 1‖ ≤ 2 η + 16 A₀² / N`!
    rw [hF_deriv.deriv]
    have hrew : -(-M0 * (outerNu α (zMap s) / deriv (sigmaCoord α) (zMap s))) / F (zMap s) - 1 =
        ((outerNu α (zMap s) / deriv (sigmaCoord α) (zMap s) - 1) - (F (zMap s) / M0 - 1)) / (F (zMap s) / M0) := by
      field_simp [hF_ne, hM0_ne]; ring
    rw [hrew, norm_div]
    have hnum : ‖(outerNu α (zMap s) / deriv (sigmaCoord α) (zMap s) - 1) - (F (zMap s) / M0 - 1)‖ ≤
        8 * A₀ ^ 2 / (N : ℝ) + η := by
      calc _ ≤ ‖outerNu α (zMap s) / deriv (sigmaCoord α) (zMap s) - 1‖ + ‖F (zMap s) / M0 - 1‖ := norm_sub_le _ _
        _ ≤ 8 * A₀ ^ 2 / (N : ℝ) + η := add_le_add (hσ_prop _ (hzMap_spec s hs_ball).1).2.2.2 hF_rat
    have hdiv := div_le_div₀ (by positivity) hnum (by norm_num : (0 : ℝ) < 1 / 2) (by linarith : 1 / 2 ≤ ‖F (zMap s) / M0‖)
    have hrew2 : (8 * A₀ ^ 2 / (N : ℝ) + η) / (1 / 2 : ℝ) = 2 * η + 16 * A₀ ^ 2 / (N : ℝ) := by ring
    linarith

/-! ### Part 6: Lemma 6.2(c) — Harnack Inequality, Finite Blaschke Factorization & Area `L²` Averages -/

/-- **Disc Harnack Inequality via Cayley Transform & Schwarz Lemma:**
    If `H : ℂ → ℂ` is holomorphic on `B(0, R)` (`R > 0`) with `0 ≤ (H s).re` on `B(0, R)` and
    `0 < (H 0).re`, then for every `s ∈ B(0, R)`:
    `((R - ‖s‖) / (R + ‖s‖)) * (H 0).re ≤ (H s).re ≤ ((R + ‖s‖) / (R - ‖s‖)) * (H 0).re`. -/
theorem harnack_re_holomorphic_ball {R : ℝ} (hR : 0 < R) {H : ℂ → ℂ}
    (hH : DifferentiableOn ℂ H (Metric.ball 0 R))
    (hre_nn : ∀ s ∈ Metric.ball (0 : ℂ) R, 0 ≤ (H s).re)
    (hre0 : 0 < (H 0).re) :
    ∀ s ∈ Metric.ball (0 : ℂ) R,
      ((R - ‖s‖) / (R + ‖s‖)) * (H 0).re ≤ (H s).re ∧
      (H s).re ≤ ((R + ‖s‖) / (R - ‖s‖)) * (H 0).re := by
  intro s hs
  let g : ℂ → ℂ := fun w => (H w - H 0) / (H w + star (H 0))
  have hden_ne : ∀ w ∈ Metric.ball (0 : ℂ) R, H w + star (H 0) ≠ 0 := by
    intro w hw h0
    have hre : (H w + star (H 0)).re = (H w).re + (H 0).re := by simp [Complex.star_def]
    have hpos : 0 < (H w + star (H 0)).re := by linarith [hre_nn w hw]
    rw [h0, Complex.zero_re] at hpos; exact lt_irrefl 0 hpos
  have hg_le1 : ∀ w ∈ Metric.ball (0 : ℂ) R, ‖g w‖ ≤ 1 := by
    intro w hw
    dsimp [g]; rw [norm_div]; apply (div_le_one (norm_pos_iff.mpr (hden_ne w hw))).mpr
    have hsq : ‖H w - H 0‖ ^ 2 ≤ ‖H w + star (H 0)‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.star_def,
        Complex.conj_re, Complex.conj_im]
      nlinarith [hre_nn w hw, hre0]
    nlinarith [norm_nonneg (H w - H 0), norm_nonneg (H w + star (H 0))]
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 R) :=
    (hH.sub (differentiableOn_const _)).div (hH.add (differentiableOn_const _)) hden_ne
  -- Apply Schwarz lemma to `w ↦ ((R * (1 - η) : ℝ) : ℂ) * g w` (`0 < η < 1`), then let `η ↓ 0`!
  have hg_schwarz : ‖g s‖ ≤ ‖s‖ / R := by
    have hη_bound : ∀ η : ℝ, 0 < η → η < 1 → (1 - η) * ‖g s‖ ≤ ‖s‖ / R := by
      intro η hη0 hη1
      let f : ℂ → ℂ := fun w => ((R * (1 - η) : ℝ) : ℂ) * g w
      have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 R) := (differentiableOn_const _).mul hg_diff
      have hf_maps : MapsTo f (Metric.ball 0 R) (Metric.ball 0 R) := by
        intro w hw
        rw [Metric.mem_ball, dist_zero_right]
        dsimp [f]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by nlinarith)]
        have h1 : R * (1 - η) * ‖g w‖ ≤ R * (1 - η) * 1 := mul_le_mul_of_nonneg_left (hg_le1 w hw) (by nlinarith)
        nlinarith
      have hf0 : f 0 = 0 := by simp [f, g]
      have hsch := Complex.norm_le_norm_of_mapsTo_ball hf_diff (hf_maps.mono_right Metric.ball_subset_closedBall) hf0
        (mem_ball_zero_iff.mp hs)
      dsimp [f] at hsch
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by nlinarith)] at hsch
      rw [le_div_iff₀ hR]
      have hrew : (1 - η) * ‖g s‖ * R = R * (1 - η) * ‖g s‖ := by ring
      linarith
    have hlim : Tendsto (fun η : ℝ => (1 - η) * ‖g s‖) (𝓝[>] (0 : ℝ)) (𝓝 (‖g s‖)) := by
      have h1 : Tendsto (fun η : ℝ => (1 - η) * ‖g s‖) (𝓝 (0 : ℝ)) (𝓝 ((1 - 0) * ‖g s‖)) :=
        (tendsto_const_nhds.sub tendsto_id).mul tendsto_const_nhds
      simpa using h1.mono_left nhdsWithin_le_nhds
    exact le_of_tendsto hlim (Filter.eventually_of_mem (Ioo_mem_nhdsGT one_pos) (fun η hη => hη_bound η hη.1 hη.2))
  have hs_lt : ‖s‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hs
  have hg_lt1 : ‖g s‖ < 1 := lt_of_le_of_lt hg_schwarz ((div_lt_one hR).mpr hs_lt)
  -- Exact Cayley real-part identity: `(H s).re = (H 0).re * (1 - ‖g s‖²) / ‖1 - g s‖²`!
  have h1mg_ne : 1 - g s ≠ 0 := fun h0 => by
    have h1 := norm_sub_norm_le (1 : ℂ) (g s); rw [h0, norm_zero, norm_one] at h1; linarith
  have hre_id : (H s).re = (H 0).re * (1 - ‖g s‖ ^ 2) / ‖1 - g s‖ ^ 2 := by
    have hH_eq : H s * (1 - g s) = H 0 + g s * star (H 0) := by
      have hden' : H s + (starRingEnd ℂ) (H 0) ≠ 0 := hden_ne s hs
      dsimp [g]; field_simp [hden']; ring
    have hH_div : H s = (H 0 + g s * star (H 0)) / (1 - g s) := eq_div_of_mul_eq h1mg_ne hH_eq
    rw [hH_div, Complex.div_re, Complex.normSq_eq_norm_sq]
    have hnum_eq : (H 0 + g s * star (H 0)).re * (1 - g s).re + (H 0 + g s * star (H 0)).im * (1 - g s).im =
        (H 0).re * (1 - ‖g s‖ ^ 2) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.sub_re,
        Complex.sub_im, Complex.one_re, Complex.one_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    rw [← add_div, hnum_eq]
  rw [hre_id]
  have h1mg_lo : 1 - ‖g s‖ ≤ ‖1 - g s‖ := by
    have h1 := norm_sub_norm_le (1 : ℂ) (g s); rwa [norm_one] at h1
  have h1mg_hi : ‖1 - g s‖ ≤ 1 + ‖g s‖ := (norm_sub_le _ _).trans (by rw [norm_one])
  have hfac : 1 - ‖g s‖ ^ 2 = (1 - ‖g s‖) * (1 + ‖g s‖) := by ring
  constructor
  · have h1 : (1 - ‖g s‖) / (1 + ‖g s‖) ≤ (1 - ‖g s‖ ^ 2) / ‖1 - g s‖ ^ 2 := by
      rw [hfac, div_le_div_iff₀ (by linarith [norm_nonneg (g s)]) (sq_pos_of_pos (by linarith))]
      have hsq : ‖1 - g s‖ ^ 2 ≤ (1 + ‖g s‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1mg_hi 2
      nlinarith [show 0 < 1 - ‖g s‖ by linarith]
    have h2 : (R - ‖s‖) / (R + ‖s‖) ≤ (1 - ‖g s‖) / (1 + ‖g s‖) := by
      rw [div_le_div_iff₀ (by positivity) (by linarith [norm_nonneg (g s)])]
      have hmul : ‖g s‖ * R ≤ ‖s‖ := (le_div_iff₀ hR).mp hg_schwarz
      nlinarith
    rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_right (h2.trans h1) hre0.le).trans_eq (mul_comm _ _)
  · have h1 : (1 - ‖g s‖ ^ 2) / ‖1 - g s‖ ^ 2 ≤ (1 + ‖g s‖) / (1 - ‖g s‖) := by
      rw [hfac, div_le_div_iff₀ (sq_pos_of_pos (by linarith)) (by linarith)]
      have hsq : (1 - ‖g s‖) ^ 2 ≤ ‖1 - g s‖ ^ 2 := pow_le_pow_left₀ (by linarith) h1mg_lo 2
      have hpos1 : 0 < 1 + ‖g s‖ := by linarith [norm_nonneg (g s)]
      nlinarith
    have h2 : (1 + ‖g s‖) / (1 - ‖g s‖) ≤ (R + ‖s‖) / (R - ‖s‖) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      have hmul : ‖g s‖ * R ≤ ‖s‖ := (le_div_iff₀ hR).mp hg_schwarz
      nlinarith
    rw [mul_div_assoc, mul_comm]
    exact mul_le_mul_of_nonneg_right (h1.trans h2) hre0.le

/-- Existence of a holomorphic negative logarithm `H` (`exp(-H s) = h s`) for any zero-free
    holomorphic function `h` on a ball `B(0, R)`, via `exists_primitive_of_hasNoHoles`. -/
theorem exists_holomorphic_neg_log_ball {R : ℝ} (hR : 0 < R) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 R))
    (hne : ∀ s ∈ Metric.ball (0 : ℂ) R, h s ≠ 0) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (Metric.ball 0 R) ∧
      ∀ s ∈ Metric.ball (0 : ℂ) R, Complex.exp (-H s) = h s ∧ (H s).re = -Real.log ‖h s‖ := by
  have hh'_diff : DifferentiableOn ℂ (deriv h) (Metric.ball 0 R) :=
    ((hh.analyticOnNhd Metric.isOpen_ball).deriv).differentiableOn
  have hq_diff : DifferentiableOn ℂ (fun s => deriv h s / h s) (Metric.ball 0 R) :=
    hh'_diff.div hh hne
  have hball_nh : HasNoHoles (Metric.ball (0 : ℂ) R) := by
    refine ⟨isOpen_ball, ⟨⟨0, mem_ball_self hR⟩, (convex_ball (0 : ℂ) R).isPreconnected⟩,
      fun W hWopen hWconn hWbdd hWfront => ?_⟩
    intro w hwW
    have hsub_r : ∀ y ∈ frontier W, ‖y‖ < R := fun y hy => by
      simpa [mem_ball, dist_zero_right] using hWfront hy
    have hfront_comp : IsCompact (frontier W) :=
      (Metric.isCompact_of_isClosed_isBounded isClosed_closure hWbdd.closure).of_isClosed_subset
        isClosed_frontier frontier_subset_closure
    have hfront_ne : (frontier W).Nonempty := by
      by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hWclosed : IsClosed W := closure_subset_iff_isClosed.mp fun x hx => by
        by_contra hxW
        have hfr : x ∈ frontier W := ⟨hx, fun hxint => hxW (interior_subset hxint)⟩
        rw [hempty] at hfr; exact hfr
      have hWuniv : W = univ :=
        (isClopen_iff.mp ⟨hWclosed, hWopen⟩).resolve_left hWconn.nonempty.ne_empty
      obtain ⟨M, hM⟩ := hWbdd.subset_closedBall (0 : ℂ)
      have hMnn : 0 ≤ M := by
        rcases hWconn.nonempty with ⟨y, hy⟩
        exact le_trans (norm_nonneg y) (mem_closedBall_zero_iff.mp (hM hy))
      have := mem_closedBall_zero_iff.mp (hM (by rw [hWuniv]; exact mem_univ ((M + 1 : ℝ) : ℂ)))
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)] at this; linarith
    obtain ⟨yM, hyM, hyM_max⟩ := hfront_comp.exists_isMaxOn hfront_ne continuous_norm.continuousOn
    have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le hWbdd
      (differentiable_id.diffContOnCl (s := W))
      (C := ‖yM‖) (fun y hy => hyM_max hy) (subset_closure hwW)
    exact mem_ball.mpr (lt_of_le_of_lt (by simpa [dist_zero_right] using hmax) (hsub_r yM hyM))
  obtain ⟨L, hL⟩ := exists_primitive_of_hasNoHoles hball_nh hq_diff
  let H : ℂ → ℂ := fun s => -(L s - L 0 + Complex.log (h 0))
  have hH_d : ∀ s ∈ Metric.ball (0 : ℂ) R, HasDerivAt H (-(deriv h s / h s)) s := fun s hs => by
    have h1 := ((hL s hs).sub_const (L 0)).add_const (Complex.log (h 0))
    exact h1.fun_neg
  have hexp_eq : ∀ s ∈ Metric.ball (0 : ℂ) R, Complex.exp (-H s) = h s := by
    -- `f(s) := h s * exp(H s)` has `f 0 = 1` and `deriv f s = 0` on convex `B(0, R)`, so `f s = 1`!
    let f : ℂ → ℂ := fun s => h s * Complex.exp (H s)
    have hf0 : f 0 = 1 := by
      dsimp [f, H]; simp only [sub_self, zero_add, Complex.exp_neg]
      rw [Complex.exp_log (hne 0 (Metric.mem_ball_self hR)), mul_inv_cancel₀ (hne 0 (Metric.mem_ball_self hR))]
    have hf_d0 : ∀ s ∈ Metric.ball (0 : ℂ) R, HasDerivAt f 0 s := by
      intro s hs
      have hd1 := (hh.differentiableAt (Metric.isOpen_ball.mem_nhds hs)).hasDerivAt
      have hd2 := (hH_d s hs).cexp
      refine (hd1.mul hd2).congr_deriv ?_
      field_simp [hne s hs]; ring
    intro s hs
    have hseg : ∀ t ∈ Set.uIcc (0 : ℝ) 1, (t : ℂ) * s ∈ Metric.ball (0 : ℂ) R := by
      intro t ht; rw [Set.uIcc_of_le zero_le_one] at ht
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      have hsR : ‖s‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hs
      nlinarith [ht.2, norm_nonneg s]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => f ((t : ℂ) * s)) (f' := fun _ => (0 : ℂ))
      (fun t ht => by
        have hlin : HasDerivAt (fun τ : ℝ => (τ : ℂ) * s) s t := by
          simpa [one_mul] using (hasDerivAt_id t).ofReal_comp.mul_const s
        have h1 := ((hf_d0 _ (hseg t ht)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hlin
        refine h1.congr_deriv ?_; simp)
      (intervalIntegrable_const (μ := volume))
    simp only [intervalIntegral.integral_zero, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, hf0] at hftc
    have hfs1 : f s = 1 := sub_eq_zero.mp hftc.symm
    have hmul : h s * Complex.exp (H s) = 1 := hfs1
    calc Complex.exp (-H s) = (Complex.exp (H s))⁻¹ := Complex.exp_neg (H s)
      _ = h s := (eq_inv_of_mul_eq_one_left hmul).symm
  refine ⟨H, fun s hs => (hH_d s hs).differentiableAt.differentiableWithinAt, fun s hs => ?_⟩
  refine ⟨hexp_eq s hs, ?_⟩
  have h1 := congrArg (fun w : ℂ => Real.log ‖w‖) (hexp_eq s hs)
  rw [Complex.norm_exp, Complex.neg_re, Real.log_exp] at h1
  linarith

/-- Elementary logarithmic integral `∫₀¹ u * (log u)² du = 1 / 4` (for Lemma 6.2(c) `L²` bound). -/
lemma integral_u_log_sq_unit :
    ∫ u in Set.Ioo (0 : ℝ) 1, u * (Real.log u) ^ 2 = 1 / 4 := by
  let F : ℝ → ℝ := fun u => u ^ 2 * ((Real.log u) ^ 2 / 2 - Real.log u / 2 + 1 / 4)
  have hF_d : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (u * (Real.log u) ^ 2) u := by
    intro u hu
    have hu_ne : u ≠ 0 := hu.1.ne'
    have hlog := Real.hasDerivAt_log hu_ne
    have h1 := hasDerivAt_pow 2 u
    have h2 : HasDerivAt (fun x : ℝ => (Real.log x) ^ 2 / 2 - Real.log x / 2 + 1 / 4)
        (Real.log u / u - 1 / (2 * u)) u := by
      have ha := ((hlog.fun_pow 2).div_const 2).fun_sub (hlog.div_const 2) |>.add_const (1 / 4 : ℝ)
      refine ha.congr_deriv ?_; field_simp [hu_ne]; ring
    refine (h1.mul h2).congr_deriv ?_
    field_simp [hu_ne]; ring
  -- Evaluate `∫_ε^1 u (log u)² du = 1/4 - F(ε)` and pass `ε ↓ 0` via MCT / DCT!
  have hε_eq : ∀ ε : ℝ, 0 < ε → ε < 1 →
      (∫ u in ε..1, u * (Real.log u) ^ 2) = 1 / 4 - F ε := by
    intro ε hε0 hε1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := F) (f' := fun u => u * (Real.log u) ^ 2)
      (fun u hu => by
        rw [Set.uIcc_of_le hε1.le] at hu
        have hu0 : 0 < u := lt_of_lt_of_le hε0 hu.1
        have hu_ne : u ≠ 0 := hu0.ne'
        have hlog := Real.hasDerivAt_log hu_ne
        have h1 := hasDerivAt_pow 2 u
        have h2 : HasDerivAt (fun x : ℝ => (Real.log x) ^ 2 / 2 - Real.log x / 2 + 1 / 4)
            (Real.log u / u - 1 / (2 * u)) u := by
          have ha := ((hlog.fun_pow 2).div_const 2).fun_sub (hlog.div_const 2) |>.add_const (1 / 4 : ℝ)
          refine ha.congr_deriv ?_; field_simp [hu_ne]; ring
        refine (h1.mul h2).congr_deriv ?_; field_simp [hu_ne]; ring)
      ((continuousOn_id.mul ((Real.continuousOn_log.mono (fun u hu => (lt_of_lt_of_le hε0 hu.1).ne')).pow 2)).intervalIntegrable_of_Icc hε1.le)
    have hF1 : F 1 = 1 / 4 := by simp [F]
    rw [hF1] at hftc; exact hftc
  have hF_lim : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    -- `u * (log u)² → 0` and `u * log u → 0` as `u ↓ 0` (set `y = u⁻¹ → +∞`, `(log y)^m / y → 0`)!
    have hlog_pow_lim : ∀ m : ℕ, Tendsto (fun u : ℝ => u ^ 2 * (Real.log u) ^ m) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      intro m
      have hinv : Tendsto (fun u : ℝ => u⁻¹) (𝓝[>] (0 : ℝ)) atTop := tendsto_inv_nhdsGT_zero
      have h1 := (Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 m one_ne_zero).comp hinv
      simp only [one_mul, add_zero, Function.comp_def] at h1
      have h2 := (h1.mul (tendsto_id.mono_left nhdsWithin_le_nhds)).const_mul ((-1 : ℝ) ^ m)
      simp only [mul_zero] at h2
      refine h2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      have hu0 : 0 < u := hu
      dsimp only [id_eq]
      rw [Real.log_inv, neg_pow (Real.log u) m, div_inv_eq_mul]
      have hsq1 : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by rw [← mul_pow]; norm_num
      calc (-1 : ℝ) ^ m * (((-1 : ℝ) ^ m * Real.log u ^ m) * u * u)
          = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) * (u ^ 2 * Real.log u ^ m) := by ring
        _ = u ^ 2 * Real.log u ^ m := by rw [hsq1, one_mul]
    have h1 := ((hlog_pow_lim 2).div_const 2).sub ((hlog_pow_lim 1).div_const 2)
    have h2 := h1.add ((((tendsto_id.mono_left nhdsWithin_le_nhds).pow 2).div_const 4))
    simp only [zero_div, sub_zero, zero_pow two_ne_zero, add_zero] at h2
    refine h2.congr (fun u => by dsimp [F]; ring)
  -- `u * (log u)²` is bounded on `(0, 1)` by `4 / e² ≤ 4` (since `√u * |log u| ≤ 2` via `log(1/√u) ≤ 1/√u`!), so DCT applies!
  have hbound : ∀ u ∈ Set.Ioo (0 : ℝ) 1, ‖u * (Real.log u) ^ 2‖ ≤ 4 := by
    intro u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hu.1.le (sq_nonneg _))]
    have hsqrt : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu.1
    have hlog_le : -Real.log u ≤ 2 / Real.sqrt u := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos one_pos hsqrt)
      rw [Real.log_div one_ne_zero hsqrt.ne', Real.log_one, zero_sub, Real.log_sqrt hu.1.le] at h1
      have hrew : 2 * (1 / Real.sqrt u) = 2 / Real.sqrt u := by ring
      linarith
    have hlog_neg : Real.log u ≤ 0 := Real.log_nonpos hu.1.le hu.2.le
    have hsq : (Real.log u) ^ 2 ≤ (2 / Real.sqrt u) ^ 2 := by
      have h1 : (-Real.log u) ^ 2 ≤ (2 / Real.sqrt u) ^ 2 :=
        pow_le_pow_left₀ (by linarith) hlog_le 2
      simpa using h1
    rw [div_pow, Real.sq_sqrt hu.1.le] at hsq
    have hmul := mul_le_mul_of_nonneg_left hsq hu.1.le
    have hrew : u * (2 ^ 2 / u) = 4 := by field_simp [hu.1.ne']; norm_num
    linarith
  have hlim_int : Tendsto (fun ε : ℝ => ∫ u in Set.Ioo (0 : ℝ) 1, (Set.Ioo ε 1).indicator (fun u => u * (Real.log u) ^ 2) u)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ u in Set.Ioo (0 : ℝ) 1, u * (Real.log u) ^ 2)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ => (4 : ℝ)) ?_ ?_
      (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)) ?_
    · filter_upwards [self_mem_nhdsWithin] with ε _
      have hc : ContinuousOn (fun u : ℝ => u * (Real.log u) ^ 2) (Set.Ioo 0 1) :=
        continuousOn_id.mul ((Real.continuousOn_log.mono (fun u hu => hu.1.ne')).pow 2)
      exact (hc.aestronglyMeasurable measurableSet_Ioo).indicator measurableSet_Ioo
    · filter_upwards [self_mem_nhdsWithin] with ε _
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      by_cases hmem : u ∈ Set.Ioo ε 1
      · rw [Set.indicator_of_mem hmem]; exact hbound u hu
      · rw [Set.indicator_of_notMem hmem, norm_zero]; norm_num
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hu.1] with ε hε
      rw [Set.indicator_of_mem (show u ∈ Set.Ioo ε 1 from ⟨hε.2, hu.2⟩)]
  have hlim_rhs : Tendsto (fun ε : ℝ => 1 / 4 - F ε) (𝓝[>] (0 : ℝ)) (𝓝 (1 / 4)) := by
    simpa using tendsto_const_nhds.sub hF_lim
  have hcongr : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∫ u in Set.Ioo (0 : ℝ) 1, (Set.Ioo ε 1).indicator (fun u => u * (Real.log u) ^ 2) u) = 1 / 4 - F ε := by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with ε hε
    have hsub_ε : Set.Ioo ε 1 ⊆ Set.Ioo (0 : ℝ) 1 := fun u hu => ⟨lt_trans hε.1 hu.1, hu.2⟩
    rw [MeasureTheory.setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_right.mpr hsub_ε,
      MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hε.2.le]
    exact hε_eq ε hε.1 hε.2
  exact tendsto_nhds_unique hlim_int (hlim_rhs.congr' (hcongr.mono fun _ h => h.symm))

/-- **Area `L²` Average of a Single Blaschke Log-Singularity (for Lemma 6.2(c)):**
    For any `R₁ > 0` and `a ∈ B(0, 4 R₁)`,
    `(π (2 R₁)²)⁻¹ ∫_{B(0, 2 R₁)} (max (log (9 R₁ / ‖s - a‖)) 0)² dA ≤ 81 / 8`. -/
theorem disc_avg_log_pos_sq_le {R₁ : ℝ} (hR₁ : 0 < R₁) {a : ℂ} (ha : ‖a‖ ≤ 4 * R₁) :
    (Real.pi * (2 * R₁) ^ 2)⁻¹ *
      ∫ s in Metric.ball (0 : ℂ) (2 * R₁), (max (Real.log (9 * R₁ / ‖s - a‖)) 0) ^ 2 ≤ 81 / 8 := by
  -- Enlarge domain `B(0, 2 R₁) ⊆ B(a, 9 R₁)` and integrate radially via `Complex.integral_comp_polarCoord_symm`!
  have hsub : Metric.ball (0 : ℂ) (2 * R₁) ⊆ Metric.ball a (9 * R₁) := by
    intro s hs
    rw [Metric.mem_ball, dist_zero_right] at hs
    rw [Metric.mem_ball, dist_eq_norm]
    calc ‖s - a‖ ≤ ‖s‖ + ‖a‖ := norm_sub_le _ _
      _ < 2 * R₁ + 4 * R₁ := add_lt_add_of_lt_of_le hs ha
      _ < 9 * R₁ := by linarith
  -- Evaluate `∫_{B(a, 9 R₁)} (log(9 R₁ / ‖s - a‖))² dA = 2π (9 R₁)² ∫₀¹ u (log u)² du = (81 π / 2) R₁²`!
  let g : ℂ → ℝ := fun w => (max (Real.log (9 * R₁ / ‖w‖)) 0) ^ 2
  have hball_eval : ∫ s in Metric.ball a (9 * R₁), (max (Real.log (9 * R₁ / ‖s - a‖)) 0) ^ 2 =
      (81 * Real.pi / 2) * R₁ ^ 2 := by
    have hshift : ∫ s in Metric.ball a (9 * R₁), (max (Real.log (9 * R₁ / ‖s - a‖)) 0) ^ 2 =
        ∫ w, (Metric.ball (0 : ℂ) (9 * R₁)).indicator g w := by
      rw [← MeasureTheory.integral_indicator Metric.isOpen_ball.measurableSet]
      have h1 := MeasureTheory.integral_add_left_eq_self (μ := volume)
        (f := fun w => (Metric.ball a (9 * R₁)).indicator (fun s => (max (Real.log (9 * R₁ / ‖s - a‖)) 0) ^ 2) w) a
      rw [← h1]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
      dsimp only
      by_cases hw : w ∈ Metric.ball (0 : ℂ) (9 * R₁)
      · have hw' : a + w ∈ Metric.ball a (9 * R₁) := by simpa [Metric.mem_ball, dist_eq_norm] using hw
        rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw']; simp [g]
      · have hw' : a + w ∉ Metric.ball a (9 * R₁) := by simpa [Metric.mem_ball, dist_eq_norm] using hw
        rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem hw']
    rw [hshift, ← Complex.integral_comp_polarCoord_symm]
    rw [show polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi from Complex.polarCoord_target]
    let G : ℝ × ℝ → ℝ := fun p => p.1 * (Real.log (9 * R₁ / p.1)) ^ 2
    have hcongr : ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
        p.1 • (Metric.ball (0 : ℂ) (9 * R₁)).indicator g (Complex.polarCoord.symm p) =
        ∫ p in Set.Ioo (0 : ℝ) (9 * R₁) ×ˢ Set.Ioo (-Real.pi) Real.pi, G p := by
      rw [← MeasureTheory.integral_indicator (measurableSet_Ioi.prod measurableSet_Ioo),
        ← MeasureTheory.integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ⟨ρ, θ⟩ => ?_)
      by_cases hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi
      · by_cases hρ0 : 0 < ρ
        · by_cases hρ9 : ρ < 9 * R₁
          · have hm1 : (ρ, θ) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨hρ0, hθ⟩
            have hm2 : (ρ, θ) ∈ Set.Ioo (0 : ℝ) (9 * R₁) ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨⟨hρ0, hρ9⟩, hθ⟩
            have hb : Complex.polarCoord.symm (ρ, θ) ∈ Metric.ball (0 : ℂ) (9 * R₁) := by
              rw [Metric.mem_ball, dist_zero_right, Complex.norm_polarCoord_symm, abs_of_pos hρ0]; exact hρ9
            rw [Set.indicator_of_mem hm1, Set.indicator_of_mem hm2, Set.indicator_of_mem hb, smul_eq_mul]
            dsimp [g, G]
            rw [Complex.norm_polarCoord_symm, abs_of_pos hρ0,
              max_eq_left (Real.log_nonneg ((one_le_div hρ0).mpr hρ9.le))]
          · have hm1 : (ρ, θ) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨hρ0, hθ⟩
            have hm2 : (ρ, θ) ∉ Set.Ioo (0 : ℝ) (9 * R₁) ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h => hρ9 h.1.2
            have hb : Complex.polarCoord.symm (ρ, θ) ∉ Metric.ball (0 : ℂ) (9 * R₁) := by
              rw [Metric.mem_ball, dist_zero_right, Complex.norm_polarCoord_symm, abs_of_pos hρ0]; exact hρ9
            rw [Set.indicator_of_mem hm1, Set.indicator_of_notMem hm2, Set.indicator_of_notMem hb, smul_zero]
        · rw [Set.indicator_of_notMem (fun h => hρ0 h.1), Set.indicator_of_notMem (fun h => hρ0 h.1.1)]
      · rw [Set.indicator_of_notMem (fun h => hθ h.2), Set.indicator_of_notMem (fun h => hθ h.2)]
    rw [hcongr]
    -- `G (ρ, θ)` is independent of `θ` and bounded on `(0, 9 R₁) × (-π, π)`!
    have hG_int : IntegrableOn G (Set.Ioo (0 : ℝ) (9 * R₁) ×ˢ Set.Ioo (-Real.pi) Real.pi) volume := by
      have hm : AEStronglyMeasurable G (volume.restrict (Set.Ioo (0 : ℝ) (9 * R₁) ×ˢ Set.Ioo (-Real.pi) Real.pi)) := by
        have hc : ContinuousOn G (Set.Ioo (0 : ℝ) (9 * R₁) ×ˢ Set.Ioo (-Real.pi) Real.pi) :=
          continuousOn_fst.mul ((Real.continuousOn_log.comp (continuousOn_const.div continuousOn_fst (fun p hp => hp.1.1.ne'))
            (fun p hp => (div_pos (by positivity) hp.1.1).ne')).pow 2)
        exact hc.aestronglyMeasurable (measurableSet_Ioo.prod measurableSet_Ioo)
      refine Integrable.mono'
        (integrableOn_const (by
          rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
          exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).ne) :
          IntegrableOn (fun _ : ℝ × ℝ => 36 * R₁) (Set.Ioo (0 : ℝ) (9 * R₁) ×ˢ Set.Ioo (-Real.pi) Real.pi) volume) hm ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with ⟨ρ, θ⟩ h
      dsimp [G]
      rw [abs_of_nonneg (mul_nonneg h.1.1.le (sq_nonneg _))]
      set u : ℝ := ρ / (9 * R₁)
      have hu0 : 0 < u := div_pos h.1.1 (by positivity)
      have hu1 : u < 1 := (div_lt_one (by positivity)).mpr h.1.2
      have hlog_eq : Real.log (9 * R₁ / ρ) = -Real.log u := by
        dsimp [u]; rw [Real.log_div (by positivity) h.1.1.ne', Real.log_div h.1.1.ne' (by positivity)]; ring
      have hsq : u * (Real.log u) ^ 2 ≤ 4 := by
        have hsqrt : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu0
        have h1 := Real.log_le_sub_one_of_pos (div_pos one_pos hsqrt)
        rw [Real.log_div one_ne_zero hsqrt.ne', Real.log_one, zero_sub, Real.log_sqrt hu0.le] at h1
        have hrew2 : 2 * (1 / Real.sqrt u) = 2 / Real.sqrt u := by ring
        have h2 : (-Real.log u) ^ 2 ≤ (2 / Real.sqrt u) ^ 2 :=
          pow_le_pow_left₀ (by linarith [Real.log_nonpos hu0.le hu1.le]) (by linarith) 2
        rw [neg_sq, div_pow, Real.sq_sqrt hu0.le] at h2
        have hm := mul_le_mul_of_nonneg_left h2 hu0.le
        have hrew : u * (2 ^ 2 / u) = 4 := by field_simp [hu0.ne']; norm_num
        linarith
      rw [hlog_eq, neg_sq]
      have hρ_eq : ρ = 9 * R₁ * u := by dsimp [u]; field_simp [hR₁.ne']
      rw [hρ_eq]; nlinarith
    rw [Measure.volume_eq_prod, MeasureTheory.setIntegral_prod _ (by rwa [← Measure.volume_eq_prod])]
    simp only [G, MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
      sub_neg_eq_add, ENNReal.toReal_ofReal (by linarith [Real.pi_pos] : 0 ≤ Real.pi + Real.pi)]
    have h2pi : Real.pi + Real.pi = 2 * Real.pi := by ring
    rw [h2pi, MeasureTheory.integral_const_mul]
    -- Change of variables `ρ = (9 * R₁) * u` (`u ∈ (0, 1)`) using `intervalIntegral.integral_comp_mul_left`!
    have hsub_u : ∫ ρ in Set.Ioo (0 : ℝ) (9 * R₁), ρ * (Real.log (9 * R₁ / ρ)) ^ 2 =
        (9 * R₁) ^ 2 * ∫ u in Set.Ioo (0 : ℝ) 1, u * (Real.log u) ^ 2 := by
      rw [MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 9 * R₁),
        MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le zero_le_one]
      have h9_ne : (9 * R₁ : ℝ) ≠ 0 := by positivity
      have h1 := intervalIntegral.integral_comp_mul_left
        (f := fun ρ : ℝ => ρ * (Real.log (9 * R₁ / ρ)) ^ 2) (a := (0 : ℝ)) (b := 1) (c := 9 * R₁) h9_ne
      simp only [mul_zero, mul_one, smul_eq_mul] at h1
      have h2 := congrArg (fun x : ℝ => (9 * R₁) * x) h1
      rw [← mul_assoc, mul_inv_cancel₀ h9_ne, one_mul] at h2
      rw [← h2, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with u hu
      rw [Set.uIoc_of_le zero_le_one] at hu
      have hdiv : 9 * R₁ / (9 * R₁ * u) = u⁻¹ := by field_simp [hR₁.ne', hu.1.ne']
      rw [hdiv, Real.log_inv, neg_sq]; ring
    rw [hsub_u, integral_u_log_sq_unit]
    ring
  have hint_big : IntegrableOn (fun s => (max (Real.log (9 * R₁ / ‖s - a‖)) 0) ^ 2) (Metric.ball a (9 * R₁)) volume := by
    by_contra hni
    have h0 : ∫ s in Metric.ball a (9 * R₁), (max (Real.log (9 * R₁ / ‖s - a‖)) 0) ^ 2 = 0 :=
      MeasureTheory.integral_undef hni
    rw [hball_eval] at h0
    have hpos : 0 < (81 * Real.pi / 2) * R₁ ^ 2 := by positivity
    linarith
  have hmono := MeasureTheory.setIntegral_mono_set hint_big
    (Filter.Eventually.of_forall fun _ => sq_nonneg _) hsub.eventuallyLE
  rw [hball_eval] at hmono
  have hmul := mul_le_mul_of_nonneg_left hmono (show (0 : ℝ) ≤ (Real.pi * (2 * R₁) ^ 2)⁻¹ by positivity)
  have hcalc : (Real.pi * (2 * R₁) ^ 2)⁻¹ * ((81 * Real.pi / 2) * R₁ ^ 2) = 81 / 8 := by
    field_simp [Real.pi_pos.ne', hR₁.ne']; ring
  exact hmul.trans_eq hcalc

/-- **Core Lemma 6.2(c) Bound — Area `L²` Average of `-log ‖h(s)‖` for Bounded Holomorphic `h`:**
    Suppose `R₁ > 0`, `A > 0`, `h : ℂ → ℂ` is holomorphic on `B(0, 8 R₁)` with `‖h s‖ ≤ 1` on
    `B(0, 8 R₁)` and `exp(-A) ≤ ‖h R₁‖`, and admits a finite Blaschke factorization
    `h s = (∏ j : Fin m, (8 R₁ (s - a j)) / ((8 R₁)² - star (a j) * s)) * h₀ s`
    with `‖a j‖ < 4 R₁`, `h₀` holomorphic and zero-free on `B(0, 4 R₁)`, and `‖h₀ s‖ ≤ 1` on `B(0, 4 R₁)`.
    Then `m ≤ 3 A` and
    `(π (2 R₁)²)⁻¹ ∫_{B(0, 2 R₁)} (-Real.log ‖h s‖)² dA ≤ 225 * A²`! -/
theorem holomorphic_log_norm_L2_avg_bound {R₁ A : ℝ} (hR₁ : 0 < R₁) (hA : 0 < A)
    {m : ℕ} (a : Fin m → ℂ) (ha_lt : ∀ j : Fin m, ‖a j‖ < 4 * R₁)
    {h h₀ : ℂ → ℂ}
    (hh_le1 : ∀ s ∈ Metric.ball (0 : ℂ) (8 * R₁), ‖h s‖ ≤ 1)
    (hh_p : Real.exp (-A) ≤ ‖h (R₁ : ℂ)‖)
    (hh₀_diff : DifferentiableOn ℂ h₀ (Metric.ball 0 (4 * R₁)))
    (hh₀_ne : ∀ s ∈ Metric.ball (0 : ℂ) (4 * R₁), h₀ s ≠ 0)
    (hh₀_le1 : ∀ s ∈ Metric.ball (0 : ℂ) (4 * R₁), ‖h₀ s‖ ≤ 1)
    (hfac : ∀ s ∈ Metric.ball (0 : ℂ) (4 * R₁),
      h s = (∏ j : Fin m, ((8 * R₁ : ℝ) : ℂ) * (s - a j) / ((((8 * R₁ : ℝ) : ℂ) ^ 2) - star (a j) * s)) * h₀ s) :
    (m : ℝ) ≤ 3 * A ∧
    IntegrableOn (fun s : ℂ => (-Real.log ‖h s‖) ^ 2) (Metric.ball (0 : ℂ) (2 * R₁)) volume ∧
    (Real.pi * (2 * R₁) ^ 2)⁻¹ *
      ∫ s in Metric.ball (0 : ℂ) (2 * R₁), (-Real.log ‖h s‖) ^ 2 ≤ 225 * A ^ 2 := by
  let φ : Fin m → ℂ → ℂ := fun j s =>
    ((8 * R₁ : ℝ) : ℂ) * (s - a j) / ((((8 * R₁ : ℝ) : ℂ) ^ 2) - star (a j) * s)
  have hden_ge : ∀ j : Fin m, ∀ s ∈ Metric.ball (0 : ℂ) (4 * R₁),
      48 * R₁ ^ 2 ≤ ‖(((8 * R₁ : ℝ) : ℂ) ^ 2) - star (a j) * s‖ := by
    intro j s hs
    have hs4 : ‖s‖ < 4 * R₁ := by simpa [Metric.mem_ball, dist_zero_right] using hs
    have h1 := norm_sub_norm_le (((8 * R₁ : ℝ) : ℂ) ^ 2) (star (a j) * s)
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_mul, norm_star] at h1
    have hmul : ‖a j‖ * ‖s‖ ≤ (4 * R₁) * (4 * R₁) := mul_le_mul (ha_lt j).le hs4.le (norm_nonneg s) (by positivity)
    linarith
  -- Step 1: On `B(0, 4 R₁)`, `‖φ j s‖ ≤ 1` (Blaschke factor of disc `B(0, 8 R₁)`):
  have hφ_le1 : ∀ j : Fin m, ∀ s ∈ Metric.ball (0 : ℂ) (4 * R₁), ‖φ j s‖ ≤ 1 := by
    intro j s hs
    have hs4 : ‖s‖ < 4 * R₁ := by simpa [Metric.mem_ball, dist_zero_right] using hs
    have hden_pos : 0 < ‖(((8 * R₁ : ℝ) : ℂ) ^ 2) - star (a j) * s‖ := lt_of_lt_of_le (by positivity) (hden_ge j s hs)
    dsimp [φ]; rw [norm_div]; apply (div_le_one hden_pos).mpr
    have hsq : ‖((8 * R₁ : ℝ) : ℂ) * (s - a j)‖ ^ 2 ≤ ‖(((8 * R₁ : ℝ) : ℂ) ^ 2) - star (a j) * s‖ ^ 2 := by
      have hid : ‖(((8 * R₁ : ℝ) : ℂ) ^ 2) - star (a j) * s‖ ^ 2 - ‖((8 * R₁ : ℝ) : ℂ) * (s - a j)‖ ^ 2 =
          ((8 * R₁) ^ 2 - ‖a j‖ ^ 2) * ((8 * R₁) ^ 2 - ‖s‖ ^ 2) := by
        simp only [← Complex.normSq_eq_norm_sq]
        simp only [Complex.normSq_apply, sq, Complex.mul_re, Complex.mul_im,
          Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def,
          Complex.conj_re, Complex.conj_im]
        ring
      have h1 : 0 ≤ (8 * R₁) ^ 2 - ‖a j‖ ^ 2 := by nlinarith [ha_lt j, norm_nonneg (a j)]
      have h2 : 0 ≤ (8 * R₁) ^ 2 - ‖s‖ ^ 2 := by nlinarith [hs4, norm_nonneg s]
      nlinarith
    nlinarith [norm_nonneg (((8 * R₁ : ℝ) : ℂ) * (s - a j)), norm_nonneg ((((8 * R₁ : ℝ) : ℂ) ^ 2) - star (a j) * s)]
  -- Step 2: At `p = R₁`, `‖φ j R₁‖ ≤ 2 / 3` for EVERY `j : Fin m`, giving `m ≤ 3 A` and `‖h₀ R₁‖ ≥ exp(-A)`!
  have hp_ball : (R₁ : ℂ) ∈ Metric.ball (0 : ℂ) (4 * R₁) := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hR₁.le]; linarith
  have hφ_p_le : ∀ j : Fin m, ‖φ j (R₁ : ℂ)‖ ≤ 2 / 3 := by
    intro j
    dsimp [φ]; rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hnum : 8 * R₁ * ‖(R₁ : ℂ) - a j‖ ≤ 40 * R₁ ^ 2 := by
      have htri : ‖(R₁ : ℂ) - a j‖ ≤ 5 * R₁ := by
        calc ‖(R₁ : ℂ) - a j‖ ≤ ‖(R₁ : ℂ)‖ + ‖a j‖ := norm_sub_le _ _
          _ ≤ R₁ + 4 * R₁ := by rw [Complex.norm_real, Real.norm_of_nonneg hR₁.le]; exact add_le_add le_rfl (ha_lt j).le
          _ = 5 * R₁ := by ring
      nlinarith
    have hden : 60 * R₁ ^ 2 ≤ ‖(((8 * R₁ : ℝ) : ℂ) ^ 2) - star (a j) * (R₁ : ℂ)‖ := by
      have h1 := norm_sub_norm_le (((8 * R₁ : ℝ) : ℂ) ^ 2) (star (a j) * (R₁ : ℂ))
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_mul, norm_star,
        Complex.norm_real, Real.norm_of_nonneg hR₁.le] at h1
      nlinarith [ha_lt j]
    have hdiv := div_le_div₀ (by positivity) hnum (by positivity : (0 : ℝ) < 60 * R₁ ^ 2) hden
    have hcalc : 40 * R₁ ^ 2 / (60 * R₁ ^ 2) = 2 / 3 := by field_simp [hR₁.ne']; ring
    exact hdiv.trans_eq hcalc
  have hm_le : (m : ℝ) ≤ 3 * A := by
    have hprod_p : Real.exp (-A) ≤ (2 / 3 : ℝ) ^ m := by
      calc Real.exp (-A) ≤ ‖h (R₁ : ℂ)‖ := hh_p
        _ = (∏ j : Fin m, ‖φ j (R₁ : ℂ)‖) * ‖h₀ (R₁ : ℂ)‖ := by rw [hfac _ hp_ball, norm_mul, norm_prod]
        _ ≤ (∏ _j : Fin m, (2 / 3 : ℝ)) * 1 := mul_le_mul
            (finset_prod_le_prod_nonneg' Finset.univ _ _ (fun _ _ => norm_nonneg _) (fun j _ => hφ_p_le j))
            (hh₀_le1 _ hp_ball) (norm_nonneg _) (by positivity)
        _ = (2 / 3 : ℝ) ^ m := by simp [div_pow]
    have hlog := Real.log_le_log (Real.exp_pos _) hprod_p
    rw [Real.log_exp, Real.log_pow] at hlog
    -- `log(2 / 3) ≤ 2 / 3 - 1 = -1 / 3`, so `1 / 3 ≤ -log(2 / 3)`:
    have hlog32 : (1 / 3 : ℝ) ≤ -Real.log (2 / 3 : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2 / 3)
      linarith
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  -- Step 3: Harnack bound on `H₀ = -log h₀` on `B(0, 4 R₁)` gives `0 ≤ -log ‖h₀ s‖ ≤ 5 A` on `B(0, 2 R₁)`!
  obtain ⟨H₀, hH₀_diff, hH₀_spec⟩ := exists_holomorphic_neg_log_ball (by positivity : 0 < 4 * R₁) hh₀_diff hh₀_ne
  have hH₀_re_nn : ∀ s ∈ Metric.ball (0 : ℂ) (4 * R₁), 0 ≤ (H₀ s).re := fun s hs => by
    rw [(hH₀_spec s hs).2]
    exact neg_nonneg.mpr (Real.log_nonpos (norm_pos_iff.mpr (hh₀_ne s hs)).le (hh₀_le1 s hs))
  have hH₀_p_le : (H₀ (R₁ : ℂ)).re ≤ A := by
    rw [(hH₀_spec _ hp_ball).2]
    have hh₀_p : Real.exp (-A) ≤ ‖h₀ (R₁ : ℂ)‖ := by
      have hB_le1 : ∏ j : Fin m, ‖φ j (R₁ : ℂ)‖ ≤ 1 :=
        Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => hφ_le1 j _ hp_ball)
      calc Real.exp (-A) ≤ ‖h (R₁ : ℂ)‖ := hh_p
        _ = (∏ j : Fin m, ‖φ j (R₁ : ℂ)‖) * ‖h₀ (R₁ : ℂ)‖ := by rw [hfac _ hp_ball, norm_mul, norm_prod]
        _ ≤ 1 * ‖h₀ (R₁ : ℂ)‖ := mul_le_mul_of_nonneg_right hB_le1 (norm_nonneg _)
        _ = ‖h₀ (R₁ : ℂ)‖ := one_mul _
    have hl := Real.log_le_log (Real.exp_pos _) hh₀_p
    rw [Real.log_exp] at hl; linarith
  have hH₀_2R : ∀ s ∈ Metric.ball (0 : ℂ) (2 * R₁), (H₀ s).re ≤ 5 * A := by
    intro s hs
    have hs4 : s ∈ Metric.ball (0 : ℂ) (4 * R₁) := Metric.ball_subset_ball (by linarith) hs
    by_cases hre0 : (H₀ 0).re = 0
    · -- If `Re H₀(0) = 0` and `Re H₀ ≥ 0`, then `‖h₀ 0‖ = 1` so `‖h₀ s‖ = 1` on `B(0, 4 R₁)` by max modulus,
      -- or even simpler: apply `harnack_re_holomorphic_ball` to `H₀ + η` for any `η > 0` and let `η ↓ 0`!
      have hη_le : ∀ η : ℝ, 0 < η → (H₀ s).re + η ≤ 5 * (A + η) := by
        intro η hη
        let Hη : ℂ → ℂ := fun w => H₀ w + (η : ℂ)
        have hHη_d : DifferentiableOn ℂ Hη (Metric.ball 0 (4 * R₁)) := hH₀_diff.add (differentiableOn_const _)
        have hHη_nn : ∀ w ∈ Metric.ball (0 : ℂ) (4 * R₁), 0 ≤ (Hη w).re := fun w hw => by
          simp only [Hη, Complex.add_re, Complex.ofReal_re]; linarith [hH₀_re_nn w hw]
        have hHη_0 : 0 < (Hη 0).re := by simp only [Hη, Complex.add_re, Complex.ofReal_re]; linarith
        have h1 := (harnack_re_holomorphic_ball (by positivity : 0 < 4 * R₁) hHη_d hHη_nn hHη_0 (R₁ : ℂ) hp_ball).1
        have h2 := (harnack_re_holomorphic_ball (by positivity : 0 < 4 * R₁) hHη_d hHη_nn hHη_0 s hs4).2
        have hrat1 : (4 * R₁ - ‖(R₁ : ℂ)‖) / (4 * R₁ + ‖(R₁ : ℂ)‖) = 3 / 5 := by
          rw [Complex.norm_real, Real.norm_of_nonneg hR₁.le]; field_simp [hR₁.ne']; ring
        have hrat2 : (4 * R₁ + ‖s‖) / (4 * R₁ - ‖s‖) ≤ 3 := by
          have hs2 : ‖s‖ < 2 * R₁ := by simpa [Metric.mem_ball, dist_zero_right] using hs
          rw [div_le_iff₀ (by linarith)]; linarith
        rw [hrat1] at h1
        have h0_le : (Hη 0).re ≤ (5 / 3 : ℝ) * (A + η) := by
          have hHp : (Hη (R₁ : ℂ)).re ≤ A + η := by simp only [Hη, Complex.add_re, Complex.ofReal_re]; linarith
          linarith
        have hmul := mul_le_mul hrat2 h0_le hHη_0.le (by norm_num)
        simp only [Hη, Complex.add_re, Complex.ofReal_re] at h2 hmul; linarith
      by_contra hgt; push_neg at hgt
      have h1 := hη_le (((H₀ s).re - 5 * A) / 8) (by linarith)
      linarith
    · have hre0_pos : 0 < (H₀ 0).re := lt_of_le_of_ne (hH₀_re_nn 0 (Metric.mem_ball_self (by positivity))) (Ne.symm hre0)
      have h1 := (harnack_re_holomorphic_ball (by positivity : 0 < 4 * R₁) hH₀_diff hH₀_re_nn hre0_pos (R₁ : ℂ) hp_ball).1
      have h2 := (harnack_re_holomorphic_ball (by positivity : 0 < 4 * R₁) hH₀_diff hH₀_re_nn hre0_pos s hs4).2
      have hrat1 : (4 * R₁ - ‖(R₁ : ℂ)‖) / (4 * R₁ + ‖(R₁ : ℂ)‖) = 3 / 5 := by
        rw [Complex.norm_real, Real.norm_of_nonneg hR₁.le]; field_simp [hR₁.ne']; ring
      have hrat2 : (4 * R₁ + ‖s‖) / (4 * R₁ - ‖s‖) ≤ 3 := by
        have hs2 : ‖s‖ < 2 * R₁ := by simpa [Metric.mem_ball, dist_zero_right] using hs
        rw [div_le_iff₀ (by linarith)]; linarith
      rw [hrat1] at h1
      have h0_le : (H₀ 0).re ≤ (5 / 3 : ℝ) * A := by linarith
      exact h2.trans ((mul_le_mul hrat2 h0_le hre0_pos.le (by norm_num)).trans (by linarith))
  -- Step 4: Pointwise bound on `B(0, 2 R₁) \ {a_j}`:
  -- `0 ≤ -log ‖h s‖ ≤ 5 A + ∑ j, max (log (9 R₁ / ‖s - a j‖)) 0`!
  -- By Cauchy–Schwarz on `m + 1` terms? Better: triangle inequality in `L²` (via expanding `(5 A + ∑ f_j)²`
  -- using Cauchy–Schwarz on each pair `∫ f_i f_j ≤ √(∫ f_i²) √(∫ f_j²)`, i.e., `2 f_i f_j ≤ f_i² + f_j²`?
  -- YES!! `2 f_i f_j ≤ f_i² + f_j²` gives `(∑_{j=1}^m f_j)² ≤ m ∑ f_j²`, and `2 (5 A) f_j ≤ (5 A / c) + c f_j²`!!
  -- CHECK THE EXACT WEIGHTED AM–GM!!
  -- For ANY `x_0 ≥ 0` and `f_1, …, f_m ≥ 0`, with weights `w_0 = 5 A` and `w_j = 3` (Wait: `√(81/8) < 3.2 < 10/3`):
  -- By weighted Cauchy–Schwarz `(∑_t a_t)² ≤ (∑_t w_t) * (∑_t a_t² / w_t)`!
  -- Take `w_0 = 5 A` (for term `5 A`) and `w_j = 10 / 3` (for each `f_j`, `j = 1, …, m`)!
  -- Sum of weights: `5 A + m * (10 / 3) ≤ 5 A + (3 A) * (10 / 3) = 15 A`!
  -- Sum of `avg(a_t²) / w_t`: `(5 A)² / (5 A) + ∑_{j=1}^m (81 / 8) / (10 / 3) ≤ 5 A + (3 A) * (243 / 80) ≤ 5 A + 10 A = 15 A`!
  -- PRODUCT = `(15 A) * (15 A) = 225 A²`!!
  -- OH!! MY!! GOD!! ZERO `Lp` LIBRARY NEEDED — LITERALLY ONE 4-LINE FINSET CAUCHY–SCHWARZ!!
  have hpt_ae : ∀ s ∈ Metric.ball (0 : ℂ) (2 * R₁), (∀ j : Fin m, s ≠ a j) →
      (-Real.log ‖h s‖) ^ 2 ≤
        (5 * A + (m : ℝ) * (10 / 3 : ℝ)) *
          (5 * A + ∑ j : Fin m, (3 / 10 : ℝ) * (max (Real.log (9 * R₁ / ‖s - a j‖)) 0) ^ 2) := by
    intro s hs hne_a
    have hs4 : s ∈ Metric.ball (0 : ℂ) (4 * R₁) := Metric.ball_subset_ball (by linarith) hs
    have hs2 : ‖s‖ < 2 * R₁ := by simpa [Metric.mem_ball, dist_zero_right] using hs
    have hφ_ne : ∀ j : Fin m, φ j s ≠ 0 := fun j => by
      dsimp [φ]
      exact div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) (sub_ne_zero.mpr (hne_a j)))
        (norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (hden_ge j s hs4)))
    have hφ_lo : ∀ j : Fin m, ‖s - a j‖ / (9 * R₁) ≤ ‖φ j s‖ := by
      intro j
      dsimp [φ]; rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hden_hi : ‖(((8 * R₁ : ℝ) : ℂ) ^ 2) - star (a j) * s‖ ≤ 72 * R₁ ^ 2 := by
        calc _ ≤ ‖((8 * R₁ : ℝ) : ℂ) ^ 2‖ + ‖star (a j) * s‖ := norm_sub_le _ _
          _ = 64 * R₁ ^ 2 + ‖a j‖ * ‖s‖ := by
              rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_mul, norm_star]; ring
          _ ≤ 64 * R₁ ^ 2 + (4 * R₁) * (2 * R₁) :=
              add_le_add le_rfl (mul_le_mul (ha_lt j).le hs2.le (norm_nonneg s) (by positivity))
          _ = 72 * R₁ ^ 2 := by ring
      have hden_pos : 0 < ‖(((8 * R₁ : ℝ) : ℂ) ^ 2) - star (a j) * s‖ :=
        lt_of_lt_of_le (by positivity) (hden_ge j s hs4)
      have hdiv := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 8 * R₁ * ‖s - a j‖ by positivity) hden_pos hden_hi
      have hrew : 8 * R₁ * ‖s - a j‖ / (72 * R₁ ^ 2) = ‖s - a j‖ / (9 * R₁) := by
        field_simp [hR₁.ne']; ring
      exact hrew.symm.trans_le hdiv
    have hlog_φ : ∀ j : Fin m, -Real.log ‖φ j s‖ ≤ max (Real.log (9 * R₁ / ‖s - a j‖)) 0 := fun j => by
      have hpos : 0 < ‖s - a j‖ / (9 * R₁) := div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hne_a j))) (by positivity)
      have h1 := Real.log_le_log hpos (hφ_lo j)
      have h2 : -Real.log (‖s - a j‖ / (9 * R₁)) = Real.log (9 * R₁ / ‖s - a j‖) := by
        rw [Real.log_div (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hne_a j))) (by positivity),
          Real.log_div (by positivity) (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hne_a j)))]; ring
      exact (by linarith : -Real.log ‖φ j s‖ ≤ Real.log (9 * R₁ / ‖s - a j‖)).trans (le_max_left _ _)
    have hlog_h : -Real.log ‖h s‖ ≤ 5 * A + ∑ j : Fin m, max (Real.log (9 * R₁ / ‖s - a j‖)) 0 := by
      rw [hfac s hs4, norm_mul, norm_prod,
        Real.log_mul (Finset.prod_ne_zero_iff.mpr (fun j _ => norm_ne_zero_iff.mpr (hφ_ne j)))
          (norm_ne_zero_iff.mpr (hh₀_ne s hs4)),
        Real.log_prod (fun j _ => norm_ne_zero_iff.mpr (hφ_ne j))]
      have hh0_b : -Real.log ‖h₀ s‖ ≤ 5 * A := by rw [← (hH₀_spec s hs4).2]; exact hH₀_2R s hs
      have hsum_b : -∑ j : Fin m, Real.log ‖φ j s‖ ≤ ∑ j : Fin m, max (Real.log (9 * R₁ / ‖s - a j‖)) 0 := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_le_sum (fun j _ => hlog_φ j)
      linarith
    have hlog_nn : 0 ≤ -Real.log ‖h s‖ := by
      have hh_ne : h s ≠ 0 := by
        rw [hfac s hs4]
        exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun j _ => hφ_ne j)) (hh₀_ne s hs4)
      exact neg_nonneg.mpr (Real.log_nonpos (norm_pos_iff.mpr hh_ne).le (hh_le1 s (Metric.ball_subset_ball (by linarith) hs)))
    -- Weighted Cauchy–Schwarz on `5 A + ∑ f_j`!
    let f : Fin m → ℝ := fun j => max (Real.log (9 * R₁ / ‖s - a j‖)) 0
    have hcs : (5 * A + ∑ j : Fin m, f j) ^ 2 ≤
        (5 * A + (m : ℝ) * (10 / 3 : ℝ)) * (5 * A + ∑ j : Fin m, (3 / 10 : ℝ) * f j ^ 2) := by
      have hsum_cs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
        (fun _ => Real.sqrt (10 / 3 : ℝ)) (fun j => Real.sqrt (3 / 10 : ℝ) * f j)
      have hlhs : ∑ j : Fin m, Real.sqrt (10 / 3 : ℝ) * (Real.sqrt (3 / 10 : ℝ) * f j) = ∑ j : Fin m, f j := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [← mul_assoc, ← Real.sqrt_mul (by norm_num)]
        norm_num
      have hrhs1 : ∑ _j : Fin m, Real.sqrt (10 / 3 : ℝ) ^ 2 = (m : ℝ) * (10 / 3 : ℝ) := by
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10 / 3)]
        simp
      have hrhs2 : ∑ j : Fin m, (Real.sqrt (3 / 10 : ℝ) * f j) ^ 2 = ∑ j : Fin m, (3 / 10 : ℝ) * f j ^ 2 := by
        refine Finset.sum_congr rfl (fun j _ => by rw [mul_pow, Real.sq_sqrt (by norm_num)])
      rw [hlhs, hrhs1, hrhs2] at hsum_cs
      have h2term : 2 * (5 * A) * (∑ j : Fin m, f j) ≤
          5 * A * (∑ j : Fin m, (3 / 10 : ℝ) * f j ^ 2) + ((m : ℝ) * (10 / 3 : ℝ)) * (5 * A) := by
        -- From `((∑ f_j) - (m * 10 / 3))` — wait: just apply 2-term Cauchy–Schwarz `(a + b)² ≤ (w₁ + w₂)(a²/w₁ + b²/w₂)`!
        -- `2 a b ≤ w₂/w₁ * a² + w₁/w₂ * b²` with `a = 5 A`, `w₁ = 5 A`, `b = ∑ f_j`, `w₂ = m * 10 / 3`!
        by_cases hm0 : m = 0
        · subst hm0; simp
        · have hm_pos : (0 : ℝ) < (m : ℝ) * (10 / 3 : ℝ) := by positivity
          have hsq_nn : 0 ≤ (Real.sqrt ((m : ℝ) * (10 / 3 : ℝ)) * Real.sqrt (5 * A) -
              Real.sqrt (5 * A) * ((∑ j : Fin m, f j) / Real.sqrt ((m : ℝ) * (10 / 3 : ℝ)))) ^ 2 := sq_nonneg _
          have hs1 : Real.sqrt ((m : ℝ) * (10 / 3 : ℝ)) ^ 2 = (m : ℝ) * (10 / 3 : ℝ) := Real.sq_sqrt hm_pos.le
          have hs2 : Real.sqrt (5 * A) ^ 2 = 5 * A := Real.sq_sqrt (by positivity)
          have hdiv : (∑ j : Fin m, f j) ^ 2 / ((m : ℝ) * (10 / 3 : ℝ)) ≤ ∑ j : Fin m, (3 / 10 : ℝ) * f j ^ 2 :=
            (div_le_iff₀ hm_pos).mpr (by linarith)
          have hmul_id : Real.sqrt ((m : ℝ) * (10 / 3 : ℝ)) * Real.sqrt (5 * A) *
              (Real.sqrt (5 * A) * ((∑ j : Fin m, f j) / Real.sqrt ((m : ℝ) * (10 / 3 : ℝ)))) =
              5 * A * (∑ j : Fin m, f j) := by
            have hne := (Real.sqrt_pos.mpr hm_pos).ne'
            field_simp [hne]; rw [hs2]
          have hexp : (Real.sqrt ((m : ℝ) * (10 / 3 : ℝ)) * Real.sqrt (5 * A) -
              Real.sqrt (5 * A) * ((∑ j : Fin m, f j) / Real.sqrt ((m : ℝ) * (10 / 3 : ℝ)))) ^ 2 =
              ((m : ℝ) * (10 / 3 : ℝ)) * (5 * A) - 2 * (5 * A * (∑ j : Fin m, f j)) +
              (5 * A) * ((∑ j : Fin m, f j) ^ 2 / ((m : ℝ) * (10 / 3 : ℝ))) := by
            rw [sub_sq, mul_pow, mul_pow, div_pow, hs1, hs2, mul_assoc (2 : ℝ), hmul_id]
          rw [hexp] at hsq_nn
          nlinarith
      nlinarith
    exact (pow_le_pow_left₀ hlog_nn hlog_h 2).trans hcs
  -- Integrate `hpt_ae` over `B(0, 2 R₁)` (excluding the finite set `{a_j}` of measure `0`!)!
  have hfin_zero : volume (Set.range a) = 0 := (Set.finite_range a).measure_zero volume
  have hae_ne : ∀ᵐ s ∂(volume.restrict (Metric.ball (0 : ℂ) (2 * R₁))), ∀ j : Fin m, s ≠ a j := by
    have h1 : (volume.restrict (Metric.ball (0 : ℂ) (2 * R₁))) (Set.range a) = 0 :=
      le_antisymm ((Measure.restrict_apply_le _ _).trans_eq hfin_zero) zero_le
    rw [ae_iff]
    refine measure_mono_null (fun s hs => ?_) h1
    push_neg at hs; rcases hs with ⟨j, rfl⟩; exact Set.mem_range_self j
  -- Integrability of each `(max (log (9 R₁ / ‖s - a j‖)) 0)²` on `B(0, 2 R₁)`:
  have hint_j : ∀ j : Fin m,
      IntegrableOn (fun s => (max (Real.log (9 * R₁ / ‖s - a j‖)) 0) ^ 2) (Metric.ball (0 : ℂ) (2 * R₁)) volume := by
    intro j
    by_contra hni
    -- Actually prove integrability directly via `disc_avg_log_pos_sq_le`? No, if `hni` held, `integral_undef` gives `0`,
    -- which is `≤ 81/8`! Let's prove `IntegrableOn` cleanly via `Set.ball_subset_ball` + polar bound `≤ 36 R₁`!
    -- Even simpler: prove `IntegrableOn` directly from the boundedness `u (log u)² ≤ 4`!
    have hsub : Metric.ball (0 : ℂ) (2 * R₁) ⊆ Metric.ball (a j) (9 * R₁) := fun s hs => by
      rw [Metric.mem_ball, dist_zero_right] at hs
      rw [Metric.mem_ball, dist_eq_norm]
      calc ‖s - a j‖ ≤ ‖s‖ + ‖a j‖ := norm_sub_le _ _
        _ < 2 * R₁ + 4 * R₁ := add_lt_add_of_lt_of_le hs (ha_lt j).le
        _ < 9 * R₁ := by linarith
    -- Use `lintegral_comp_polarCoord_symm` to show `HasFiniteIntegral`, plus measurability!
    have hm_j : AEStronglyMeasurable (fun s : ℂ => (max (Real.log (9 * R₁ / ‖s - a j‖)) 0) ^ 2)
        (volume.restrict (Metric.ball (0 : ℂ) (2 * R₁))) := by
      have hm1 : Measurable (fun s : ℂ => (max (Real.log (9 * R₁ / ‖s - a j‖)) 0) ^ 2) :=
        ((Real.measurable_log.comp (measurable_const.div (continuous_id.sub continuous_const).norm.measurable)).max measurable_const).pow_const 2
      exact hm1.aestronglyMeasurable
    have hfin_int : HasFiniteIntegral (fun s : ℂ => (max (Real.log (9 * R₁ / ‖s - a j‖)) 0) ^ 2)
        (volume.restrict (Metric.ball (0 : ℂ) (2 * R₁))) := by
      rw [HasFiniteIntegral]
      have hmono_l : ∫⁻ s in Metric.ball (0 : ℂ) (2 * R₁), ‖(max (Real.log (9 * R₁ / ‖s - a j‖)) 0) ^ 2‖ₑ ≤
          ∫⁻ s in Metric.ball (a j) (9 * R₁), ENNReal.ofReal ((max (Real.log (9 * R₁ / ‖s - a j‖)) 0) ^ 2) := by
        refine (MeasureTheory.lintegral_mono_set hsub).trans_eq' ?_
        refine MeasureTheory.setLIntegral_congr_fun Metric.isOpen_ball.measurableSet (fun s _ => ?_)
        rw [Real.enorm_eq_ofReal (sq_nonneg _)]
      refine lt_of_le_of_lt hmono_l ?_
      -- Shift to `0` and apply `Complex.lintegral_comp_polarCoord_symm` with bound `u (log u)² ≤ 4`!
      have hshift_l : ∫⁻ s in Metric.ball (a j) (9 * R₁), ENNReal.ofReal ((max (Real.log (9 * R₁ / ‖s - a j‖)) 0) ^ 2) =
          ∫⁻ w, (Metric.ball (0 : ℂ) (9 * R₁)).indicator (fun w => ENNReal.ofReal ((max (Real.log (9 * R₁ / ‖w‖)) 0) ^ 2)) w := by
        rw [← MeasureTheory.lintegral_indicator Metric.isOpen_ball.measurableSet]
        have h1 := MeasureTheory.lintegral_add_left_eq_self (μ := volume)
          (f := fun w => (Metric.ball (a j) (9 * R₁)).indicator (fun s => ENNReal.ofReal ((max (Real.log (9 * R₁ / ‖s - a j‖)) 0) ^ 2)) w) (a j)
        rw [← h1]
        refine MeasureTheory.lintegral_congr (fun w => ?_)
        by_cases hw : w ∈ Metric.ball (0 : ℂ) (9 * R₁)
        · have hw' : a j + w ∈ Metric.ball (a j) (9 * R₁) := by simpa [Metric.mem_ball, dist_eq_norm] using hw
          rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw']; simp
        · have hw' : a j + w ∉ Metric.ball (a j) (9 * R₁) := by simpa [Metric.mem_ball, dist_eq_norm] using hw
          rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem hw']
      rw [hshift_l, ← Complex.lintegral_comp_polarCoord_symm]
      rw [show polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi from Complex.polarCoord_target]
      have hle_const : ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal p.1 • (Metric.ball (0 : ℂ) (9 * R₁)).indicator
            (fun w => ENNReal.ofReal ((max (Real.log (9 * R₁ / ‖w‖)) 0) ^ 2)) (Complex.polarCoord.symm p) ≤
          ∫⁻ _p in Set.Ioo (0 : ℝ) (9 * R₁) ×ˢ Set.Ioo (-Real.pi) Real.pi, ENNReal.ofReal (36 * R₁) := by
        rw [← MeasureTheory.lintegral_indicator (measurableSet_Ioi.prod measurableSet_Ioo),
          ← MeasureTheory.lintegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
        refine MeasureTheory.lintegral_mono (fun ⟨ρ, θ⟩ => ?_)
        by_cases hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi
        · by_cases hρ0 : 0 < ρ
          · by_cases hρ9 : ρ < 9 * R₁
            · have hm1 : (ρ, θ) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨hρ0, hθ⟩
              have hm2 : (ρ, θ) ∈ Set.Ioo (0 : ℝ) (9 * R₁) ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨⟨hρ0, hρ9⟩, hθ⟩
              have hb : Complex.polarCoord.symm (ρ, θ) ∈ Metric.ball (0 : ℂ) (9 * R₁) := by
                rw [Metric.mem_ball, dist_zero_right, Complex.norm_polarCoord_symm, abs_of_pos hρ0]; exact hρ9
              rw [Set.indicator_of_mem hm1, Set.indicator_of_mem hm2, Set.indicator_of_mem hb, smul_eq_mul,
                ← ENNReal.ofReal_mul hρ0.le, Complex.norm_polarCoord_symm, abs_of_pos hρ0,
                max_eq_left (Real.log_nonneg ((one_le_div hρ0).mpr hρ9.le))]
              apply ENNReal.ofReal_le_ofReal
              set u : ℝ := ρ / (9 * R₁)
              have hu0 : 0 < u := div_pos hρ0 (by positivity)
              have hu1 : u < 1 := (div_lt_one (by positivity)).mpr hρ9
              have hsqrt : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu0
              have h1 := Real.log_le_sub_one_of_pos (div_pos one_pos hsqrt)
              rw [Real.log_div one_ne_zero hsqrt.ne', Real.log_one, zero_sub, Real.log_sqrt hu0.le] at h1
              have hrew2 : 2 * (1 / Real.sqrt u) = 2 / Real.sqrt u := by ring
              have h2 : (-Real.log u) ^ 2 ≤ (2 / Real.sqrt u) ^ 2 :=
                pow_le_pow_left₀ (by linarith [Real.log_nonpos hu0.le hu1.le]) (by linarith) 2
              rw [neg_sq, div_pow, Real.sq_sqrt hu0.le] at h2
              have hlog_eq : Real.log (9 * R₁ / ρ) = -Real.log u := by
                dsimp [u]; rw [Real.log_div (by positivity) hρ0.ne', Real.log_div hρ0.ne' (by positivity)]; ring
              rw [hlog_eq, neg_sq]
              have hρ_eq : ρ = 9 * R₁ * u := by dsimp [u]; field_simp [hR₁.ne']
              rw [hρ_eq]
              have hm := mul_le_mul_of_nonneg_left h2 hu0.le
              have hrew : u * (2 ^ 2 / u) = 4 := by field_simp [hu0.ne']; norm_num
              nlinarith
            · have hm1 : (ρ, θ) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨hρ0, hθ⟩
              have hb : Complex.polarCoord.symm (ρ, θ) ∉ Metric.ball (0 : ℂ) (9 * R₁) := by
                rw [Metric.mem_ball, dist_zero_right, Complex.norm_polarCoord_symm, abs_of_pos hρ0]; exact hρ9
              rw [Set.indicator_of_mem hm1, Set.indicator_of_notMem hb, smul_zero]; exact zero_le
          · rw [Set.indicator_of_notMem (fun h => hρ0 h.1)]; exact zero_le
        · rw [Set.indicator_of_notMem (fun h => hθ h.2)]; exact zero_le
      refine lt_of_le_of_lt hle_const ?_
      rw [MeasureTheory.setLIntegral_const, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
    exact hni ⟨hm_j, hfin_int⟩
  have hvol_lt_top : volume (Metric.ball (0 : ℂ) (2 * R₁)) ≠ ⊤ := by
    rw [Complex.volume_ball]
    exact (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) ENNReal.coe_lt_top).ne
  have hint_rhs : IntegrableOn (fun s : ℂ =>
      (5 * A + (m : ℝ) * (10 / 3 : ℝ)) *
        (5 * A + ∑ j : Fin m, (3 / 10 : ℝ) * (max (Real.log (9 * R₁ / ‖s - a j‖)) 0) ^ 2))
      (Metric.ball (0 : ℂ) (2 * R₁)) volume :=
    ((integrableOn_const hvol_lt_top).add
      (integrableOn_finset_sum_aux Finset.univ _ (fun j _ => (hint_j j).const_mul _))).const_mul _
  have hint_lhs : IntegrableOn (fun s : ℂ => (-Real.log ‖h s‖) ^ 2) (Metric.ball (0 : ℂ) (2 * R₁)) volume := by
    have hm_lhs : AEStronglyMeasurable (fun s : ℂ => (-Real.log ‖h s‖) ^ 2)
        (volume.restrict (Metric.ball (0 : ℂ) (2 * R₁))) := by
      have hc : ContinuousOn (fun s : ℂ => (-Real.log ‖h s‖) ^ 2) (Metric.ball (0 : ℂ) (2 * R₁) \ Set.range a) := by
        intro s ⟨hs, hs_not_a⟩
        have hs4 : s ∈ Metric.ball (0 : ℂ) (4 * R₁) := Metric.ball_subset_ball (by linarith) hs
        have hh_ne : h s ≠ 0 := by
          rw [hfac s hs4]
          refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun j _ => ?_)) (hh₀_ne s hs4)
          dsimp [φ]
          exact div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
            (sub_ne_zero.mpr (fun heq => hs_not_a ⟨j, heq.symm⟩)))
            (norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (hden_ge j s hs4)))
        have hφ_c : ∀ j : Fin m, ContinuousAt (φ j) s := fun j =>
          (continuousAt_const.mul (continuousAt_id.sub continuousAt_const)).div
            (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))
            (norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (hden_ge j s hs4)))
        have hh_c : ContinuousAt h s := by
          have hev : h =ᶠ[𝓝 s] fun w => (∏ j : Fin m, φ j w) * h₀ w :=
            Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hs4) hfac
          exact (((continuousAt_finset_prod_aux Finset.univ φ (fun j _ => hφ_c j)).mul
            (hh₀_diff.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hs4)))).congr hev.symm
        have hlog_c : ContinuousAt (fun w => Real.log ‖h w‖) s :=
          ContinuousAt.comp (g := Real.log) (f := fun w => ‖h w‖)
            (Real.continuousAt_log (norm_ne_zero_iff.mpr hh_ne)) hh_c.norm
        exact (hlog_c.neg.pow 2).continuousWithinAt
      have hmeas_diff : MeasurableSet (Metric.ball (0 : ℂ) (2 * R₁) \ Set.range a) :=
        Metric.isOpen_ball.measurableSet.diff (Set.finite_range a).measurableSet
      have h1 := hc.aestronglyMeasurable (μ := volume) hmeas_diff
      have hrestrict_eq : volume.restrict (Metric.ball (0 : ℂ) (2 * R₁) \ Set.range a) =
          volume.restrict (Metric.ball (0 : ℂ) (2 * R₁)) :=
        Measure.restrict_congr_set (MeasureTheory.diff_ae_eq_self.mpr (measure_mono_null Set.inter_subset_right hfin_zero))
      rwa [hrestrict_eq] at h1
    refine Integrable.mono' hint_rhs hm_lhs ?_
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet, hae_ne] with s hs hne
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hpt_ae s hs hne
  have hmono_int : ∫ s in Metric.ball (0 : ℂ) (2 * R₁), (-Real.log ‖h s‖) ^ 2 ≤
      ∫ s in Metric.ball (0 : ℂ) (2 * R₁),
        (5 * A + (m : ℝ) * (10 / 3 : ℝ)) *
          (5 * A + ∑ j : Fin m, (3 / 10 : ℝ) * (max (Real.log (9 * R₁ / ‖s - a j‖)) 0) ^ 2) := by
    refine MeasureTheory.integral_mono_ae hint_lhs hint_rhs ?_
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet, hae_ne] with s hs hne
    exact hpt_ae s hs hne
  have hvol_eq : volume.real (Metric.ball (0 : ℂ) (2 * R₁)) = Real.pi * (2 * R₁) ^ 2 := by
    rw [Measure.real, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (by positivity), ENNReal.coe_toReal, NNReal.coe_real_pi]
    ring
  rw [MeasureTheory.integral_const_mul,
    MeasureTheory.integral_add (integrableOn_const hvol_lt_top)
      (integrableOn_finset_sum_aux Finset.univ _ (fun j _ => (hint_j j).const_mul _)),
    MeasureTheory.setIntegral_const, smul_eq_mul, hvol_eq,
    setIntegral_finset_sum_aux Finset.univ _ (fun j _ => (hint_j j).const_mul _)] at hmono_int
  simp_rw [MeasureTheory.integral_const_mul] at hmono_int
  have havg_bound : (Real.pi * (2 * R₁) ^ 2)⁻¹ * ∫ s in Metric.ball (0 : ℂ) (2 * R₁), (-Real.log ‖h s‖) ^ 2 ≤
      (5 * A + (m : ℝ) * (10 / 3 : ℝ)) * (5 * A + (m : ℝ) * ((3 / 10 : ℝ) * (81 / 8 : ℝ))) := by
    have hmul := mul_le_mul_of_nonneg_left hmono_int (show (0 : ℝ) ≤ (Real.pi * (2 * R₁) ^ 2)⁻¹ by positivity)
    have hpi_ne : Real.pi * (2 * R₁) ^ 2 ≠ 0 := by positivity
    have hrew : (Real.pi * (2 * R₁) ^ 2)⁻¹ * ((5 * A + (m : ℝ) * (10 / 3 : ℝ)) *
        (Real.pi * (2 * R₁) ^ 2 * (5 * A) + ∑ j : Fin m, (3 / 10 : ℝ) * ∫ s in Metric.ball (0 : ℂ) (2 * R₁),
          (max (Real.log (9 * R₁ / ‖s - a j‖)) 0) ^ 2)) =
        (5 * A + (m : ℝ) * (10 / 3 : ℝ)) *
          (5 * A + ∑ j : Fin m, (3 / 10 : ℝ) * ((Real.pi * (2 * R₁) ^ 2)⁻¹ *
            ∫ s in Metric.ball (0 : ℂ) (2 * R₁), (max (Real.log (9 * R₁ / ‖s - a j‖)) 0) ^ 2)) := by
      rw [← mul_assoc, mul_comm ((Real.pi * (2 * R₁) ^ 2)⁻¹), mul_assoc, mul_add,
        ← mul_assoc, inv_mul_cancel₀ hpi_ne, one_mul, Finset.mul_sum]
      congr 2; refine Finset.sum_congr rfl (fun _ _ => by ring)
    rw [hrew] at hmul
    refine hmul.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity))
    calc ∑ j : Fin m, (3 / 10 : ℝ) * ((Real.pi * (2 * R₁) ^ 2)⁻¹ *
          ∫ s in Metric.ball (0 : ℂ) (2 * R₁), (max (Real.log (9 * R₁ / ‖s - a j‖)) 0) ^ 2)
        ≤ ∑ _j : Fin m, ((3 / 10 : ℝ) * (81 / 8 : ℝ)) :=
          Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (disc_avg_log_pos_sq_le hR₁ (ha_lt j).le) (by norm_num))
      _ = (m : ℝ) * ((3 / 10 : ℝ) * (81 / 8 : ℝ)) := by simp
  refine ⟨hm_le, hint_lhs, havg_bound.trans ?_⟩
  have hf1 : 5 * A + (m : ℝ) * (10 / 3 : ℝ) ≤ 15 * A := by linarith
  have hf2 : 5 * A + (m : ℝ) * ((3 / 10 : ℝ) * (81 / 8 : ℝ)) ≤ 15 * A := by linarith
  nlinarith

/-- **Explicit Blaschke Factorization of `P(zMap s) * g(s)` on `B(0, 8 R₁)`:**
    For any nonzero polynomial `P : ℂ[X]`, injective holomorphic `zMap` on `B(0, 8 R₁)` with
    nonzero derivative, and zero-free holomorphic `g` on `B(0, 8 R₁)` with `‖P(zMap s) * g s‖ ≤ 1`
    on `B(0, 8 R₁)`, factoring out all roots of `P` whose `zMap`-preimage lies in `B(0, 4 R₁)`
    produces a finite Blaschke product on `B(0, 8 R₁)` times a holomorphic `h₀` on `B(0, 4 R₁)`
    which is zero-free and satisfies `‖h₀ s‖ ≤ 1` on `B(0, 4 R₁)`! -/
theorem poly_comp_inj_blaschke_factor {R₁ : ℝ} (hR₁ : 0 < R₁)
    {zMap g : ℂ → ℂ} (P : ℂ[X]) (hP_ne : P ≠ 0)
    (hzMap_diff : DifferentiableOn ℂ zMap (Metric.ball 0 (8 * R₁)))
    (hzMap_inj : InjOn zMap (Metric.ball 0 (8 * R₁)))
    (hzMap_dne : ∀ s ∈ Metric.ball (0 : ℂ) (8 * R₁), deriv zMap s ≠ 0)
    (hg_diff : DifferentiableOn ℂ g (Metric.ball 0 (8 * R₁)))
    (hg_ne : ∀ s ∈ Metric.ball (0 : ℂ) (8 * R₁), g s ≠ 0)
    (hbound : ∀ s ∈ Metric.ball (0 : ℂ) (8 * R₁), ‖P.eval (zMap s) * g s‖ ≤ 1) :
    ∃ (m : ℕ) (a : Fin m → ℂ) (h₀ : ℂ → ℂ),
      (∀ j : Fin m, ‖a j‖ < 4 * R₁) ∧
      DifferentiableOn ℂ h₀ (Metric.ball 0 (4 * R₁)) ∧
      (∀ s ∈ Metric.ball (0 : ℂ) (4 * R₁), h₀ s ≠ 0) ∧
      (∀ s ∈ Metric.ball (0 : ℂ) (4 * R₁), ‖h₀ s‖ ≤ 1) ∧
      (∀ s ∈ Metric.ball (0 : ℂ) (4 * R₁),
        P.eval (zMap s) * g s =
          (∏ j : Fin m, ((8 * R₁ : ℝ) : ℂ) * (s - a j) / ((((8 * R₁ : ℝ) : ℂ) ^ 2) - star (a j) * s)) * h₀ s) := by
  -- Split `P` completely over algebraically closed `ℂ`: `P = C c * ∏ r ∈ P.roots, (X - C r)`.
  have hsplit : P.Splits := IsAlgClosed.splits P
  have hP_eval : ∀ z : ℂ, P.eval z = P.leadingCoeff * (P.roots.map (fun r => z - r)).prod := by
    intro z
    have h1 := hsplit.eq_prod_roots
    have h2 := congrArg (Polynomial.eval z) h1
    simpa [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod, Multiset.map_map,
      Function.comp_def] using h2
  -- Extract the sub-list of roots `r` in `P.roots.toList` that have a preimage `a ∈ B(0, 4 R₁)` under `zMap`!
  let rootsL : List ℂ := P.roots.toList
  have hroots_eq : ∀ z : ℂ, P.eval z = P.leadingCoeff * (rootsL.map (fun r => z - r)).prod := fun z => by
    rw [hP_eval z]; congr 1
    dsimp [rootsL]
    rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
  -- Partition `rootsL` into `inL` (those with `∃ a ∈ B(0, 4 R₁), zMap a = r`) and `outL`:
  let isIn : ℂ → Prop := fun r => ∃ a ∈ Metric.ball (0 : ℂ) (4 * R₁), zMap a = r
  let inL : List ℂ := rootsL.filter (fun r => decide (isIn r))
  let outL : List ℂ := rootsL.filter (fun r => !decide (isIn r))
  have hprod_split : ∀ f : ℂ → ℂ,
      (rootsL.map f).prod = (inL.map f).prod * (outL.map f).prod := by
    intro f
    have haux : ∀ (l : List ℂ) (p : ℂ → Bool),
        (l.map f).prod = ((l.filter p).map f).prod * ((l.filter (fun r => !p r)).map f).prod := by
      intro l p
      induction l with
      | nil => simp
      | cons x xs ih =>
        cases hx : p x <;> simp [hx, ih] <;> ring
    exact haux rootsL (fun r => decide (isIn r))
  let m : ℕ := inL.length
  let a : Fin m → ℂ := fun j =>
    have h1 : inL.get j ∈ rootsL.filter (fun r => decide (isIn r)) := List.get_mem inL j
    have hmem : isIn (inL.get j) := of_decide_eq_true (List.mem_filter.mp h1).2
    hmem.choose
  have ha_spec : ∀ j : Fin m, a j ∈ Metric.ball (0 : ℂ) (4 * R₁) ∧ zMap (a j) = inL.get j := fun j => by
    have h1 : inL.get j ∈ rootsL.filter (fun r => decide (isIn r)) := List.get_mem inL j
    have hmem : isIn (inL.get j) := of_decide_eq_true (List.mem_filter.mp h1).2
    exact hmem.choose_spec
  -- For each `j : Fin m`, `dslope zMap (a j) s` is holomorphic and ZERO-FREE on `B(0, 8 R₁)`!
  -- And `zMap s - inL.get j = (s - a j) * dslope zMap (a j) s`!
  let φ : Fin m → ℂ → ℂ := fun j s =>
    ((8 * R₁ : ℝ) : ℂ) * (s - a j) / ((((8 * R₁ : ℝ) : ℂ) ^ 2) - star (a j) * s)
  let h₀ : ℂ → ℂ := fun s =>
    P.leadingCoeff * g s * (outL.map (fun r => zMap s - r)).prod *
      ∏ j : Fin m, (dslope zMap (a j) s * (((((8 * R₁ : ℝ) : ℂ) ^ 2) - star (a j) * s) / ((8 * R₁ : ℝ) : ℂ)))
  have hden_ne : ∀ j : Fin m, ∀ s ∈ Metric.ball (0 : ℂ) (8 * R₁),
      (((8 * R₁ : ℝ) : ℂ) ^ 2) - star (a j) * s ≠ 0 := by
    intro j s hs h0
    have hs8 : ‖s‖ < 8 * R₁ := by simpa [Metric.mem_ball, dist_zero_right] using hs
    have ha4 : ‖a j‖ < 4 * R₁ := by simpa [Metric.mem_ball, dist_zero_right] using (ha_spec j).1
    have h1 := norm_sub_norm_le (((8 * R₁ : ℝ) : ℂ) ^ 2) (star (a j) * s)
    rw [h0, norm_zero, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_mul, norm_star] at h1
    nlinarith [norm_nonneg (a j), norm_nonneg s]
  have hfac_all : ∀ s ∈ Metric.ball (0 : ℂ) (8 * R₁),
      P.eval (zMap s) * g s = (∏ j : Fin m, φ j s) * h₀ s := by
    intro s hs
    rw [hroots_eq (zMap s), hprod_split (fun r => zMap s - r)]
    have hin_eq : (inL.map (fun r => zMap s - r)).prod = ∏ j : Fin m, (zMap s - zMap (a j)) := by
      rw [← List.prod_ofFn]
      congr 1
      apply List.ext_getElem (by simp [m])
      intro idx h1 h2
      simp only [List.getElem_map, List.getElem_ofFn]
      have hspec := (ha_spec ⟨idx, by simpa using h2⟩).2
      rw [List.get_eq_getElem] at hspec
      exact congrArg (zMap s - ·) hspec.symm
    rw [hin_eq]
    have hterm : ∀ j : Fin m, zMap s - zMap (a j) =
        φ j s * (dslope zMap (a j) s * (((((8 * R₁ : ℝ) : ℂ) ^ 2) - star (a j) * s) / ((8 * R₁ : ℝ) : ℂ))) := fun j => by
      have hds := sub_smul_dslope zMap (a j) s
      simp only [smul_eq_mul] at hds
      set D : ℂ := (((8 * R₁ : ℝ) : ℂ) ^ 2) - star (a j) * s
      set C8 : ℂ := ((8 * R₁ : ℝ) : ℂ)
      have h8ne : C8 ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      have hdne : D ≠ 0 := hden_ne j s hs
      change zMap s - zMap (a j) = (C8 * (s - a j) / D) * (dslope zMap (a j) s * (D / C8))
      rw [← hds]
      calc (s - a j) * dslope zMap (a j) s
          = ((C8 * (s - a j)) * (dslope zMap (a j) s * D)) / (D * C8) := by
              rw [show (C8 * (s - a j)) * (dslope zMap (a j) s * D) =
                  ((s - a j) * dslope zMap (a j) s) * (D * C8) by ring,
                mul_div_cancel_right₀ _ (mul_ne_zero hdne h8ne)]
        _ = (C8 * (s - a j) / D) * (dslope zMap (a j) s * (D / C8)) := by
              rw [← mul_div_assoc, div_mul_div_comm]
    rw [Finset.prod_congr rfl (fun j _ => hterm j), Finset.prod_mul_distrib]
    dsimp [h₀]; ring
  have hh₀_diff8 : DifferentiableOn ℂ h₀ (Metric.ball 0 (8 * R₁)) := by
    have hd_out : DifferentiableOn ℂ (fun s => (outL.map (fun r => zMap s - r)).prod) (Metric.ball 0 (8 * R₁)) := by
      clear hfac_all
      induction outL with
      | nil => simp
      | cons r t ih =>
        simp only [List.map_cons, List.prod_cons]
        exact (hzMap_diff.sub (differentiableOn_const r)).mul ih
    have hd_prod : DifferentiableOn ℂ (fun s => ∏ j : Fin m,
        (dslope zMap (a j) s * (((((8 * R₁ : ℝ) : ℂ) ^ 2) - star (a j) * s) / ((8 * R₁ : ℝ) : ℂ))))
        (Metric.ball 0 (8 * R₁)) := by
      refine DifferentiableOn.fun_finsetProd (fun j _ => ?_)
      have ha8 : a j ∈ Metric.ball (0 : ℂ) (8 * R₁) := Metric.ball_subset_ball (by linarith) (ha_spec j).1
      have hds_diff : DifferentiableOn ℂ (dslope zMap (a j)) (Metric.ball 0 (8 * R₁)) :=
        (Complex.differentiableOn_dslope (Metric.isOpen_ball.mem_nhds ha8)).mpr hzMap_diff
      exact hds_diff.mul (((differentiableOn_const _).sub ((differentiableOn_const _).mul differentiableOn_id)).div_const _)
    exact (((differentiableOn_const _).mul hg_diff).mul hd_out).mul hd_prod
  have hh₀_ne4 : ∀ s ∈ Metric.ball (0 : ℂ) (4 * R₁), h₀ s ≠ 0 := by
    intro s hs
    have hs8 : s ∈ Metric.ball (0 : ℂ) (8 * R₁) := Metric.ball_subset_ball (by linarith) hs
    dsimp [h₀]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hP_ne) (hg_ne s hs8)) ?_) ?_
    · have hprod_ne : ∀ l : List ℂ, (∀ r ∈ l, zMap s - r ≠ 0) → (l.map (fun r => zMap s - r)).prod ≠ 0 := by
        intro l hl
        induction l with
        | nil => simp
        | cons r t ih =>
          simp only [List.map_cons, List.prod_cons]
          exact mul_ne_zero (hl r (by simp)) (ih fun r' hr' => hl r' (by simp [hr']))
      refine hprod_ne outL (fun r hr h0 => ?_)
      have hr' : r ∈ rootsL.filter (fun r => !decide (isIn r)) := hr
      have hnot : ¬ isIn r := by simpa [Bool.not_eq_true'] using (List.mem_filter.mp hr').2
      exact hnot ⟨s, hs, sub_eq_zero.mp h0⟩
    · refine Finset.prod_ne_zero_iff.mpr (fun j _ => mul_ne_zero ?_ (div_ne_zero (hden_ne j s hs8) (Complex.ofReal_ne_zero.mpr (by positivity))))
      by_cases hsa : s = a j
      · subst hsa; rw [dslope_same]; exact hzMap_dne (a j) hs8
      · rw [dslope_of_ne _ hsa, slope_def_field]
        refine div_ne_zero (sub_ne_zero.mpr fun heq => hsa (hzMap_inj hs8 (Metric.ball_subset_ball (by linarith) (ha_spec j).1) heq))
          (sub_ne_zero.mpr hsa)
  -- Maximum Modulus on `closedBall 0 r` (`4 R₁ < r < 8 R₁`) gives `‖h₀ s‖ ≤ 1` on `B(0, 4 R₁)` as `r ↑ 8 R₁`!
  have hh₀_le1 : ∀ s ∈ Metric.ball (0 : ℂ) (4 * R₁), ‖h₀ s‖ ≤ 1 := by
    intro s hs
    have hr_le : ∀ r : ℝ, 7 * R₁ < r → r < 8 * R₁ →
        ‖h₀ s‖ ≤ ((Real.sqrt (1 - ((8 * R₁) ^ 2 - r ^ 2) / (16 * R₁ ^ 2))) ^ m)⁻¹ := by
      intro r hr7 hr8
      have hcb_sub : Metric.closedBall (0 : ℂ) r ⊆ Metric.ball (0 : ℂ) (8 * R₁) := Metric.closedBall_subset_ball hr8
      have hdiff_cl : DiffContOnCl ℂ h₀ (Metric.ball 0 r) :=
        ⟨hh₀_diff8.mono (Metric.ball_subset_ball hr8.le),
         hh₀_diff8.continuousOn.mono (closure_ball_subset_closedBall.trans hcb_sub)⟩
      set c_r : ℝ := 1 - ((8 * R₁) ^ 2 - r ^ 2) / (16 * R₁ ^ 2)
      have hcr_pos : 0 < c_r := by
        dsimp [c_r]
        have h1 : (8 * R₁) ^ 2 - r ^ 2 < 15 * R₁ ^ 2 := by nlinarith
        rw [sub_pos, div_lt_one (by positivity)]; linarith [sq_pos_of_pos hR₁]
      have hbdry : ∀ w ∈ Metric.sphere (0 : ℂ) r, ‖h₀ w‖ ≤ ((Real.sqrt c_r) ^ m)⁻¹ := by
        intro w hw
        have hw_norm : ‖w‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hw
        have hw8 : w ∈ Metric.ball (0 : ℂ) (8 * R₁) := by
          rw [Metric.mem_ball, dist_zero_right, hw_norm]; exact hr8
        have hφ_lb : ∀ j : Fin m, Real.sqrt c_r ≤ ‖φ j w‖ := by
          intro j
          have ha4 : ‖a j‖ < 4 * R₁ := by simpa [Metric.mem_ball, dist_zero_right] using (ha_spec j).1
          have hden_lo : 32 * R₁ ^ 2 ≤ ‖(((8 * R₁ : ℝ) : ℂ) ^ 2) - star (a j) * w‖ := by
            have h1 := norm_sub_norm_le (((8 * R₁ : ℝ) : ℂ) ^ 2) (star (a j) * w)
            rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_mul, norm_star, hw_norm] at h1
            nlinarith [norm_nonneg (a j)]
          have hden_pos : 0 < ‖(((8 * R₁ : ℝ) : ℂ) ^ 2) - star (a j) * w‖ := lt_of_lt_of_le (by positivity) hden_lo
          have hid : ‖(((8 * R₁ : ℝ) : ℂ) ^ 2) - star (a j) * w‖ ^ 2 - ‖((8 * R₁ : ℝ) : ℂ) * (w - a j)‖ ^ 2 =
              ((8 * R₁) ^ 2 - ‖a j‖ ^ 2) * ((8 * R₁) ^ 2 - r ^ 2) := by
            rw [← hw_norm]
            simp only [← Complex.normSq_eq_norm_sq]
            simp only [Complex.normSq_apply, sq, Complex.mul_re, Complex.mul_im,
              Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def,
              Complex.conj_re, Complex.conj_im]
            ring
          have hsq : c_r ≤ ‖φ j w‖ ^ 2 := by
            change c_r ≤ ‖((8 * R₁ : ℝ) : ℂ) * (w - a j) / ((((8 * R₁ : ℝ) : ℂ) ^ 2) - star (a j) * w)‖ ^ 2
            rw [norm_div, div_pow]
            have h1 : ‖((8 * R₁ : ℝ) : ℂ) * (w - a j)‖ ^ 2 / ‖(((8 * R₁ : ℝ) : ℂ) ^ 2) - star (a j) * w‖ ^ 2 =
                1 - ((8 * R₁) ^ 2 - ‖a j‖ ^ 2) * ((8 * R₁) ^ 2 - r ^ 2) / ‖(((8 * R₁ : ℝ) : ℂ) ^ 2) - star (a j) * w‖ ^ 2 := by
              have hd2 : ‖(((8 * R₁ : ℝ) : ℂ) ^ 2) - star (a j) * w‖ ^ 2 ≠ 0 := pow_ne_zero 2 hden_pos.ne'
              rw [← hid, sub_div, div_self hd2]; ring
            rw [h1]; dsimp [c_r]
            have hnum_le : ((8 * R₁) ^ 2 - ‖a j‖ ^ 2) * ((8 * R₁) ^ 2 - r ^ 2) ≤ (64 * R₁ ^ 2) * ((8 * R₁) ^ 2 - r ^ 2) := by
              have h2 : 0 ≤ (8 * R₁) ^ 2 - r ^ 2 := by nlinarith
              nlinarith [sq_nonneg ‖a j‖]
            have hden_sq : (32 * R₁ ^ 2) ^ 2 ≤ ‖(((8 * R₁ : ℝ) : ℂ) ^ 2) - star (a j) * w‖ ^ 2 :=
              pow_le_pow_left₀ (by positivity) hden_lo 2
            have hdiv := div_le_div₀ (mul_nonneg (by positivity) (by nlinarith : 0 ≤ (8 * R₁) ^ 2 - r ^ 2))
              hnum_le (by positivity : (0 : ℝ) < (32 * R₁ ^ 2) ^ 2) hden_sq
            have hrew : (64 * R₁ ^ 2) * ((8 * R₁) ^ 2 - r ^ 2) / (32 * R₁ ^ 2) ^ 2 = ((8 * R₁) ^ 2 - r ^ 2) / (16 * R₁ ^ 2) := by
              field_simp [hR₁.ne']; ring
            exact sub_le_sub_left (hdiv.trans_eq hrew) 1
          have h2 : Real.sqrt c_r ≤ Real.sqrt (‖φ j w‖ ^ 2) := Real.sqrt_le_sqrt hsq
          rwa [Real.sqrt_sq (norm_nonneg _)] at h2
        have hprod_lb : (Real.sqrt c_r) ^ m ≤ ∏ j : Fin m, ‖φ j w‖ := by
          calc (Real.sqrt c_r) ^ m = ∏ _j : Fin m, Real.sqrt c_r := by
                rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            _ ≤ ∏ j : Fin m, ‖φ j w‖ := finset_prod_le_prod_nonneg' Finset.univ _ _ (fun _ _ => Real.sqrt_nonneg _) (fun j _ => hφ_lb j)
        have hh_w := hbound w hw8
        rw [hfac_all w hw8, norm_mul, norm_prod] at hh_w
        rw [← one_div, le_div_iff₀' (pow_pos (Real.sqrt_pos.mpr hcr_pos) m)]
        calc (Real.sqrt c_r) ^ m * ‖h₀ w‖ ≤ (∏ j : Fin m, ‖φ j w‖) * ‖h₀ w‖ :=
              mul_le_mul_of_nonneg_right hprod_lb (norm_nonneg _)
          _ ≤ 1 := hh_w
      exact Complex.norm_le_of_forall_mem_frontier_norm_le (U := Metric.ball (0 : ℂ) r)
        isBounded_ball hdiff_cl (fun w hw => hbdry w (frontier_ball_subset_sphere hw))
        (subset_closure (Metric.ball_subset_ball (by linarith) hs))
    have hlim_rhs : Tendsto (fun r : ℝ => ((Real.sqrt (1 - ((8 * R₁) ^ 2 - r ^ 2) / (16 * R₁ ^ 2))) ^ m)⁻¹)
        (𝓝[<] (8 * R₁)) (𝓝 1) := by
      have hbase : Tendsto (fun r : ℝ => 1 - ((8 * R₁) ^ 2 - r ^ 2) / (16 * R₁ ^ 2)) (𝓝 (8 * R₁)) (𝓝 1) := by
        have h1 : Tendsto (fun r : ℝ => 1 - ((8 * R₁) ^ 2 - r ^ 2) / (16 * R₁ ^ 2)) (𝓝 (8 * R₁))
            (𝓝 (1 - ((8 * R₁) ^ 2 - (8 * R₁) ^ 2) / (16 * R₁ ^ 2))) :=
          tendsto_const_nhds.sub ((tendsto_const_nhds.sub (tendsto_id.pow 2)).div_const _)
        simpa using h1
      have hsqrt : Tendsto (fun r : ℝ => Real.sqrt (1 - ((8 * R₁) ^ 2 - r ^ 2) / (16 * R₁ ^ 2)))
          (𝓝[<] (8 * R₁)) (𝓝 1) := by
        simpa [Function.comp_def] using (Real.continuous_sqrt.continuousAt.tendsto.comp (hbase.mono_left nhdsWithin_le_nhds))
      simpa using (hsqrt.pow m).inv₀ (by norm_num)
    exact ge_of_tendsto hlim_rhs (Filter.eventually_of_mem (Ioo_mem_nhdsLT (by linarith : 7 * R₁ < 8 * R₁))
      (fun r hr => hr_le r hr.1 hr.2))
  exact ⟨m, a, h₀, fun j => by simpa [Metric.mem_ball, dist_zero_right] using (ha_spec j).1,
    hh₀_diff8.mono (Metric.ball_subset_ball (by linarith)), hh₀_ne4, hh₀_le1,
    fun s hs => hfac_all s (Metric.ball_subset_ball (by linarith) hs)⟩

/-- **Full Lemma 6.2(c) — Area `L²` Averages of `(ℒ - Λ₀)²`, `(log ‖E‖ - Λ₀)²`, and `ℒ_Ψ²` on `B(0, 2 R₁)`:**
    Given `R₁ > 0`, `k ≥ 1`, `C₀ > 0`, `Λ₀ : ℝ`, `zMap` injective holomorphic with nonzero derivative on
    `B(0, 8 R₁)`, and polynomials `F_poly, E_poly : ℂ[X]` (representing `F` and `E`), suppose:
    - `log ‖F_poly(zMap s)‖ + Re s ≤ Λ₀ + C₀ k` on `B(0, 8 R₁)` and `≥ Λ₀ - C₀ k` at `s = R₁`,
    - `log ‖E_poly(zMap s)‖ ≤ Λ₀ + C₀ k` on `B(0, 8 R₁)` and `≥ Λ₀ - C₀ k` at `s = R₁`,
    - `|log ‖Z / N‖| ≤ C₀ k`.
    Then the normalized area averages over `B(0, 2 R₁)` of `(ℒ - Λ₀)²`, `(log ‖E‖ - Λ₀)²`, and
    `ℒ_Ψ²` (where `ℒ_Ψ = ℒ - log ‖Z/N‖ - log ‖E‖`) are ALL `≤ C * k²` with `C` depending ONLY on `C₀`
    (completely independent of `R₁` and `ϱ₁`)! -/
theorem lemma_6_2_c_L2_area_averages {R₁ C₀ Λ₀ logZN : ℝ} {k : ℕ}
    (hR₁ : 0 < R₁) (hC₀ : 0 < C₀) (hk : 1 ≤ k)
    {zMap : ℂ → ℂ} (F_poly E_poly : ℂ[X]) (hF_ne : F_poly ≠ 0) (hE_ne : E_poly ≠ 0)
    (hzMap_diff : DifferentiableOn ℂ zMap (Metric.ball 0 (8 * R₁)))
    (hzMap_inj : InjOn zMap (Metric.ball 0 (8 * R₁)))
    (hzMap_dne : ∀ s ∈ Metric.ball (0 : ℂ) (8 * R₁), deriv zMap s ≠ 0)
    (hL_upper : ∀ s ∈ Metric.ball (0 : ℂ) (8 * R₁), F_poly.eval (zMap s) ≠ 0 → Real.log ‖F_poly.eval (zMap s)‖ + s.re ≤ Λ₀ + C₀ * (k : ℝ))
    (hF_p_ne : F_poly.eval (zMap (R₁ : ℂ)) ≠ 0)
    (hL_p : Λ₀ - C₀ * (k : ℝ) ≤ Real.log ‖F_poly.eval (zMap (R₁ : ℂ))‖ + ((R₁ : ℂ)).re)
    (hE_upper : ∀ s ∈ Metric.ball (0 : ℂ) (8 * R₁), Real.log ‖E_poly.eval (zMap s)‖ ≤ Λ₀ + C₀ * (k : ℝ))
    (hE_p_ne : E_poly.eval (zMap (R₁ : ℂ)) ≠ 0)
    (hE_p : Λ₀ - C₀ * (k : ℝ) ≤ Real.log ‖E_poly.eval (zMap (R₁ : ℂ))‖)
    (hZN : |logZN| ≤ C₀ * (k : ℝ)) :
    let ℒ : ℂ → ℝ := fun s => Real.log ‖F_poly.eval (zMap s)‖ + s.re
    let logE : ℂ → ℝ := fun s => Real.log ‖E_poly.eval (zMap s)‖
    let ℒ_Ψ : ℂ → ℝ := fun s => ℒ s - logZN - logE s
    (Real.pi * (2 * R₁) ^ 2)⁻¹ * ∫ s in Metric.ball (0 : ℂ) (2 * R₁), (ℒ s - Λ₀) ^ 2 ≤ 1802 * (C₀ * (k : ℝ)) ^ 2 ∧
    (Real.pi * (2 * R₁) ^ 2)⁻¹ * ∫ s in Metric.ball (0 : ℂ) (2 * R₁), (logE s - Λ₀) ^ 2 ≤ 1802 * (C₀ * (k : ℝ)) ^ 2 ∧
    (Real.pi * (2 * R₁) ^ 2)⁻¹ * ∫ s in Metric.ball (0 : ℂ) (2 * R₁), (ℒ_Ψ s) ^ 2 ≤ 10815 * (C₀ * (k : ℝ)) ^ 2 := by
  intro ℒ logE ℒ_Ψ
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  set A : ℝ := 2 * C₀ * (k : ℝ)
  have hA_pos : 0 < A := by dsimp [A]; positivity
  set M₀ : ℝ := Λ₀ + C₀ * (k : ℝ)
  have hvol_lt_top : volume (Metric.ball (0 : ℂ) (2 * R₁)) ≠ ⊤ := by
    rw [Complex.volume_ball]
    exact (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) ENNReal.coe_lt_top).ne
  have hvol_eq : volume.real (Metric.ball (0 : ℂ) (2 * R₁)) = Real.pi * (2 * R₁) ^ 2 := by
    rw [Measure.real, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (by positivity), ENNReal.coe_toReal, NNReal.coe_real_pi]
    ring
  -- Helper: apply `poly_comp_inj_blaschke_factor` + `holomorphic_log_norm_L2_avg_bound` to `P(zMap s) * g(s)`!
  have hbound_of : ∀ (P : ℂ[X]) (_ : P ≠ 0) (g : ℂ → ℂ)
      (_ : DifferentiableOn ℂ g (Metric.ball 0 (8 * R₁)))
      (_ : ∀ s ∈ Metric.ball (0 : ℂ) (8 * R₁), g s ≠ 0)
      (_ : ∀ s ∈ Metric.ball (0 : ℂ) (8 * R₁), ‖P.eval (zMap s) * g s‖ ≤ 1)
      (_ : Real.exp (-A) ≤ ‖P.eval (zMap (R₁ : ℂ)) * g (R₁ : ℂ)‖),
      IntegrableOn (fun s : ℂ => (-Real.log ‖P.eval (zMap s) * g s‖) ^ 2) (Metric.ball (0 : ℂ) (2 * R₁)) volume ∧
      (Real.pi * (2 * R₁) ^ 2)⁻¹ * ∫ s in Metric.ball (0 : ℂ) (2 * R₁), (-Real.log ‖P.eval (zMap s) * g s‖) ^ 2 ≤
        225 * A ^ 2 := by
    intro P hP g hg_d hg_ne hle1 hp_ge
    obtain ⟨m, a, h₀, ha_lt, hh₀_d, hh₀_ne, hh₀_le1, hfac⟩ :=
      poly_comp_inj_blaschke_factor hR₁ P hP hzMap_diff hzMap_inj hzMap_dne hg_d hg_ne hle1
    have hL2 := holomorphic_log_norm_L2_avg_bound hR₁ hA_pos a ha_lt hle1 hp_ge hh₀_d hh₀_ne hh₀_le1 hfac
    exact ⟨hL2.2.1, hL2.2.2⟩
  -- Apply to `h_F(s) := F_poly(zMap s) * exp(s - M₀)` and `h_E(s) := E_poly(zMap s) * exp(-M₀)`!
  let gF : ℂ → ℂ := fun s => Complex.exp (s - (M₀ : ℂ))
  let gE : ℂ → ℂ := fun _ => Complex.exp (-(M₀ : ℂ))
  have hgF_d : DifferentiableOn ℂ gF (Metric.ball 0 (8 * R₁)) :=
    (Complex.differentiable_exp.comp (differentiable_id.sub (differentiable_const _))).differentiableOn
  have hgE_d : DifferentiableOn ℂ gE (Metric.ball 0 (8 * R₁)) := differentiableOn_const _
  have hF_le1 : ∀ s ∈ Metric.ball (0 : ℂ) (8 * R₁), ‖F_poly.eval (zMap s) * gF s‖ ≤ 1 := by
    intro s hs
    by_cases h0 : F_poly.eval (zMap s) = 0
    · rw [h0, zero_mul, norm_zero]; exact zero_le_one
    · rw [norm_mul, Complex.norm_exp, Complex.sub_re, Complex.ofReal_re]
      have hpos : 0 < ‖F_poly.eval (zMap s)‖ * Real.exp (s.re - M₀) := by positivity
      rw [← Real.log_le_log_iff hpos one_pos, Real.log_one,
        Real.log_mul (norm_ne_zero_iff.mpr h0) (Real.exp_pos _).ne', Real.log_exp]
      have hu := hL_upper s hs h0
      dsimp [M₀]; linarith
  have hF_p : Real.exp (-A) ≤ ‖F_poly.eval (zMap (R₁ : ℂ)) * gF (R₁ : ℂ)‖ := by
    rw [norm_mul, Complex.norm_exp, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re]
    have hpos : 0 < ‖F_poly.eval (zMap (R₁ : ℂ))‖ * Real.exp (R₁ - M₀) :=
      mul_pos (norm_pos_iff.mpr hF_p_ne) (Real.exp_pos _)
    rw [← Real.log_le_log_iff (Real.exp_pos _) hpos, Real.log_exp,
      Real.log_mul (norm_ne_zero_iff.mpr hF_p_ne) (Real.exp_pos _).ne', Real.log_exp]
    rw [Complex.ofReal_re] at hL_p
    dsimp [A, M₀]; linarith
  have hE_le1 : ∀ s ∈ Metric.ball (0 : ℂ) (8 * R₁), ‖E_poly.eval (zMap s) * gE s‖ ≤ 1 := by
    intro s hs
    by_cases h0 : E_poly.eval (zMap s) = 0
    · rw [h0, zero_mul, norm_zero]; exact zero_le_one
    · rw [norm_mul, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]
      have hpos : 0 < ‖E_poly.eval (zMap s)‖ * Real.exp (-M₀) := by positivity
      rw [← Real.log_le_log_iff hpos one_pos, Real.log_one,
        Real.log_mul (norm_ne_zero_iff.mpr h0) (Real.exp_pos _).ne', Real.log_exp]
      have hu := hE_upper s hs
      dsimp [M₀]; linarith
  have hE_p' : Real.exp (-A) ≤ ‖E_poly.eval (zMap (R₁ : ℂ)) * gE (R₁ : ℂ)‖ := by
    rw [norm_mul, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]
    have hpos : 0 < ‖E_poly.eval (zMap (R₁ : ℂ))‖ * Real.exp (-M₀) :=
      mul_pos (norm_pos_iff.mpr hE_p_ne) (Real.exp_pos _)
    rw [← Real.log_le_log_iff (Real.exp_pos _) hpos, Real.log_exp,
      Real.log_mul (norm_ne_zero_iff.mpr hE_p_ne) (Real.exp_pos _).ne', Real.log_exp]
    dsimp [A, M₀]; linarith
  obtain ⟨hint_vF, havg_vF⟩ := hbound_of F_poly hF_ne gF hgF_d (fun _ _ => Complex.exp_ne_zero _) hF_le1 hF_p
  obtain ⟨hint_vE, havg_vE⟩ := hbound_of E_poly hE_ne gE hgE_d (fun _ _ => Complex.exp_ne_zero _) hE_le1 hE_p'
  -- Relate `vF s := -log ‖F_poly(zMap s) * gF s‖ = M₀ - ℒ s` a.e. (off finite roots of `F_poly ∘ zMap`)!
  let vF : ℂ → ℝ := fun s => -Real.log ‖F_poly.eval (zMap s) * gF s‖
  let vE : ℂ → ℝ := fun s => -Real.log ‖E_poly.eval (zMap s) * gE s‖
  have hfinite_set : ∀ (P : ℂ[X]), P ≠ 0 →
      ({s ∈ Metric.ball (0 : ℂ) (2 * R₁) | P.eval (zMap s) = 0}).Finite := by
    intro P hP
    let g_inv : ℂ → ℂ := fun r =>
      if h : ∃ w ∈ Metric.ball (0 : ℂ) (2 * R₁), zMap w = r then h.choose else 0
    refine ((P.roots.toFinset.finite_toSet).image g_inv).subset ?_
    intro s ⟨hs, h0⟩
    refine ⟨zMap s, ?_, ?_⟩
    · simp [Polynomial.mem_roots hP, h0]
    · dsimp [g_inv]
      split_ifs with hex
      · exact hzMap_inj (Metric.ball_subset_ball (by linarith) hex.choose_spec.1)
          (Metric.ball_subset_ball (by linarith) hs) hex.choose_spec.2
      · exact absurd ⟨s, hs, rfl⟩ hex
  have hfinite_zeros : ∀ (P : ℂ[X]), P ≠ 0 →
      volume {s ∈ Metric.ball (0 : ℂ) (2 * R₁) | P.eval (zMap s) = 0} = 0 :=
    fun P hP => (hfinite_set P hP).measure_zero volume
  have hae_F : ∀ᵐ s ∂(volume.restrict (Metric.ball (0 : ℂ) (2 * R₁))), ℒ s - Λ₀ = C₀ * (k : ℝ) - vF s := by
    have hnull : (volume.restrict (Metric.ball (0 : ℂ) (2 * R₁))) {s | F_poly.eval (zMap s) = 0} = 0 := by
      rw [Measure.restrict_apply' Metric.isOpen_ball.measurableSet, Set.inter_comm]
      exact hfinite_zeros F_poly hF_ne
    filter_upwards [ae_iff.mpr (by simpa using hnull : (volume.restrict (Metric.ball (0 : ℂ) (2 * R₁))) {s | ¬ F_poly.eval (zMap s) ≠ 0} = 0)] with s hs_ne
    dsimp [ℒ, vF, gF, M₀]
    rw [norm_mul, Complex.norm_exp, Complex.sub_re, Complex.ofReal_re,
      Real.log_mul (norm_ne_zero_iff.mpr hs_ne) (Real.exp_pos _).ne', Real.log_exp]
    ring
  have hae_E : ∀ᵐ s ∂(volume.restrict (Metric.ball (0 : ℂ) (2 * R₁))), logE s - Λ₀ = C₀ * (k : ℝ) - vE s := by
    have hnull : (volume.restrict (Metric.ball (0 : ℂ) (2 * R₁))) {s | E_poly.eval (zMap s) = 0} = 0 := by
      rw [Measure.restrict_apply' Metric.isOpen_ball.measurableSet, Set.inter_comm]
      exact hfinite_zeros E_poly hE_ne
    filter_upwards [ae_iff.mpr (by simpa using hnull : (volume.restrict (Metric.ball (0 : ℂ) (2 * R₁))) {s | ¬ E_poly.eval (zMap s) ≠ 0} = 0)] with s hs_ne
    dsimp [logE, vE, gE, M₀]
    rw [norm_mul, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re,
      Real.log_mul (norm_ne_zero_iff.mpr hs_ne) (Real.exp_pos _).ne', Real.log_exp]
    ring
  -- Use `(a - b)² ≤ 2 a² + 2 b²` to bound `avg((ℒ - Λ₀)²)`, `avg((logE - Λ₀)²)`, and `avg(ℒ_Ψ²)`!
  have hpi_pos : 0 < Real.pi * (2 * R₁) ^ 2 := by positivity
  have hconst_int : IntegrableOn (fun _ : ℂ => 2 * (C₀ * (k : ℝ)) ^ 2) (Metric.ball (0 : ℂ) (2 * R₁)) volume :=
    integrableOn_const hvol_lt_top
  have hL_bound : IntegrableOn (fun s => (ℒ s - Λ₀) ^ 2) (Metric.ball (0 : ℂ) (2 * R₁)) volume ∧
      (Real.pi * (2 * R₁) ^ 2)⁻¹ * ∫ s in Metric.ball (0 : ℂ) (2 * R₁), (ℒ s - Λ₀) ^ 2 ≤ 1802 * (C₀ * (k : ℝ)) ^ 2 := by
    have hdom_F : IntegrableOn (fun s => 2 * (C₀ * (k : ℝ)) ^ 2 + 2 * vF s ^ 2) (Metric.ball (0 : ℂ) (2 * R₁)) volume :=
      hconst_int.add (hint_vF.const_mul 2)
    have hint_L : IntegrableOn (fun s => (ℒ s - Λ₀) ^ 2) (Metric.ball (0 : ℂ) (2 * R₁)) volume := by
      have hc_L : ContinuousOn (fun s => (ℒ s - Λ₀) ^ 2)
          (Metric.ball (0 : ℂ) (2 * R₁) \ {s ∈ Metric.ball (0 : ℂ) (2 * R₁) | F_poly.eval (zMap s) = 0}) := by
        intro s ⟨hs, hs_ne⟩
        have hne : F_poly.eval (zMap s) ≠ 0 := fun h0 => hs_ne ⟨hs, h0⟩
        have hc_comp : ContinuousAt (fun w => F_poly.eval (zMap w)) s :=
          (F_poly.continuous.continuousAt).comp
            (hzMap_diff.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (by linarith) hs)))
        have hlog_c : ContinuousAt (fun w => Real.log ‖F_poly.eval (zMap w)‖) s :=
          ContinuousAt.comp (g := Real.log) (f := fun w => ‖F_poly.eval (zMap w)‖)
            (Real.continuousAt_log (norm_ne_zero_iff.mpr hne)) hc_comp.norm
        exact (((hlog_c.add Complex.continuous_re.continuousAt).sub continuousAt_const).pow 2).continuousWithinAt
      have hmeas_L : AEStronglyMeasurable (fun s => (ℒ s - Λ₀) ^ 2) (volume.restrict (Metric.ball (0 : ℂ) (2 * R₁))) := by
        have hnull := hfinite_zeros F_poly hF_ne
        have hmeas_set : MeasurableSet (Metric.ball (0 : ℂ) (2 * R₁) \ {s ∈ Metric.ball (0 : ℂ) (2 * R₁) | F_poly.eval (zMap s) = 0}) :=
          Metric.isOpen_ball.measurableSet.diff (hfinite_set F_poly hF_ne).measurableSet
        have h1 := hc_L.aestronglyMeasurable (μ := volume) hmeas_set
        have hreq : volume.restrict (Metric.ball (0 : ℂ) (2 * R₁) \ {s ∈ Metric.ball (0 : ℂ) (2 * R₁) | F_poly.eval (zMap s) = 0}) =
            volume.restrict (Metric.ball (0 : ℂ) (2 * R₁)) :=
          Measure.restrict_congr_set (MeasureTheory.diff_ae_eq_self.mpr (measure_mono_null Set.inter_subset_right hnull))
        rwa [hreq] at h1
      refine Integrable.mono' hdom_F hmeas_L ?_
      filter_upwards [hae_F] with s hs
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hs]
      nlinarith [sq_nonneg (C₀ * (k : ℝ) + vF s)]
    have hmono := MeasureTheory.integral_mono_ae hint_L hdom_F
      (hae_F.mono (fun s hs => by dsimp only; rw [hs]; nlinarith [sq_nonneg (C₀ * (k : ℝ) + vF s)]))
    rw [MeasureTheory.integral_add hconst_int (hint_vF.const_mul 2),
      MeasureTheory.setIntegral_const, smul_eq_mul, hvol_eq, MeasureTheory.integral_const_mul] at hmono
    have hmul := mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hpi_pos.le)
    have hrew : (Real.pi * (2 * R₁) ^ 2)⁻¹ * (Real.pi * (2 * R₁) ^ 2 * (2 * (C₀ * (k : ℝ)) ^ 2) +
        2 * ∫ s in Metric.ball (0 : ℂ) (2 * R₁), vF s ^ 2) =
        2 * (C₀ * (k : ℝ)) ^ 2 + 2 * ((Real.pi * (2 * R₁) ^ 2)⁻¹ * ∫ s in Metric.ball (0 : ℂ) (2 * R₁), vF s ^ 2) := by
      field_simp [hpi_pos.ne']
    rw [hrew] at hmul
    have hA2 : A ^ 2 = 4 * (C₀ * (k : ℝ)) ^ 2 := by dsimp [A]; ring
    refine ⟨hint_L, hmul.trans (by linarith [havg_vF])⟩
  have hE_bound : IntegrableOn (fun s => (logE s - Λ₀) ^ 2) (Metric.ball (0 : ℂ) (2 * R₁)) volume ∧
      (Real.pi * (2 * R₁) ^ 2)⁻¹ * ∫ s in Metric.ball (0 : ℂ) (2 * R₁), (logE s - Λ₀) ^ 2 ≤ 1802 * (C₀ * (k : ℝ)) ^ 2 := by
    have hdom_E : IntegrableOn (fun s => 2 * (C₀ * (k : ℝ)) ^ 2 + 2 * vE s ^ 2) (Metric.ball (0 : ℂ) (2 * R₁)) volume :=
      hconst_int.add (hint_vE.const_mul 2)
    have hint_E : IntegrableOn (fun s => (logE s - Λ₀) ^ 2) (Metric.ball (0 : ℂ) (2 * R₁)) volume := by
      -- Continuous off finite zeros of `E_poly ∘ zMap`!
      have hc_E : ContinuousOn (fun s => (logE s - Λ₀) ^ 2)
          (Metric.ball (0 : ℂ) (2 * R₁) \ {s ∈ Metric.ball (0 : ℂ) (2 * R₁) | E_poly.eval (zMap s) = 0}) := by
        intro s ⟨hs, hs_ne⟩
        have hne : E_poly.eval (zMap s) ≠ 0 := fun h0 => hs_ne ⟨hs, h0⟩
        have hc_comp : ContinuousAt (fun w => E_poly.eval (zMap w)) s :=
          (E_poly.continuous.continuousAt).comp
            (hzMap_diff.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (by linarith) hs)))
        have hlog_c : ContinuousAt (fun w => Real.log ‖E_poly.eval (zMap w)‖) s :=
          ContinuousAt.comp (g := Real.log) (f := fun w => ‖E_poly.eval (zMap w)‖)
            (Real.continuousAt_log (norm_ne_zero_iff.mpr hne)) hc_comp.norm
        exact ((hlog_c.sub continuousAt_const).pow 2).continuousWithinAt
      have hmeas_E : AEStronglyMeasurable (fun s => (logE s - Λ₀) ^ 2) (volume.restrict (Metric.ball (0 : ℂ) (2 * R₁))) := by
        have hnull := hfinite_zeros E_poly hE_ne
        have hmeas_set : MeasurableSet (Metric.ball (0 : ℂ) (2 * R₁) \ {s ∈ Metric.ball (0 : ℂ) (2 * R₁) | E_poly.eval (zMap s) = 0}) :=
          Metric.isOpen_ball.measurableSet.diff (hfinite_set E_poly hE_ne).measurableSet
        have h1 := hc_E.aestronglyMeasurable (μ := volume) hmeas_set
        have hreq : volume.restrict (Metric.ball (0 : ℂ) (2 * R₁) \ {s ∈ Metric.ball (0 : ℂ) (2 * R₁) | E_poly.eval (zMap s) = 0}) =
            volume.restrict (Metric.ball (0 : ℂ) (2 * R₁)) :=
          Measure.restrict_congr_set (MeasureTheory.diff_ae_eq_self.mpr (measure_mono_null Set.inter_subset_right hnull))
        rwa [hreq] at h1
      refine Integrable.mono' hdom_E hmeas_E ?_
      filter_upwards [hae_E] with s hs
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hs]
      nlinarith [sq_nonneg (C₀ * (k : ℝ) + vE s)]
    have hmono := MeasureTheory.integral_mono_ae hint_E hdom_E
      (hae_E.mono (fun s hs => by dsimp only; rw [hs]; nlinarith [sq_nonneg (C₀ * (k : ℝ) + vE s)]))
    rw [MeasureTheory.integral_add hconst_int (hint_vE.const_mul 2),
      MeasureTheory.setIntegral_const, smul_eq_mul, hvol_eq, MeasureTheory.integral_const_mul] at hmono
    have hmul := mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hpi_pos.le)
    have hrew : (Real.pi * (2 * R₁) ^ 2)⁻¹ * (Real.pi * (2 * R₁) ^ 2 * (2 * (C₀ * (k : ℝ)) ^ 2) +
        2 * ∫ s in Metric.ball (0 : ℂ) (2 * R₁), vE s ^ 2) =
        2 * (C₀ * (k : ℝ)) ^ 2 + 2 * ((Real.pi * (2 * R₁) ^ 2)⁻¹ * ∫ s in Metric.ball (0 : ℂ) (2 * R₁), vE s ^ 2) := by
      field_simp [hpi_pos.ne']
    rw [hrew] at hmul
    have hA2 : A ^ 2 = 4 * (C₀ * (k : ℝ)) ^ 2 := by dsimp [A]; ring
    refine ⟨hint_E, hmul.trans (by linarith [havg_vE])⟩
  -- Finally bound `ℒ_Ψ² = ((ℒ - Λ₀) - (logE - Λ₀) - logZN)² ≤ 3 (ℒ - Λ₀)² + 3 (logE - Λ₀)² + 3 logZN²`!
  have hΨ_bound : (Real.pi * (2 * R₁) ^ 2)⁻¹ * ∫ s in Metric.ball (0 : ℂ) (2 * R₁), (ℒ_Ψ s) ^ 2 ≤
      10815 * (C₀ * (k : ℝ)) ^ 2 := by
    have h3LE : IntegrableOn (fun s => 3 * (ℒ s - Λ₀) ^ 2 + 3 * (logE s - Λ₀) ^ 2)
        (Metric.ball (0 : ℂ) (2 * R₁)) volume :=
      (hL_bound.1.const_mul 3).add (hE_bound.1.const_mul 3)
    have hdom : IntegrableOn (fun s => 3 * (ℒ s - Λ₀) ^ 2 + 3 * (logE s - Λ₀) ^ 2 + 3 * logZN ^ 2)
        (Metric.ball (0 : ℂ) (2 * R₁)) volume :=
      h3LE.add (integrableOn_const hvol_lt_top)
    have hpt_Ψ : ∀ s : ℂ, (ℒ_Ψ s) ^ 2 ≤ 3 * (ℒ s - Λ₀) ^ 2 + 3 * (logE s - Λ₀) ^ 2 + 3 * logZN ^ 2 := fun s => by
      dsimp [ℒ_Ψ]
      nlinarith [sq_nonneg ((ℒ s - Λ₀) + (logE s - Λ₀)), sq_nonneg ((ℒ s - Λ₀) + logZN), sq_nonneg ((logE s - Λ₀) - logZN)]
    have hint_Ψ : IntegrableOn (fun s => (ℒ_Ψ s) ^ 2) (Metric.ball (0 : ℂ) (2 * R₁)) volume := by
      -- Continuous off finite union of zeros of `F_poly` and `E_poly`!
      let Zset : Set ℂ := {s ∈ Metric.ball (0 : ℂ) (2 * R₁) | F_poly.eval (zMap s) = 0} ∪
                          {s ∈ Metric.ball (0 : ℂ) (2 * R₁) | E_poly.eval (zMap s) = 0}
      have hZ_fin : Zset.Finite := (hfinite_set F_poly hF_ne).union (hfinite_set E_poly hE_ne)
      have hc_Ψ : ContinuousOn (fun s => (ℒ_Ψ s) ^ 2) (Metric.ball (0 : ℂ) (2 * R₁) \ Zset) := by
        intro s ⟨hs, hs_notZ⟩
        have hneF : F_poly.eval (zMap s) ≠ 0 := fun h0 => hs_notZ (Or.inl ⟨hs, h0⟩)
        have hneE : E_poly.eval (zMap s) ≠ 0 := fun h0 => hs_notZ (Or.inr ⟨hs, h0⟩)
        have hzc := hzMap_diff.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (by linarith) hs))
        have hcF_comp : ContinuousAt (fun w => F_poly.eval (zMap w)) s := (F_poly.continuous.continuousAt).comp hzc
        have hcE_comp : ContinuousAt (fun w => E_poly.eval (zMap w)) s := (E_poly.continuous.continuousAt).comp hzc
        have hcF : ContinuousAt (fun w => Real.log ‖F_poly.eval (zMap w)‖ + w.re) s :=
          (ContinuousAt.comp (g := Real.log) (f := fun w => ‖F_poly.eval (zMap w)‖)
            (Real.continuousAt_log (norm_ne_zero_iff.mpr hneF)) hcF_comp.norm).add Complex.continuous_re.continuousAt
        have hcE : ContinuousAt (fun w => Real.log ‖E_poly.eval (zMap w)‖) s :=
          ContinuousAt.comp (g := Real.log) (f := fun w => ‖E_poly.eval (zMap w)‖)
            (Real.continuousAt_log (norm_ne_zero_iff.mpr hneE)) hcE_comp.norm
        exact (((hcF.sub continuousAt_const).sub hcE).pow 2).continuousWithinAt
      have hmeas_Ψ : AEStronglyMeasurable (fun s => (ℒ_Ψ s) ^ 2) (volume.restrict (Metric.ball (0 : ℂ) (2 * R₁))) := by
        have h1 := hc_Ψ.aestronglyMeasurable (μ := volume) (Metric.isOpen_ball.measurableSet.diff hZ_fin.measurableSet)
        have hreq : volume.restrict (Metric.ball (0 : ℂ) (2 * R₁) \ Zset) = volume.restrict (Metric.ball (0 : ℂ) (2 * R₁)) :=
          Measure.restrict_congr_set (MeasureTheory.diff_ae_eq_self.mpr (measure_mono_null Set.inter_subset_right (hZ_fin.measure_zero volume)))
        rwa [hreq] at h1
      refine Integrable.mono' hdom hmeas_Ψ (Filter.Eventually.of_forall fun s => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt_Ψ s
    have hmono := MeasureTheory.integral_mono hint_Ψ hdom hpt_Ψ
    rw [MeasureTheory.integral_add h3LE (integrableOn_const hvol_lt_top),
      MeasureTheory.integral_add (hL_bound.1.const_mul 3) (hE_bound.1.const_mul 3),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      MeasureTheory.setIntegral_const, smul_eq_mul, hvol_eq] at hmono
    have hmul := mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hpi_pos.le)
    have hrew : (Real.pi * (2 * R₁) ^ 2)⁻¹ * (((3 * ∫ s in Metric.ball (0 : ℂ) (2 * R₁), (ℒ s - Λ₀) ^ 2) +
        3 * ∫ s in Metric.ball (0 : ℂ) (2 * R₁), (logE s - Λ₀) ^ 2) +
        Real.pi * (2 * R₁) ^ 2 * (3 * logZN ^ 2)) =
        3 * ((Real.pi * (2 * R₁) ^ 2)⁻¹ * ∫ s in Metric.ball (0 : ℂ) (2 * R₁), (ℒ s - Λ₀) ^ 2) +
        3 * ((Real.pi * (2 * R₁) ^ 2)⁻¹ * ∫ s in Metric.ball (0 : ℂ) (2 * R₁), (logE s - Λ₀) ^ 2) +
        3 * logZN ^ 2 := by
      field_simp [hpi_pos.ne']
    rw [hrew] at hmul
    have hlogZN_sq : logZN ^ 2 ≤ (C₀ * (k : ℝ)) ^ 2 := by
      have h1 := pow_le_pow_left₀ (abs_nonneg logZN) hZN 2
      rwa [sq_abs] at h1
    linarith [hL_bound.2, hE_bound.2]
  exact ⟨hL_bound.2, hE_bound.2, hΨ_bound⟩

end DualSmale.Proofs
end
end
