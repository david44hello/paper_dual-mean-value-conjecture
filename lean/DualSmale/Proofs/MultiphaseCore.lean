/-
DualSmale — multiphase Dirichlet-energy monotonicity and ACF ODE cores (Lemma 4.1).
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

noncomputable section

namespace DualSmale.Proofs

open Filter Set
open scoped Topology BigOperators

/-- Harmonic-mean Cauchy–Schwarz angular bound `k² ≤ ∑ 2π / θ_i` in Lemma 4.1(b). -/
theorem lemma_4_1_cauchy_schwarz_angles (k : ℕ) (_hk : 2 ≤ k) (θ : Fin k → ℝ)
    (hθ_pos : ∀ i, 0 < θ i) (hθ_sum : (∑ i, θ i) ≤ 2 * Real.pi) :
    (k : ℝ) ^ 2 ≤ ∑ i, (2 * Real.pi / θ i) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k))
    (fun i => Real.sqrt (θ i)) (fun i => Real.sqrt (1 / θ i))
  have hlhs : ∑ i : Fin k, Real.sqrt (θ i) * Real.sqrt (1 / θ i) = (k : ℝ) := by
    have h1 : ∀ i : Fin k, Real.sqrt (θ i) * Real.sqrt (1 / θ i) = 1 := by
      intro i
      rw [← Real.sqrt_mul (le_of_lt (hθ_pos i)), mul_one_div_cancel (ne_of_gt (hθ_pos i)),
        Real.sqrt_one]
    rw [Finset.sum_congr rfl (fun i _ => h1 i)]
    simp
  have hsq1 : ∑ i : Fin k, Real.sqrt (θ i) ^ 2 = ∑ i : Fin k, θ i :=
    Finset.sum_congr rfl (fun i _ => Real.sq_sqrt (le_of_lt (hθ_pos i)))
  have hsq2 : ∑ i : Fin k, Real.sqrt (1 / θ i) ^ 2 = ∑ i : Fin k, 1 / θ i :=
    Finset.sum_congr rfl (fun i _ => Real.sq_sqrt (div_nonneg zero_le_one (le_of_lt (hθ_pos i))))
  rw [hlhs, hsq1, hsq2] at hcs
  have hinv_nn : 0 ≤ ∑ i : Fin k, 1 / θ i :=
    Finset.sum_nonneg (fun i _ => div_nonneg zero_le_one (le_of_lt (hθ_pos i)))
  have hmul : (∑ i : Fin k, θ i) * (∑ i : Fin k, 1 / θ i) ≤
      (2 * Real.pi) * (∑ i : Fin k, 1 / θ i) :=
    mul_le_mul_of_nonneg_right hθ_sum hinv_nn
  have hrhs : (2 * Real.pi) * (∑ i : Fin k, 1 / θ i) = ∑ i : Fin k, 2 * Real.pi / θ i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  linarith

/-- Multiphase Dirichlet-energy ODE growth `∏ I_i(r₂) / I_i(r₁) ≥ (r₂ / r₁)^(k²)` in Lemma 4.1(b). -/
theorem lemma_4_1_multiphase_ode_growth (k : ℕ) (hk : 2 ≤ k) {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂)
    (I I' θ : Fin k → ℝ → ℝ)
    (hI_pos : ∀ i r, r ∈ Set.Icc r₁ r₂ → 0 < I i r)
    (hI_deriv : ∀ i r, r ∈ Set.Icc r₁ r₂ → HasDerivAt (I i) (I' i r) r)
    (hθ_pos : ∀ i r, r ∈ Set.Icc r₁ r₂ → 0 < θ i r)
    (hθ_sum : ∀ r, r ∈ Set.Icc r₁ r₂ → (∑ i, θ i r) ≤ 2 * Real.pi)
    (hode : ∀ i r, r ∈ Set.Icc r₁ r₂ → 2 * Real.pi / θ i r ≤ r * I' i r / I i r) :
    (r₂ / r₁) ^ (k ^ 2) ≤ ∏ i : Fin k, (I i r₂ / I i r₁) := by
  set g : ℝ → ℝ := fun r => (∑ i : Fin k, Real.log (I i r)) - ((k ^ 2 : ℕ) : ℝ) * Real.log r
  have hg_deriv : ∀ r ∈ Set.Icc r₁ r₂,
      HasDerivAt g ((∑ i : Fin k, I' i r / I i r) - ((k ^ 2 : ℕ) : ℝ) / r) r := by
    intro r hr
    have hr_pos : 0 < r := lt_of_lt_of_le hr₁ hr.1
    have hsum_d : HasDerivAt (fun x => ∑ i : Fin k, Real.log (I i x))
        (∑ i : Fin k, I' i r / I i r) r := by
      apply HasDerivAt.fun_sum
      intro i _
      exact (hI_deriv i r hr).log (ne_of_gt (hI_pos i r hr))
    have hlog_d : HasDerivAt (fun x => ((k ^ 2 : ℕ) : ℝ) * Real.log x)
        (((k ^ 2 : ℕ) : ℝ) / r) r := by
      have h1 := (Real.hasDerivAt_log (ne_of_gt hr_pos)).const_mul ((k ^ 2 : ℕ) : ℝ)
      convert h1 using 1
      ring
    exact hsum_d.sub hlog_d
  have hg_cont : ContinuousOn g (Set.Icc r₁ r₂) :=
    fun r hr => (hg_deriv r hr).continuousAt.continuousWithinAt
  have hg_diff : DifferentiableOn ℝ g (interior (Set.Icc r₁ r₂)) :=
    fun r hr => (hg_deriv r (interior_subset hr)).differentiableAt.differentiableWithinAt
  have hg_mono : MonotoneOn g (Set.Icc r₁ r₂) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc r₁ r₂) hg_cont hg_diff
    intro r hr
    have hr_mem : r ∈ Set.Icc r₁ r₂ := interior_subset hr
    have hr_pos : 0 < r := lt_of_lt_of_le hr₁ hr_mem.1
    rw [(hg_deriv r hr_mem).deriv]
    have hcs := lemma_4_1_cauchy_schwarz_angles k hk (fun i => θ i r)
      (fun i => hθ_pos i r hr_mem) (hθ_sum r hr_mem)
    have hsum_ge : ∑ i : Fin k, 2 * Real.pi / θ i r ≤ ∑ i : Fin k, r * I' i r / I i r :=
      Finset.sum_le_sum (fun i _ => hode i r hr_mem)
    have hmul : r * (∑ i : Fin k, I' i r / I i r) = ∑ i : Fin k, r * I' i r / I i r := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    have hnum : 0 ≤ r * ((∑ i : Fin k, I' i r / I i r) - ((k ^ 2 : ℕ) : ℝ) / r) := by
      have hrew : r * ((∑ i : Fin k, I' i r / I i r) - ((k ^ 2 : ℕ) : ℝ) / r) =
          r * (∑ i : Fin k, I' i r / I i r) - (k : ℝ) ^ 2 := by
        push_cast
        field_simp [ne_of_gt hr_pos]
      rw [hrew, hmul]
      linarith
    exact nonneg_of_mul_nonneg_right hnum hr_pos
  have hgle : g r₁ ≤ g r₂ := hg_mono ⟨le_rfl, hr₁₂⟩ ⟨hr₁₂, le_rfl⟩ hr₁₂
  have hr₂_pos : 0 < r₂ := lt_of_lt_of_le hr₁ hr₁₂
  have hlog_lhs : Real.log ((r₂ / r₁) ^ (k ^ 2)) =
      ((k ^ 2 : ℕ) : ℝ) * (Real.log r₂ - Real.log r₁) := by
    rw [Real.log_pow, Real.log_div (ne_of_gt hr₂_pos) (ne_of_gt hr₁)]
  have hlog_rhs : Real.log (∏ i : Fin k, (I i r₂ / I i r₁)) =
      (∑ i : Fin k, Real.log (I i r₂)) - (∑ i : Fin k, Real.log (I i r₁)) := by
    rw [Real.log_prod (fun i _ => div_ne_zero (ne_of_gt (hI_pos i r₂ ⟨hr₁₂, le_rfl⟩))
      (ne_of_gt (hI_pos i r₁ ⟨le_rfl, hr₁₂⟩)))]
    have hterm : ∀ i : Fin k, Real.log (I i r₂ / I i r₁) = Real.log (I i r₂) - Real.log (I i r₁) :=
      fun i => Real.log_div (ne_of_gt (hI_pos i r₂ ⟨hr₁₂, le_rfl⟩))
        (ne_of_gt (hI_pos i r₁ ⟨le_rfl, hr₁₂⟩))
    simp_rw [hterm, Finset.sum_sub_distrib]
  have hlog_le : Real.log ((r₂ / r₁) ^ (k ^ 2)) ≤ Real.log (∏ i : Fin k, (I i r₂ / I i r₁)) := by
    rw [hlog_lhs, hlog_rhs]
    dsimp [g] at hgle
    linarith
  have hprod_pos : 0 < ∏ i : Fin k, (I i r₂ / I i r₁) :=
    Finset.prod_pos (fun i _ => div_pos (hI_pos i r₂ ⟨hr₁₂, le_rfl⟩) (hI_pos i r₁ ⟨le_rfl, hr₁₂⟩))
  exact (Real.log_le_log_iff (by positivity) hprod_pos).mp hlog_le

/-- Two-phase ACF mean-square integral lower bound `m₁(R) + m₂(R) ≥ π R² g₁ g₂` in Lemma 4.1(c). -/
theorem lemma_4_1_acf_mean_square_ode {R g₁ g₂ : ℝ}
    (hR : 0 < R) (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂)
    (m₁ m₂ m' I₁ I₂ : ℝ → ℝ)
    (hm_cont : ContinuousOn (fun r => m₁ r + m₂ r) (Set.Icc 0 R))
    (hm0 : m₁ 0 + m₂ 0 = 0)
    (hm_deriv : ∀ r ∈ Set.Ioo 0 R, HasDerivAt (fun t => m₁ t + m₂ t) (m' r) r)
    (hI₁ : ∀ r ∈ Set.Ioo 0 R, 0 ≤ I₁ r)
    (hI₂ : ∀ r ∈ Set.Ioo 0 R, 0 ≤ I₂ r)
    (hflux : ∀ r ∈ Set.Ioo 0 R, I₁ r + I₂ r ≤ (r / 2) * m' r)
    (hmono : ∀ r ∈ Set.Ioo 0 R, (Real.pi / 2) ^ 2 * g₁ ^ 2 * g₂ ^ 2 * r ^ 4 ≤ I₁ r * I₂ r) :
    Real.pi * R ^ 2 * g₁ * g₂ ≤ m₁ R + m₂ R := by
  set h : ℝ → ℝ := fun r => (m₁ r + m₂ r) - Real.pi * r ^ 2 * g₁ * g₂
  have hh_deriv : ∀ r ∈ Set.Ioo 0 R,
      HasDerivAt h (m' r - 2 * Real.pi * r * g₁ * g₂) r := by
    intro r hr
    have hpoly : HasDerivAt (fun t : ℝ => Real.pi * t ^ 2 * g₁ * g₂)
        (2 * Real.pi * r * g₁ * g₂) r := by
      have h1 := ((hasDerivAt_pow 2 r).const_mul Real.pi).mul_const g₁ |>.mul_const g₂
      convert h1 using 1
      ring
    exact (hm_deriv r hr).sub hpoly
  have hh_cont : ContinuousOn h (Set.Icc 0 R) := by
    dsimp [h]
    apply hm_cont.sub
    exact ((((continuous_const.mul (continuous_pow 2)).mul continuous_const).mul continuous_const)).continuousOn
  have hh_diff : DifferentiableOn ℝ h (interior (Set.Icc 0 R)) := by
    rw [interior_Icc]
    exact fun r hr => (hh_deriv r hr).differentiableAt.differentiableWithinAt
  have hh_mono : MonotoneOn h (Set.Icc 0 R) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 R) hh_cont hh_diff
    intro r hr
    rw [interior_Icc] at hr
    rw [(hh_deriv r hr).deriv]
    have hr_pos : 0 < r := hr.1
    have hpi_nn : 0 ≤ Real.pi := le_of_lt Real.pi_pos
    have hsq_le : (Real.pi * g₁ * g₂ * r ^ 2) ^ 2 ≤ (I₁ r + I₂ r) ^ 2 := by
      have hamgm : 4 * (I₁ r * I₂ r) ≤ (I₁ r + I₂ r) ^ 2 := by nlinarith [sq_nonneg (I₁ r - I₂ r)]
      have hm := hmono r hr
      have hrew : (Real.pi * g₁ * g₂ * r ^ 2) ^ 2 =
          4 * ((Real.pi / 2) ^ 2 * g₁ ^ 2 * g₂ ^ 2 * r ^ 4) := by ring
      linarith
    have hI_sum_nn : 0 ≤ I₁ r + I₂ r := add_nonneg (hI₁ r hr) (hI₂ r hr)
    have hpi_term_nn : 0 ≤ Real.pi * g₁ * g₂ * r ^ 2 := by positivity
    have hlin : Real.pi * g₁ * g₂ * r ^ 2 ≤ I₁ r + I₂ r := by nlinarith only [hsq_le, hI_sum_nn, hpi_term_nn]
    have hf := hflux r hr
    have hcomb : Real.pi * g₁ * g₂ * r ^ 2 ≤ (r / 2) * m' r := le_trans hlin hf
    have hmul : (r / 2) * (2 * Real.pi * r * g₁ * g₂) ≤ (r / 2) * m' r := by
      have : (r / 2) * (2 * Real.pi * r * g₁ * g₂) = Real.pi * g₁ * g₂ * r ^ 2 := by ring
      linarith
    have hle := le_of_mul_le_mul_left hmul (by linarith : 0 < r / 2)
    linarith
  have h0R := hh_mono ⟨le_rfl, le_of_lt hR⟩ ⟨le_of_lt hR, le_rfl⟩ (le_of_lt hR)
  dsimp [h] at h0R
  rw [hm0] at h0R
  ring_nf at h0R
  linarith

end DualSmale.Proofs
end
end
