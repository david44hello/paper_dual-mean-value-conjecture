/-
DualSmale — planar multiphase Wirtinger/Poincaré inequalities, circle-slice differential
inequality, Proposition 4.3 switching-phase subharmonicity algebra, and Theorem 1.2 Step 2
ACF energy-saturation rigidity.
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import DualSmale.Proofs.MultiphaseCore
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

noncomputable section

namespace DualSmale.Proofs

open Complex Filter Metric Set Topology MeasureTheory
open scoped Topology BigOperators Interval Classical

/-! ### Part 1: 1D Wirtinger & Angular Poincaré Inequalities (Zero Fourier Library Needed!) -/

/-- **1D Wirtinger Inequality (via Picone/Jacobi identity):**
    For any `C¹` function `f : ℝ → ℝ` on `[a, b]` (`a < b`) vanishing at both endpoints
    `f a = 0` and `f b = 0`,
    `∫ t in a..b, f t ^ 2 ≤ ((b - a) / π) ^ 2 * ∫ t in a..b, f' t ^ 2`. -/
theorem wirtinger_interval {a b : ℝ} (hab : a < b) {f f' : ℝ → ℝ}
    (hf : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t)
    (hf' : ContinuousOn f' (Set.Icc a b))
    (hfa : f a = 0) (hfb : f b = 0) :
    (∫ t in a..b, f t ^ 2) ≤ ((b - a) / Real.pi) ^ 2 * (∫ t in a..b, f' t ^ 2) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  set ω : ℝ := Real.pi / (b - a)
  have hω : 0 < ω := div_pos Real.pi_pos hba
  have hcont_f : ContinuousOn f (Set.Icc a b) :=
    fun t ht => (hf t ht).continuousAt.continuousWithinAt
  have hint_f2 : IntervalIntegrable (fun t => f t ^ 2) volume a b :=
    (hcont_f.pow 2).intervalIntegrable_of_Icc hab.le
  have hint_f'2 : IntervalIntegrable (fun t => f' t ^ 2) volume a b :=
    (hf'.pow 2).intervalIntegrable_of_Icc hab.le
  -- On every interior subinterval `[a + ε, b - ε]` (`0 < ε < (b - a)/2`), apply the Picone identity
  -- `ω² f(t)² ≤ f'(t)² - q'(t)` where `q(t) = ω (cos(ω(t-a)) / sin(ω(t-a))) f(t)²`.
  let q : ℝ → ℝ := fun t => ω * (Real.cos (ω * (t - a)) / Real.sin (ω * (t - a))) * f t ^ 2
  have hsin_pos : ∀ t ∈ Set.Ioo a b, 0 < Real.sin (ω * (t - a)) := by
    intro t ht
    apply Real.sin_pos_of_pos_of_lt_pi
    · exact mul_pos hω (sub_pos.mpr ht.1)
    · have h1 : t - a < b - a := sub_lt_sub_right ht.2 a
      have h2 := mul_lt_mul_of_pos_left h1 hω
      have h3 : ω * (b - a) = Real.pi := div_mul_cancel₀ Real.pi hba.ne'
      linarith
  have hpicone : ∀ ε : ℝ, 0 < ε → 2 * ε < b - a →
      ω ^ 2 * (∫ t in (a + ε)..(b - ε), f t ^ 2) ≤
        (∫ t in (a + ε)..(b - ε), f' t ^ 2) - (q (b - ε) - q (a + ε)) := by
    intro ε hε h2ε
    have hle : a + ε ≤ b - ε := by linarith
    have hsub_Ioo : Set.Icc (a + ε) (b - ε) ⊆ Set.Ioo a b := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hsub_Icc : Set.Icc (a + ε) (b - ε) ⊆ Set.Icc a b :=
      hsub_Ioo.trans Set.Ioo_subset_Icc_self
    have hq_deriv : ∀ t ∈ Set.uIcc (a + ε) (b - ε),
        HasDerivAt q
          (-ω ^ 2 / Real.sin (ω * (t - a)) ^ 2 * f t ^ 2 +
            2 * ω * (Real.cos (ω * (t - a)) / Real.sin (ω * (t - a))) * f t * f' t) t := by
      intro t ht
      rw [Set.uIcc_of_le hle] at ht
      have hspos : 0 < Real.sin (ω * (t - a)) := hsin_pos t (hsub_Ioo ht)
      have hsne : Real.sin (ω * (t - a)) ≠ 0 := hspos.ne'
      have hlin : HasDerivAt (fun x : ℝ => ω * (x - a)) ω t := by
        simpa [mul_one] using ((hasDerivAt_id' t).sub_const a).const_mul ω
      have hcos : HasDerivAt (fun x : ℝ => Real.cos (ω * (x - a))) (-Real.sin (ω * (t - a)) * ω) t := by
        simpa [Function.comp_def] using (Real.hasDerivAt_cos (ω * (t - a))).comp t hlin
      have hsin : HasDerivAt (fun x : ℝ => Real.sin (ω * (x - a))) (Real.cos (ω * (t - a)) * ω) t := by
        simpa [Function.comp_def] using (Real.hasDerivAt_sin (ω * (t - a))).comp t hlin
      have hcot : HasDerivAt (fun x : ℝ => Real.cos (ω * (x - a)) / Real.sin (ω * (x - a)))
          (-ω / Real.sin (ω * (t - a)) ^ 2) t := by
        have h1 := hcos.fun_div hsin hsne
        convert h1 using 1
        have hcs := Real.sin_sq_add_cos_sq (ω * (t - a))
        have hnum : -Real.sin (ω * (t - a)) * ω * Real.sin (ω * (t - a)) -
            Real.cos (ω * (t - a)) * (Real.cos (ω * (t - a)) * ω) = -ω := by
          calc -Real.sin (ω * (t - a)) * ω * Real.sin (ω * (t - a)) -
                Real.cos (ω * (t - a)) * (Real.cos (ω * (t - a)) * ω)
              = -ω * (Real.sin (ω * (t - a)) ^ 2 + Real.cos (ω * (t - a)) ^ 2) := by ring
            _ = -ω := by rw [hcs, mul_one]
        rw [hnum]
      have hf2 : HasDerivAt (fun x : ℝ => f x ^ 2) (2 * f t * f' t) t := by
        simpa [pow_one] using (hf t (hsub_Icc ht)).fun_pow 2
      have hq1 := (hcot.const_mul ω).fun_mul hf2
      convert hq1 using 1
      field_simp [hsne]
    have hq'_cont : ContinuousOn
        (fun t => -ω ^ 2 / Real.sin (ω * (t - a)) ^ 2 * f t ^ 2 +
          2 * ω * (Real.cos (ω * (t - a)) / Real.sin (ω * (t - a))) * f t * f' t)
        (Set.Icc (a + ε) (b - ε)) := by
      have hsin_c : ContinuousOn (fun t => Real.sin (ω * (t - a))) (Set.Icc (a + ε) (b - ε)) :=
        (Real.continuous_sin.comp (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
      have hcos_c : ContinuousOn (fun t => Real.cos (ω * (t - a))) (Set.Icc (a + ε) (b - ε)) :=
        (Real.continuous_cos.comp (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
      have hsne : ∀ t ∈ Set.Icc (a + ε) (b - ε), Real.sin (ω * (t - a)) ≠ 0 :=
        fun t ht => (hsin_pos t (hsub_Ioo ht)).ne'
      refine ((continuousOn_const.div (hsin_c.pow 2) (fun t ht => pow_ne_zero 2 (hsne t ht))).mul
        ((hcont_f.mono hsub_Icc).pow 2)).add ?_
      exact (((continuousOn_const.mul (hcos_c.div hsin_c hsne)).mul (hcont_f.mono hsub_Icc)).mul
        (hf'.mono hsub_Icc))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hq_deriv
      (hq'_cont.intervalIntegrable_of_Icc hle)
    have hpt : ∀ t ∈ Set.Icc (a + ε) (b - ε),
        ω ^ 2 * f t ^ 2 ≤
          f' t ^ 2 - (-ω ^ 2 / Real.sin (ω * (t - a)) ^ 2 * f t ^ 2 +
            2 * ω * (Real.cos (ω * (t - a)) / Real.sin (ω * (t - a))) * f t * f' t) := by
      intro t ht
      have hsne : Real.sin (ω * (t - a)) ≠ 0 := (hsin_pos t (hsub_Ioo ht)).ne'
      have hsq : 0 ≤ (f' t - ω * (Real.cos (ω * (t - a)) / Real.sin (ω * (t - a))) * f t) ^ 2 :=
        sq_nonneg _
      have hcs := Real.sin_sq_add_cos_sq (ω * (t - a))
      have hid : f' t ^ 2 - (-ω ^ 2 / Real.sin (ω * (t - a)) ^ 2 * f t ^ 2 +
            2 * ω * (Real.cos (ω * (t - a)) / Real.sin (ω * (t - a))) * f t * f' t) -
          ω ^ 2 * f t ^ 2 =
          (f' t - ω * (Real.cos (ω * (t - a)) / Real.sin (ω * (t - a))) * f t) ^ 2 := by
        field_simp [hsne]
        linear_combination -ω ^ 2 * f t ^ 2 * hcs
      linarith
    have hint1 : IntervalIntegrable (fun t => ω ^ 2 * f t ^ 2) volume (a + ε) (b - ε) :=
      ((hcont_f.mono hsub_Icc).pow 2).const_mul (ω ^ 2) |>.intervalIntegrable_of_Icc hle
    have hint2 : IntervalIntegrable (fun t => f' t ^ 2) volume (a + ε) (b - ε) :=
      ((hf'.mono hsub_Icc).pow 2).intervalIntegrable_of_Icc hle
    have hint3 : IntervalIntegrable
        (fun t => -ω ^ 2 / Real.sin (ω * (t - a)) ^ 2 * f t ^ 2 +
          2 * ω * (Real.cos (ω * (t - a)) / Real.sin (ω * (t - a))) * f t * f' t)
        volume (a + ε) (b - ε) := hq'_cont.intervalIntegrable_of_Icc hle
    have hmono := intervalIntegral.integral_mono_on hle hint1 (hint2.sub hint3) hpt
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hint2 hint3, hftc] at hmono
    exact hmono
  -- Boundary terms `q(a + ε) → 0` and `q(b - ε) → 0` as `ε ↓ 0`!
  have hqa_lim : Tendsto (fun ε : ℝ => q (a + ε)) (𝓝[>] 0) (𝓝 0) := by
    -- `q(a + ε) = ω * cos(ω ε) * (f(a + ε) / ε) * f(a + ε) * (ε / sin(ω ε))`
    have hfa_d : HasDerivAt (fun ε : ℝ => f (a + ε)) (f' a) 0 := by
      have h1 : HasDerivAt (fun ε : ℝ => a + ε) 1 (0 : ℝ) := (hasDerivAt_id' (0 : ℝ)).const_add a
      have hfa' : HasDerivAt f (f' a) (a + 0) := by simpa using hf a ⟨le_rfl, hab.le⟩
      have h2 := hfa'.comp (0 : ℝ) h1
      simpa [Function.comp_def, mul_one] using h2
    have hdiv_f : Tendsto (fun ε : ℝ => f (a + ε) / ε) (𝓝[>] 0) (𝓝 (f' a)) := by
      have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hfa_d
      have h1 := hslope.mono_left (nhdsWithin_mono 0 (fun t ht => ne_of_gt ht))
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε _
      simp [hfa, div_eq_inv_mul]
    have hsin_d : HasDerivAt (fun ε : ℝ => Real.sin (ω * ε)) ω 0 := by
      have h1 : HasDerivAt (fun ε : ℝ => ω * ε) ω (0 : ℝ) := by simpa using (hasDerivAt_id' (0 : ℝ)).const_mul ω
      have hs0 : HasDerivAt Real.sin (Real.cos (ω * 0)) (ω * 0) := Real.hasDerivAt_sin (ω * 0)
      simpa [Function.comp_def, mul_zero, Real.cos_zero] using hs0.comp (0 : ℝ) h1
    have hdiv_sin : Tendsto (fun ε : ℝ => Real.sin (ω * ε) / ε) (𝓝[>] 0) (𝓝 ω) := by
      have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hsin_d
      have h1 := hslope.mono_left (nhdsWithin_mono 0 (fun t ht => ne_of_gt ht))
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε _
      simp [div_eq_inv_mul]
    have hf0 : Tendsto (fun ε : ℝ => f (a + ε)) (𝓝[>] 0) (𝓝 0) := by
      have hc : Tendsto (fun ε : ℝ => f (a + ε)) (𝓝[>] 0) (𝓝 (f (a + 0))) :=
        hfa_d.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      simpa [add_zero, hfa] using hc
    have hcos0 : Tendsto (fun ε : ℝ => Real.cos (ω * ε)) (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous (fun ε : ℝ => Real.cos (ω * ε)) :=
        Real.continuous_cos.comp (continuous_const.mul continuous_id)
      simpa [mul_zero, Real.cos_zero] using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    have hprod : Tendsto (fun ε : ℝ => ω * Real.cos (ω * ε) * (f (a + ε) / ε) * f (a + ε) / (Real.sin (ω * ε) / ε))
        (𝓝[>] 0) (𝓝 (ω * 1 * f' a * 0 / ω)) :=
      ((((tendsto_const_nhds.mul hcos0).mul hdiv_f).mul hf0).div hdiv_sin hω.ne')
    simp only [mul_one, mul_zero, zero_div] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε_ne : ε ≠ 0 := (Set.mem_Ioi.mp hε).ne'
    dsimp [q]
    rw [add_sub_cancel_left]
    field_simp [hε_ne]
  have hqb_lim : Tendsto (fun ε : ℝ => q (b - ε)) (𝓝[>] 0) (𝓝 0) := by
    have hfb_d : HasDerivAt (fun ε : ℝ => f (b - ε)) (-f' b) 0 := by
      have h1 : HasDerivAt (fun ε : ℝ => b - ε) (-1) (0 : ℝ) := (hasDerivAt_id' (0 : ℝ)).const_sub b
      have hfb' : HasDerivAt f (f' b) (b - 0) := by simpa using hf b ⟨hab.le, le_rfl⟩
      have h2 := hfb'.comp (0 : ℝ) h1
      simpa [Function.comp_def, mul_neg_one] using h2
    have hdiv_f : Tendsto (fun ε : ℝ => f (b - ε) / ε) (𝓝[>] 0) (𝓝 (-f' b)) := by
      have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hfb_d
      have h1 := hslope.mono_left (nhdsWithin_mono 0 (fun t ht => ne_of_gt ht))
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε _
      simp [hfb, div_eq_inv_mul]
    have hsin_d : HasDerivAt (fun ε : ℝ => Real.sin (ω * ε)) ω 0 := by
      have h1 : HasDerivAt (fun ε : ℝ => ω * ε) ω (0 : ℝ) := by simpa using (hasDerivAt_id' (0 : ℝ)).const_mul ω
      have hs0 : HasDerivAt Real.sin (Real.cos (ω * 0)) (ω * 0) := Real.hasDerivAt_sin (ω * 0)
      simpa [Function.comp_def, mul_zero, Real.cos_zero] using hs0.comp (0 : ℝ) h1
    have hdiv_sin : Tendsto (fun ε : ℝ => Real.sin (ω * ε) / ε) (𝓝[>] 0) (𝓝 ω) := by
      have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hsin_d
      have h1 := hslope.mono_left (nhdsWithin_mono 0 (fun t ht => ne_of_gt ht))
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε _
      simp [div_eq_inv_mul]
    have hf0 : Tendsto (fun ε : ℝ => f (b - ε)) (𝓝[>] 0) (𝓝 0) := by
      have hc : Tendsto (fun ε : ℝ => f (b - ε)) (𝓝[>] 0) (𝓝 (f (b - 0))) :=
        hfb_d.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      simpa [sub_zero, hfb] using hc
    have hcos0 : Tendsto (fun ε : ℝ => Real.cos (ω * (b - ε - a))) (𝓝[>] 0) (𝓝 (-1)) := by
      have h1 : ω * (b - a) = Real.pi := div_mul_cancel₀ Real.pi hba.ne'
      have hc : Continuous (fun ε : ℝ => Real.cos (ω * (b - ε - a))) :=
        Real.continuous_cos.comp (continuous_const.mul ((continuous_const.sub continuous_id).sub continuous_const))
      have ht : Tendsto (fun ε : ℝ => Real.cos (ω * (b - ε - a))) (𝓝[>] 0) (𝓝 (Real.cos (ω * (b - 0 - a)))) :=
        (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      rwa [sub_zero, h1, Real.cos_pi] at ht
    have hprod : Tendsto (fun ε : ℝ => ω * Real.cos (ω * (b - ε - a)) * (f (b - ε) / ε) * f (b - ε) / (Real.sin (ω * ε) / ε))
        (𝓝[>] 0) (𝓝 (ω * (-1) * (-f' b) * 0 / ω)) :=
      ((((tendsto_const_nhds.mul hcos0).mul hdiv_f).mul hf0).div hdiv_sin hω.ne')
    simp only [mul_zero, zero_div] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε_ne : ε ≠ 0 := (Set.mem_Ioi.mp hε).ne'
    have hsin_eq : Real.sin (ω * (b - ε - a)) = Real.sin (ω * ε) := by
      have : ω * (b - ε - a) = Real.pi - ω * ε := by
        have h1 : ω * (b - a) = Real.pi := div_mul_cancel₀ Real.pi hba.ne'
        linarith
      rw [this, Real.sin_pi_sub]
    dsimp [q]
    rw [hsin_eq]
    field_simp [hε_ne]
  -- Continuity of truncated integrals `∫_{a+ε}^{b-ε}` as `ε ↓ 0`!
  have hint_lim : ∀ g : ℝ → ℝ, ContinuousOn g (Set.Icc a b) →
      Tendsto (fun ε : ℝ => ∫ t in (a + ε)..(b - ε), g t) (𝓝[>] 0) (𝓝 (∫ t in a..b, g t)) := by
    intro g hg
    have hg_int : IntervalIntegrable g volume a b := hg.intervalIntegrable_of_Icc hab.le
    have hc1 : ContinuousOn (fun x => ∫ t in a..x, g t) (Set.uIcc a b) :=
      intervalIntegral.continuousOn_primitive_interval' hg_int left_mem_uIcc
    have hc2 : Tendsto (fun ε : ℝ => (∫ t in a..(b - ε), g t) - (∫ t in a..(a + ε), g t))
        (𝓝[>] 0) (𝓝 ((∫ t in a..b, g t) - (∫ t in a..a, g t))) := by
      have htb : Tendsto (fun ε : ℝ => b - ε) (𝓝[>] 0) (𝓝[Set.uIcc a b] b) := by
        rw [tendsto_nhdsWithin_iff]
        have hcb : Continuous (fun ε : ℝ => b - ε) := continuous_const.sub continuous_id
        refine ⟨by simpa using (hcb.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [Ioo_mem_nhdsGT hba] with ε hε
        rw [Set.uIcc_of_le hab.le]
        exact ⟨by linarith [hε.2], by linarith [hε.1]⟩
      have hta : Tendsto (fun ε : ℝ => a + ε) (𝓝[>] 0) (𝓝[Set.uIcc a b] a) := by
        rw [tendsto_nhdsWithin_iff]
        have hca : Continuous (fun ε : ℝ => a + ε) := continuous_const.add continuous_id
        refine ⟨by simpa using (hca.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [Ioo_mem_nhdsGT hba] with ε hε
        rw [Set.uIcc_of_le hab.le]
        exact ⟨by linarith [hε.1], by linarith [hε.2]⟩
      exact ((hc1 b right_mem_uIcc).tendsto.comp htb).sub ((hc1 a left_mem_uIcc).tendsto.comp hta)
    simp only [intervalIntegral.integral_same, sub_zero] at hc2
    refine hc2.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (half_pos hba)] with ε hε
    have h1 : IntervalIntegrable g volume a (a + ε) :=
      (hg.mono (fun t ht => ⟨ht.1, by linarith [ht.2, hε.2]⟩)).intervalIntegrable_of_Icc (by linarith [hε.1])
    have h2 : IntervalIntegrable g volume (a + ε) (b - ε) :=
      (hg.mono (fun t ht => ⟨by linarith [ht.1, hε.1], by linarith [ht.2, hε.1]⟩)).intervalIntegrable_of_Icc (by linarith [hε.2])
    have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
    linarith
  have hL_lim := (hint_lim (fun t => f t ^ 2) (hcont_f.pow 2)).const_mul (ω ^ 2)
  have hR_lim : Tendsto (fun ε : ℝ => (∫ t in (a + ε)..(b - ε), f' t ^ 2) - (q (b - ε) - q (a + ε)))
      (𝓝[>] 0) (𝓝 ((∫ t in a..b, f' t ^ 2) - (0 - 0))) :=
    (hint_lim (fun t => f' t ^ 2) (hf'.pow 2)).sub (hqb_lim.sub hqa_lim)
  simp only [sub_zero] at hR_lim
  have hfinal : ω ^ 2 * (∫ t in a..b, f t ^ 2) ≤ ∫ t in a..b, f' t ^ 2 :=
    le_of_tendsto_of_tendsto hL_lim hR_lim
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT (half_pos hba)) (fun ε hε => hpicone ε hε.1 (by linarith [hε.2])))
  have hinv : ((b - a) / Real.pi) ^ 2 = (ω ^ 2)⁻¹ := by
    dsimp [ω]; rw [← inv_pow, inv_div]
  rw [hinv, ← div_eq_inv_mul, le_div_iff₀ (sq_pos_of_pos hω)]
  linarith

/-- **1D Angular Poincaré Inequality with One Zero Endpoint:**
    If `f : ℝ → ℝ` is `C¹` on `[a, b]` (`a ≤ b`) with `f a = 0`, then
    `∫ t in a..b, f t ^ 2 ≤ ((b - a) ^ 2 / 2) * ∫ t in a..b, f' t ^ 2`. -/
theorem poincare_interval_zero_left {a b : ℝ} (hab : a ≤ b) {f f' : ℝ → ℝ}
    (hf : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t)
    (hf' : ContinuousOn f' (Set.Icc a b))
    (hfa : f a = 0) :
    (∫ t in a..b, f t ^ 2) ≤ ((b - a) ^ 2 / 2) * (∫ t in a..b, f' t ^ 2) := by
  have hcont_f : ContinuousOn f (Set.Icc a b) :=
    fun t ht => (hf t ht).continuousAt.continuousWithinAt
  have hint_f'2 : IntervalIntegrable (fun t => f' t ^ 2) volume a b :=
    (hf'.pow 2).intervalIntegrable_of_Icc hab
  have hpt : ∀ t ∈ Set.Icc a b, f t ^ 2 ≤ (t - a) * (∫ s in a..b, f' s ^ 2) := by
    intro t ht
    have hftc : f t = ∫ s in a..t, f' s := by
      have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs => hf s (by rw [Set.uIcc_of_le ht.1] at hs; exact ⟨hs.1, hs.2.trans ht.2⟩))
        ((hf'.mono (fun s hs => ⟨hs.1, hs.2.trans ht.2⟩)).intervalIntegrable_of_Icc ht.1)
      linarith [hfa]
    have hcs : (∫ s in a..t, f' s) ^ 2 ≤ (t - a) * (∫ s in a..t, f' s ^ 2) := by
      -- Expand `0 ≤ ∫_a^t (f' s - c)^2 ds` for optimal `c = (∫_a^t f') / (t - a)`!
      rcases eq_or_lt_of_le ht.1 with rfl | hta
      · simp
      · have hta_pos : 0 < t - a := sub_pos.mpr hta
        let c : ℝ := (∫ s in a..t, f' s) / (t - a)
        have hf'_sub : ContinuousOn f' (Set.Icc a t) := hf'.mono (fun s hs => ⟨hs.1, hs.2.trans ht.2⟩)
        have hi1 : IntervalIntegrable (fun s => f' s ^ 2) volume a t := (hf'_sub.pow 2).intervalIntegrable_of_Icc ht.1
        have hi2 : IntervalIntegrable (fun s => 2 * c * f' s) volume a t := (hf'_sub.const_mul _).intervalIntegrable_of_Icc ht.1
        have hnn : 0 ≤ ∫ s in a..t, (f' s - c) ^ 2 :=
          intervalIntegral.integral_nonneg ht.1 (fun _ _ => sq_nonneg _)
        have hexp : ∀ s, (f' s - c) ^ 2 = f' s ^ 2 - 2 * c * f' s + c ^ 2 := fun s => by ring
        simp_rw [hexp] at hnn
        rw [intervalIntegral.integral_add (hi1.sub hi2) intervalIntegrable_const,
          intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const, smul_eq_mul] at hnn
        have hc_mul : c * (t - a) = ∫ s in a..t, f' s := div_mul_cancel₀ _ hta_pos.ne'
        have hmul := mul_nonneg hnn hta_pos.le
        have halg : (t - a) * ((∫ s in a..t, f' s ^ 2) - 2 * c * (∫ s in a..t, f' s) + (t - a) * c ^ 2) =
            (t - a) * (∫ s in a..t, f' s ^ 2) - (∫ s in a..t, f' s) ^ 2 := by
          dsimp [c]; field_simp [hta_pos.ne']; ring
        linarith
    have hsub_le : (∫ s in a..t, f' s ^ 2) ≤ ∫ s in a..b, f' s ^ 2 := by
      have h1 : IntervalIntegrable (fun s => f' s ^ 2) volume a t :=
        ((hf'.mono (fun s hs => ⟨hs.1, hs.2.trans ht.2⟩)).pow 2).intervalIntegrable_of_Icc ht.1
      have h2 : IntervalIntegrable (fun s => f' s ^ 2) volume t b :=
        ((hf'.mono (fun s hs => ⟨ht.1.trans hs.1, hs.2⟩)).pow 2).intervalIntegrable_of_Icc ht.2
      have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
      have hnn : 0 ≤ ∫ s in t..b, f' s ^ 2 :=
        intervalIntegral.integral_nonneg ht.2 (fun _ _ => sq_nonneg _)
      linarith
    rw [hftc]
    exact hcs.trans (mul_le_mul_of_nonneg_left hsub_le (sub_nonneg.mpr ht.1))
  have hi_rhs : IntervalIntegrable (fun t : ℝ => (t - a) * ∫ s in a..b, f' s ^ 2) volume a b :=
    ((continuous_id.sub continuous_const).mul continuous_const).intervalIntegrable a b
  have hmono := intervalIntegral.integral_mono_on (f := fun t => f t ^ 2)
    (g := fun t => (t - a) * ∫ s in a..b, f' s ^ 2) hab
    ((hcont_f.pow 2).intervalIntegrable_of_Icc (μ := volume) hab) hi_rhs hpt
  rw [intervalIntegral.integral_mul_const] at hmono
  have hint_lin : (∫ t in a..b, (t - a)) = (b - a) ^ 2 / 2 := by
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => (t - a) ^ 2 / 2) (f' := fun t => t - a)
      (fun t _ => by
        have h := (((hasDerivAt_id' t).sub_const a).fun_pow 2).div_const 2
        convert h using 1; ring)
      ((continuous_id.sub continuous_const).intervalIntegrable (μ := volume) a b)
    simpa using h1
  rw [hint_lin] at hmono
  exact hmono

/-- **Circle-Slice Wirtinger-Cauchy–Schwarz Inequality (Lemma 4.1(b) core):**
    If `f, f', g : ℝ → ℝ` satisfy the Wirtinger bound `∫_a^b f² ≤ (θ / π)² ∫_a^b f'²` on an
    arc `[a, b]` of length `≤ θ`, then
    `∫_a^b f(t) * g(t) dt ≤ (θ / (2 π)) * ∫_a^b (g(t)² + f'(t)²) dt`. -/
theorem wirtinger_flux_le_energy {a b θ : ℝ} (hab : a ≤ b) (hθ : 0 < θ)
    {f f' g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b))
    (hf' : ContinuousOn f' (Set.Icc a b))
    (hg : ContinuousOn g (Set.Icc a b))
    (hwirt : (∫ t in a..b, f t ^ 2) ≤ (θ / Real.pi) ^ 2 * (∫ t in a..b, f' t ^ 2)) :
    (∫ t in a..b, f t * g t) ≤ (θ / (2 * Real.pi)) * (∫ t in a..b, (g t ^ 2 + f' t ^ 2)) := by
  have hα : 0 < Real.pi / θ := div_pos Real.pi_pos hθ
  have hpt : ∀ t ∈ Set.Icc a b,
      f t * g t ≤ (θ / (2 * Real.pi)) * g t ^ 2 + (Real.pi / (2 * θ)) * f t ^ 2 := by
    intro t _
    have hsq : 0 ≤ (Real.sqrt (θ / Real.pi) * g t - Real.sqrt (Real.pi / θ) * f t) ^ 2 := sq_nonneg _
    have h1 : Real.sqrt (θ / Real.pi) ^ 2 = θ / Real.pi := Real.sq_sqrt (div_nonneg hθ.le Real.pi_pos.le)
    have h2 : Real.sqrt (Real.pi / θ) ^ 2 = Real.pi / θ := Real.sq_sqrt hα.le
    have h3 : Real.sqrt (θ / Real.pi) * Real.sqrt (Real.pi / θ) = 1 := by
      rw [← Real.sqrt_mul (div_nonneg hθ.le Real.pi_pos.le), div_mul_div_cancel₀ Real.pi_pos.ne',
        div_self hθ.ne', Real.sqrt_one]
    have hexp : (Real.sqrt (θ / Real.pi) * g t - Real.sqrt (Real.pi / θ) * f t) ^ 2 =
        (θ / Real.pi) * g t ^ 2 - 2 * (f t * g t) + (Real.pi / θ) * f t ^ 2 := by
      linear_combination g t ^ 2 * h1 + f t ^ 2 * h2 - 2 * f t * g t * h3
    have hdiv : (θ / Real.pi) * g t ^ 2 + (Real.pi / θ) * f t ^ 2 =
        2 * ((θ / (2 * Real.pi)) * g t ^ 2 + (Real.pi / (2 * θ)) * f t ^ 2) := by ring
    linarith
  have hi_fg : IntervalIntegrable (fun t => f t * g t) volume a b := (hf.mul hg).intervalIntegrable_of_Icc hab
  have hi_g2 : IntervalIntegrable (fun t => g t ^ 2) volume a b := (hg.pow 2).intervalIntegrable_of_Icc hab
  have hi_f2 : IntervalIntegrable (fun t => f t ^ 2) volume a b := (hf.pow 2).intervalIntegrable_of_Icc hab
  have hi_f'2 : IntervalIntegrable (fun t => f' t ^ 2) volume a b := (hf'.pow 2).intervalIntegrable_of_Icc hab
  have hmono := intervalIntegral.integral_mono_on hab hi_fg
    ((hi_g2.const_mul _).add (hi_f2.const_mul _)) hpt
  rw [intervalIntegral.integral_add (hi_g2.const_mul _) (hi_f2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
  have hmul := mul_le_mul_of_nonneg_left hwirt (show (0 : ℝ) ≤ Real.pi / (2 * θ) by positivity)
  have hsimp : (Real.pi / (2 * θ)) * ((θ / Real.pi) ^ 2 * (∫ t in a..b, f' t ^ 2)) =
      (θ / (2 * Real.pi)) * (∫ t in a..b, f' t ^ 2) := by
    field_simp [hθ.ne', Real.pi_pos.ne']
  rw [intervalIntegral.integral_add hi_g2 hi_f'2]
  linarith

/-! ### Part 2: Proposition 4.3 Switching-Phase `N_i(z; h, M)` Algebraic & Laplacian Estimates -/

/-- Auxiliary function `Ψ(r) = -log r + 1 - r` on `(0, 1]` used in Proposition 4.3's switching
    phase `N_i(z; h, M)`. -/
def switchingPsi (r : ℝ) : ℝ := -Real.log r + 1 - r

/-- Pointwise differential-inequality bounds for `Ψ(r) = -log r + 1 - r` on `(0, 1]`:
    `0 ≤ Ψ(r)`, `r * Ψ(r) ≤ 1`, and the subharmonicity coefficient
    `-1 + 2 (1 + r) / 5 + r Ψ(r) / 25 ≤ 0`! -/
theorem switchingPsi_subharmonic_bounds {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    0 ≤ switchingPsi r ∧
    r * switchingPsi r ≤ 1 ∧
    -1 + 2 * (1 + r) / 5 + r * switchingPsi r / 25 ≤ 0 := by
  have hlog_le : Real.log r ≤ r - 1 := Real.log_le_sub_one_of_pos hr0
  have hPsi_nn : 0 ≤ switchingPsi r := by dsimp [switchingPsi]; linarith
  have hrlog : -r * Real.log r ≤ 1 - r := by
    -- `log(1/r) ≤ 1/r - 1` → `-r log r ≤ 1 - r`!
    have h1 := Real.log_le_sub_one_of_pos (div_pos one_pos hr0)
    rw [Real.log_div one_ne_zero hr0.ne', Real.log_one, zero_sub] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hr0.le
    rw [mul_sub, mul_div_cancel₀ _ hr0.ne', mul_one] at h2
    linarith
  have hrPsi : r * switchingPsi r ≤ 1 := by
    dsimp [switchingPsi]
    nlinarith [sq_nonneg r]
  refine ⟨hPsi_nn, hrPsi, by linarith⟩

/-- Explicit switching-phase cutoff `N_i(z; h, M)` from Proposition 4.3:
    where `N_i > 0`, we have `‖X - v_i‖ ≤ 5 * √2 * M * log 32` and `‖F - v_i‖ < 26 * M`
    (when `‖z‖ * h ≤ M`); and whenever `0 < ‖Q‖ ≤ h / 2` and `‖X - v_i‖ ≤ M`,
    `N_i ≥ (log 2) / 2`! -/
theorem switching_phase_N_bounds {Q X F v : ℂ} {z : ℂ} {h M : ℝ}
    (hh : 0 < h) (hM : 0 < M) (hzh : ‖z‖ * h ≤ M) (hX : X = F - z * Q) :
    let Z := Q / (h : ℂ)
    let u := -Real.log ‖Z‖
    let S := Real.exp ((X - v).re / (5 * M)) + Real.exp (-(X - v).re / (5 * M)) +
             Real.exp ((X - v).im / (5 * M)) + Real.exp (-(X - v).im / (5 * M))
    let Nval := if ‖Z‖ < 1 then max (u - (u + 1 - ‖Z‖) / 32 * S) 0 else 0
    (0 < Nval → ‖Q‖ < h ∧ ‖X - v‖ ≤ 5 * Real.sqrt 2 * M * Real.log 32 ∧ ‖F - v‖ ≤ (5 * Real.sqrt 2 * Real.log 32 + 1) * M) ∧
    (0 < ‖Q‖ → ‖Q‖ ≤ h / 2 → ‖X - v‖ ≤ M → Real.log 2 / 2 ≤ Nval) := by
  intro Z u S Nval
  have hZ_norm : ‖Z‖ = ‖Q‖ / h := by
    dsimp [Z]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hh.le]
  constructor
  · intro hpos
    by_cases hZ1 : ‖Z‖ < 1
    · have hN_eq : Nval = max (u - (u + 1 - ‖Z‖) / 32 * S) 0 := by simp [Nval, hZ1]
      rw [hN_eq, lt_max_iff] at hpos
      have hgt0 : 0 < u - (u + 1 - ‖Z‖) / 32 * S := hpos.resolve_right (lt_irrefl 0)
      have hQ_lt : ‖Q‖ < h := (div_lt_one hh).mp (hZ_norm ▸ hZ1)
      have hS_lt : S < 32 := by
        -- Since `u + 1 - ‖Z‖ > u > 0` (when `0 < ‖Z‖ < 1`), `u - (u + 1 - ‖Z‖) / 32 * S > 0` → `S < 32`!
        have hu_pos : 0 < u := by
          dsimp [u] at hgt0 ⊢
          by_cases hZ0 : ‖Z‖ = 0
          · rw [hZ0, Real.log_zero, neg_zero] at hgt0 ⊢
            have hS_pos : 0 < S := by dsimp [S]; positivity
            have : (0 + 1 - 0) / 32 * S > 0 := by positivity
            linarith
          · exact neg_pos.mpr (Real.log_neg (lt_of_le_of_ne (norm_nonneg Z) (Ne.symm hZ0)) hZ1)
        have h1mZ : 0 < 1 - ‖Z‖ := sub_pos.mpr hZ1
        have hS_pos : 0 < S := by dsimp [S]; positivity
        nlinarith
      have habs_re : |(X - v).re| / (5 * M) ≤ Real.log 32 := by
        have hre1 : Real.exp ((X - v).re / (5 * M)) ≤ S := by
          change Real.exp ((X - v).re / (5 * M)) ≤ Real.exp ((X - v).re / (5 * M)) +
            Real.exp (-(X - v).re / (5 * M)) + Real.exp ((X - v).im / (5 * M)) + Real.exp (-(X - v).im / (5 * M))
          linarith [Real.exp_pos (-(X - v).re / (5 * M)), Real.exp_pos ((X - v).im / (5 * M)), Real.exp_pos (-(X - v).im / (5 * M))]
        have hre2 : Real.exp (-(X - v).re / (5 * M)) ≤ S := by
          change Real.exp (-(X - v).re / (5 * M)) ≤ Real.exp ((X - v).re / (5 * M)) +
            Real.exp (-(X - v).re / (5 * M)) + Real.exp ((X - v).im / (5 * M)) + Real.exp (-(X - v).im / (5 * M))
          linarith [Real.exp_pos ((X - v).re / (5 * M)), Real.exp_pos ((X - v).im / (5 * M)), Real.exp_pos (-(X - v).im / (5 * M))]
        have hexp_abs : Real.exp (|(X - v).re| / (5 * M)) ≤ 32 := by
          rcases le_or_gt 0 (X - v).re with hge | hlt
          · rw [abs_of_nonneg hge]; linarith
          · rw [abs_of_neg hlt]; linarith
        exact (Real.le_log_iff_exp_le (by norm_num)).mpr hexp_abs
      have habs_im : |(X - v).im| / (5 * M) ≤ Real.log 32 := by
        have him1 : Real.exp ((X - v).im / (5 * M)) ≤ S := by
          change Real.exp ((X - v).im / (5 * M)) ≤ Real.exp ((X - v).re / (5 * M)) +
            Real.exp (-(X - v).re / (5 * M)) + Real.exp ((X - v).im / (5 * M)) + Real.exp (-(X - v).im / (5 * M))
          linarith [Real.exp_pos ((X - v).re / (5 * M)), Real.exp_pos (-(X - v).re / (5 * M)), Real.exp_pos (-(X - v).im / (5 * M))]
        have him2 : Real.exp (-(X - v).im / (5 * M)) ≤ S := by
          change Real.exp (-(X - v).im / (5 * M)) ≤ Real.exp ((X - v).re / (5 * M)) +
            Real.exp (-(X - v).re / (5 * M)) + Real.exp ((X - v).im / (5 * M)) + Real.exp (-(X - v).im / (5 * M))
          linarith [Real.exp_pos ((X - v).re / (5 * M)), Real.exp_pos (-(X - v).re / (5 * M)), Real.exp_pos ((X - v).im / (5 * M))]
        have hexp_abs : Real.exp (|(X - v).im| / (5 * M)) ≤ 32 := by
          rcases le_or_gt 0 (X - v).im with hge | hlt
          · rw [abs_of_nonneg hge]; linarith
          · rw [abs_of_neg hlt]; linarith
        exact (Real.le_log_iff_exp_le (by norm_num)).mpr hexp_abs
      have hre_le : |(X - v).re| ≤ 5 * M * Real.log 32 := by
        have h := (div_le_iff₀ (by positivity : (0 : ℝ) < 5 * M)).mp habs_re; linarith
      have him_le : |(X - v).im| ≤ 5 * M * Real.log 32 := by
        have h := (div_le_iff₀ (by positivity : (0 : ℝ) < 5 * M)).mp habs_im; linarith
      have hXv : ‖X - v‖ ≤ 5 * Real.sqrt 2 * M * Real.log 32 := by
        have hsq : ‖X - v‖ ^ 2 ≤ (5 * Real.sqrt 2 * M * Real.log 32) ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          have h1 : (X - v).re * (X - v).re = |(X - v).re| ^ 2 := by rw [sq_abs]; ring
          have h2 : (X - v).im * (X - v).im = |(X - v).im| ^ 2 := by rw [sq_abs]; ring
          rw [h1, h2]
          have hs1 : |(X - v).re| ^ 2 ≤ (5 * M * Real.log 32) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hre_le 2
          have hs2 : |(X - v).im| ^ 2 ≤ (5 * M * Real.log 32) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) him_le 2
          have hrt2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
          have hrew : (5 * Real.sqrt 2 * M * Real.log 32) ^ 2 = 2 * (5 * M * Real.log 32) ^ 2 := by
            linear_combination (5 * M * Real.log 32) ^ 2 * hrt2
          linarith
        have hlog32 : 0 ≤ Real.log 32 := Real.log_nonneg (by norm_num)
        nlinarith [norm_nonneg (X - v), mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 5 * Real.sqrt 2) hM.le) hlog32]
      have hFv : ‖F - v‖ ≤ (5 * Real.sqrt 2 * Real.log 32 + 1) * M := by
        have hFeq : F - v = (X - v) + z * Q := by rw [hX]; ring
        have htri : ‖F - v‖ ≤ ‖X - v‖ + ‖z * Q‖ := by rw [hFeq]; exact norm_add_le _ _
        have hzQ : ‖z * Q‖ ≤ M := by
          rw [norm_mul]
          exact le_trans (mul_le_mul_of_nonneg_left hQ_lt.le (norm_nonneg z)) hzh
        linarith
      exact ⟨hQ_lt, hXv, hFv⟩
    · exfalso; simp [Nval, hZ1] at hpos
  · intro hQpos hQle hXv_le
    have hZ_pos : 0 < ‖Z‖ := hZ_norm.symm ▸ div_pos hQpos hh
    have hZ_le : ‖Z‖ ≤ 1 / 2 := by
      rw [hZ_norm, div_le_iff₀ hh]; linarith
    have hZ_lt1 : ‖Z‖ < 1 := lt_of_le_of_lt hZ_le (by norm_num)
    have hu_ge : Real.log 2 ≤ u := by
      dsimp [u]
      have h1 := Real.log_le_log hZ_pos hZ_le
      rw [Real.log_div one_ne_zero two_ne_zero, Real.log_one, zero_sub] at h1
      linarith
    have hexp_inv : ∀ x : ℝ, x < 1 → Real.exp x ≤ (1 - x)⁻¹ := fun x hx1 => by
      have h1 := Real.add_one_le_exp (-x)
      rw [Real.exp_neg] at h1
      rw [le_inv_comm₀ (Real.exp_pos x) (sub_pos.mpr hx1)]
      linarith
    have hexp15' : Real.exp (1 / 5 : ℝ) ≤ 5 / 4 := by
      have h1 := hexp_inv (1 / 5 : ℝ) (by norm_num)
      norm_num at h1 ⊢; linarith
    have hS_le5 : S ≤ 5 := by
      have hre_le : |(X - v).re| / (5 * M) ≤ 1 / 5 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have := (Complex.abs_re_le_norm (X - v)).trans hXv_le
        linarith
      have him_le : |(X - v).im| / (5 * M) ≤ 1 / 5 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have := (Complex.abs_im_le_norm (X - v)).trans hXv_le
        linarith
      have he1 : Real.exp ((X - v).re / (5 * M)) ≤ 5 / 4 :=
        (Real.exp_le_exp.mpr (le_trans (div_le_div_of_nonneg_right (le_abs_self _) (by positivity)) hre_le)).trans hexp15'
      have he2 : Real.exp (-(X - v).re / (5 * M)) ≤ 5 / 4 :=
        (Real.exp_le_exp.mpr (le_trans (div_le_div_of_nonneg_right (neg_le_abs _) (by positivity)) hre_le)).trans hexp15'
      have he3 : Real.exp ((X - v).im / (5 * M)) ≤ 5 / 4 :=
        (Real.exp_le_exp.mpr (le_trans (div_le_div_of_nonneg_right (le_abs_self _) (by positivity)) him_le)).trans hexp15'
      have he4 : Real.exp (-(X - v).im / (5 * M)) ≤ 5 / 4 :=
        (Real.exp_le_exp.mpr (le_trans (div_le_div_of_nonneg_right (neg_le_abs _) (by positivity)) him_le)).trans hexp15'
      change Real.exp ((X - v).re / (5 * M)) + Real.exp (-(X - v).re / (5 * M)) +
        Real.exp ((X - v).im / (5 * M)) + Real.exp (-(X - v).im / (5 * M)) ≤ 5
      linarith
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have h1 := hexp_inv (1 / 2 : ℝ) (by norm_num)
      norm_num at h1 ⊢; exact h1
    dsimp [Nval]
    simp only [hZ_lt1, ↓reduceIte]
    refine le_trans ?_ (le_max_left _ _)
    have hS_nn : 0 ≤ S := by dsimp [S]; positivity
    have h1mZ_nn : 0 ≤ u + 1 - ‖Z‖ := by linarith
    have hmul : (u + 1 - ‖Z‖) / 32 * S ≤ (u + 1) / 32 * 5 := by
      nlinarith
    linarith

/-! ### Part 3: Theorem 1.2 Step 2 — Holomorphic Function With Linear Real Part on a Half-Disc -/

/-- If `l : ℂ → ℂ` is holomorphic on a connected open set `Ω` containing `0`, `l 0 = 0`, and
    `(l z).re = (c * z).re` for all `z` in a nonempty open subset `U ⊆ Ω`, then `l z = c * z`
    for ALL `z ∈ Ω`! (Used in Theorem 1.2 Step 2 to deduce `l(z) = -z / A` from ACF saturation.) -/
theorem eq_linear_of_re_eq_on_open {Ω U : Set ℂ} (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω)
    (hU : IsOpen U) (hUne : U.Nonempty) (hUΩ : U ⊆ Ω)
    {l : ℂ → ℂ} (hl : DifferentiableOn ℂ l Ω) (hl0 : l 0 = 0) (h0Ω : (0 : ℂ) ∈ Ω)
    {c : ℂ} (hre : ∀ z ∈ U, (l z).re = (c * z).re) :
    ∀ z ∈ Ω, l z = c * z := by
  let g : ℂ → ℂ := fun z => l z - c * z
  have hg_diff : DifferentiableOn ℂ g Ω := hl.sub ((differentiableOn_const c).mul differentiableOn_id)
  have hg_re0 : ∀ z ∈ U, (g z).re = 0 := fun z hz => by
    dsimp [g]; rw [hre z hz, sub_self]
  -- On open `U`, `g` has constant real part `0`, so `deriv g z = 0` for all `z ∈ U` (Cauchy–Riemann)!
  have hdg0 : ∀ z ∈ U, deriv g z = 0 := by
    intro z hz
    have hgd := (hg_diff.differentiableAt (hΩ.mem_nhds (hUΩ hz))).hasDerivAt
    have hdir : ∀ v : ℂ, (deriv g z * v).re = 0 := by
      intro v
      have hline : HasDerivAt (fun t : ℝ => g (z + (t : ℂ) * v)) (deriv g z * v) 0 := by
        have h1 : HasDerivAt (fun u : ℂ => z + u * v) v (0 : ℂ) := by
          simpa using ((hasDerivAt_id' (0 : ℂ)).mul_const v).const_add z
        have hgd' : HasDerivAt g (deriv g z) (z + (0 : ℂ) * v) := by simpa using hgd
        have h2 := (hgd'.comp (0 : ℂ) h1).comp_ofReal
        simpa [Function.comp_def, mul_zero, add_zero] using h2
      have hre_d : HasDerivAt (fun t : ℝ => (g (z + (t : ℂ) * v)).re) (deriv g z * v).re 0 := by
        simpa [Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hline
      have hev : (fun t : ℝ => (g (z + (t : ℂ) * v)).re) =ᶠ[𝓝 (0 : ℝ)] fun _ => 0 := by
        have hc : Continuous (fun t : ℝ => z + (t : ℂ) * v) :=
          continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
        have ht : Tendsto (fun t : ℝ => z + (t : ℂ) * v) (𝓝 (0 : ℝ)) (𝓝 z) := by
          simpa using hc.tendsto 0
        exact (ht.eventually (hU.mem_nhds hz)).mono (fun t ht => hg_re0 _ ht)
      have h0d : HasDerivAt (fun t : ℝ => (g (z + (t : ℂ) * v)).re) 0 0 :=
        (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev
      exact hre_d.unique h0d
    apply Complex.ext
    · simpa using hdir 1
    · have := hdir Complex.I; simp [Complex.zero_im] at this ⊢; linarith
  -- By identity theorem on connected open `Ω`, `deriv g ≡ 0` on `Ω`, hence `g ≡ g 0 = 0` on `Ω`!
  rcases hUne with ⟨z₀, hz₀⟩
  have hdg_all : ∀ z ∈ Ω, deriv g z = 0 := by
    have hfreq : ∀ᶠ z in 𝓝 z₀, deriv g z = 0 :=
      Filter.eventually_of_mem (hU.mem_nhds hz₀) hdg0
    exact (hg_diff.analyticOnNhd hΩ).deriv.eqOn_of_preconnected_of_eventuallyEq
      analyticOnNhd_const hΩc (hUΩ hz₀) hfreq
  have hg_const : ∀ z ∈ Ω, g z = g 0 := by
    have hzero_d : ∀ z ∈ Ω, HasDerivAt g 0 z := fun z hz => by
      have h1 := (hg_diff.differentiableAt (hΩ.mem_nhds hz)).hasDerivAt
      rwa [hdg_all z hz] at h1
    -- Open-connected constancy via real-segment FTC on each ball in `Ω`:
    have h1 : IsOpen (Ω ∩ {w | g w = g 0}) := by
      rw [isOpen_iff_mem_nhds]
      rintro w ⟨hwΩ, hweq⟩
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hΩ.mem_nhds hwΩ)
      filter_upwards [Metric.ball_mem_nhds w hr] with u hu
      refine ⟨hball hu, ?_⟩
      have hseg : ∀ t ∈ Set.uIcc (0 : ℝ) 1, w + (t : ℂ) * (u - w) ∈ Metric.ball w r := by
        intro t ht
        rw [Set.uIcc_of_le zero_le_one] at ht
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg ht.1]
        have huw : ‖u - w‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hu
        nlinarith [norm_nonneg (u - w), ht.2]
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ => g (w + (s : ℂ) * (u - w))) 0 t := fun t ht => by
        have hlin : HasDerivAt (fun x : ℂ => w + x * (u - w)) (u - w) (t : ℂ) := by
          simpa using ((hasDerivAt_id' (t : ℂ)).mul_const (u - w)).const_add w
        simpa [Function.comp_def] using ((hzero_d _ (hball (hseg t ht))).comp (t : ℂ) hlin).comp_ofReal
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv intervalIntegrable_const
      simp only [intervalIntegral.integral_zero, Complex.ofReal_one, one_mul, add_sub_cancel,
        Complex.ofReal_zero, zero_mul, add_zero] at hftc
      exact (sub_eq_zero.mp hftc.symm).trans hweq
    have h2 : IsOpen (Ω ∩ {w | g w ≠ g 0}) := by
      rw [isOpen_iff_mem_nhds]
      rintro w ⟨hwΩ, hwne⟩
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hΩ.mem_nhds hwΩ)
      filter_upwards [Metric.ball_mem_nhds w hr] with u hu
      refine ⟨hball hu, fun heq => hwne ?_⟩
      have hseg : ∀ t ∈ Set.uIcc (0 : ℝ) 1, w + (t : ℂ) * (u - w) ∈ Metric.ball w r := by
        intro t ht
        rw [Set.uIcc_of_le zero_le_one] at ht
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg ht.1]
        have huw : ‖u - w‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hu
        nlinarith [norm_nonneg (u - w), ht.2]
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ => g (w + (s : ℂ) * (u - w))) 0 t := fun t ht => by
        have hlin : HasDerivAt (fun x : ℂ => w + x * (u - w)) (u - w) (t : ℂ) := by
          simpa using ((hasDerivAt_id' (t : ℂ)).mul_const (u - w)).const_add w
        simpa [Function.comp_def] using ((hzero_d _ (hball (hseg t ht))).comp (t : ℂ) hlin).comp_ofReal
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv intervalIntegrable_const
      simp only [intervalIntegral.integral_zero, Complex.ofReal_one, one_mul, add_sub_cancel,
        Complex.ofReal_zero, zero_mul, add_zero] at hftc
      exact (sub_eq_zero.mp hftc.symm).symm.trans heq
    intro z hz
    by_contra hne
    have hcov : Ω ⊆ (Ω ∩ {w | g w = g 0}) ∪ (Ω ∩ {w | g w ≠ g 0}) :=
      fun w hw => by by_cases h : g w = g 0 <;> simp [hw, h]
    obtain ⟨w, _, ⟨_, hweq⟩, ⟨_, hwne⟩⟩ :=
      hΩc _ _ h1 h2 hcov ⟨0, h0Ω, h0Ω, rfl⟩ ⟨z, hz, hz, hne⟩
    exact hwne hweq
  intro z hz
  have hg0 : g 0 = 0 := by simp [g, hl0]
  exact sub_eq_zero.mp ((hg_const z hz).trans hg0)

end DualSmale.Proofs
end
end
