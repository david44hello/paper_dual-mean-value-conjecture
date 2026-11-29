/-
DualSmale — tail and Section 6 assemblies: Proposition 3.2(b) uniform integrability tail,
Proposition 6.1 full contradiction assembly, and Theorem 1.1 Fourier upper-bound assembly.
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import DualSmale.Defs.Basic
public import DualSmale.Proofs.AffineAndEquality
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

noncomputable section

namespace DualSmale.Proofs

open DualSmale Polynomial Filter Set
open scoped Topology BigOperators Classical

/-! ### Part 1: Proposition 3.2(b) Uniform Integrability Tail Bound -/

/-- Proposition 3.2(b) uniform integrability tail bound on `n⁻¹ ∑_{y_j ≤ t} (-log y_j)`
    deduced from `eq:radial-tail`. -/
theorem prop_3_2_uniform_integrability_tail (d : ℕ) (hd : 2 ≤ d)
    (P : ℂ[X]) (hP : IsNormalized d P) (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1 / 2)
    (hTail : ∀ s : ℝ, 0 < s →
      let R := maxCritRadius P
      let X := (d : ℝ) * dualSmaleD0 P
      ((criticalCopies P).map (fun c => logPos (s / (‖c‖ / R)))).sum ≤
        Real.log (X / ((d : ℝ) * s)) + (d : ℝ) * Real.sqrt (8 * s)) :
    let R := maxCritRadius P
    let X := (d : ℝ) * dualSmaleD0 P
    let n : ℝ := ((d - 1 : ℕ) : ℝ)
    n⁻¹ * (((criticalCopies P).filter (fun c => ‖c‖ / R ≤ t)).map
      (fun c => -Real.log (‖c‖ / R))).sum ≤
      n⁻¹ * (Real.log (X / ((d : ℝ) * t)) + (d : ℝ) * Real.sqrt (8 * t)) +
      (Real.log (1 / t) / Real.log 2) *
        (n⁻¹ * (Real.log (X / ((d : ℝ) * (2 * t))) + (d : ℝ) * Real.sqrt (16 * t))) := by
  dsimp only
  set R : ℝ := maxCritRadius P
  set Xv : ℝ := (d : ℝ) * dualSmaleD0 P
  set n : ℝ := ((d - 1 : ℕ) : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr (by omega)
  have hP'_ne : P.derivative ≠ 0 := derivative_ne_zero_of_natDegree hd hP.1
  have hcrit_pos : ∀ c ∈ criticalCopies P, 0 < ‖c‖ := by
    intro c hc
    have hc_ne0 : c ≠ 0 := by
      intro h0; subst h0
      have hr : P.derivative.eval 0 = 0 := (Polynomial.mem_roots hP'_ne).mp hc
      rw [hP.2.2] at hr
      exact one_ne_zero hr
    exact norm_pos_iff.mpr hc_ne0
  have hR_pos : 0 < R := by
    have hset := criticalPoints_eq_coe_finset hd hP.1
    have hne : (criticalPointFinset P).Nonempty := criticalPointFinset_nonempty hd hP.1
    obtain ⟨c₀, hc₀_mem, hc₀_max⟩ :=
      Finset.exists_max_image (criticalPointFinset P) (fun c : ℂ => ‖c‖) hne
    have hc₀S : c₀ ∈ criticalPoints P := by rw [hset]; exact hc₀_mem
    have hgr : IsGreatest ((fun c : ℂ => ‖c‖) '' criticalPoints P) ‖c₀‖ :=
      ⟨⟨c₀, hc₀S, rfl⟩, by rintro _ ⟨c, hc, rfl⟩; rw [hset] at hc; exact hc₀_max c hc⟩
    have hsup : R = ‖c₀‖ := hgr.csSup_eq
    rw [hsup]
    exact hcrit_pos c₀ (Multiset.mem_toFinset.mp hc₀_mem)
  set S : Multiset ℂ := (criticalCopies P).filter (fun c => ‖c‖ / R ≤ t)
  have hlogPos_nn : ∀ x : ℝ, 0 ≤ logPos x := fun x => le_max_left 0 _
  -- Step 1: Decompose -log(‖c‖ / R) = logPos(t / (‖c‖ / R)) + log(1 / t) on S
  have hdecomp_sum :
      (S.map (fun c => -Real.log (‖c‖ / R))).sum =
        (S.map (fun c => logPos (t / (‖c‖ / R)))).sum + (S.card : ℝ) * Real.log (1 / t) := by
    have hterm : ∀ c ∈ S,
        -Real.log (‖c‖ / R) = logPos (t / (‖c‖ / R)) + Real.log (1 / t) := by
      intro c hc
      rcases Multiset.mem_filter.mp hc with ⟨hc_root, hc_le⟩
      have hy_pos : 0 < ‖c‖ / R := div_pos (hcrit_pos c hc_root) hR_pos
      have hge1 : 1 ≤ t / (‖c‖ / R) := (one_le_div hy_pos).mpr hc_le
      have hlp : logPos (t / (‖c‖ / R)) = Real.log (t / (‖c‖ / R)) :=
        max_eq_right (Real.log_nonneg hge1)
      rw [hlp, Real.log_div (ne_of_gt ht0) (ne_of_gt hy_pos),
        Real.log_div one_ne_zero (ne_of_gt ht0), Real.log_one]
      ring
    have hmap : S.map (fun c => -Real.log (‖c‖ / R)) =
        S.map (fun c => logPos (t / (‖c‖ / R)) + Real.log (1 / t)) :=
      Multiset.map_congr rfl hterm
    rw [hmap, Multiset.sum_map_add, Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul]
  -- Step 2: Filter sum ≤ full sum for any nonnegative function
  have hfilter_le : ∀ f : ℂ → ℝ, (∀ c, 0 ≤ f c) →
      (S.map f).sum ≤ ((criticalCopies P).map f).sum := by
    intro f hf
    have hsplit := (Multiset.filter_add_not (fun c : ℂ => ‖c‖ / R ≤ t) (criticalCopies P)).symm
    conv_rhs => rw [hsplit, Multiset.map_add, Multiset.sum_add]
    have hrest : 0 ≤ (((criticalCopies P).filter (fun c => ¬ ‖c‖ / R ≤ t)).map f).sum := by
      apply Multiset.sum_nonneg
      intro y hy
      rcases Multiset.mem_map.mp hy with ⟨c, _, rfl⟩
      exact hf c
    linarith
  have hpart1 :
      (S.map (fun c => logPos (t / (‖c‖ / R)))).sum ≤
        Real.log (Xv / ((d : ℝ) * t)) + (d : ℝ) * Real.sqrt (8 * t) :=
    le_trans (hfilter_le _ (fun c => hlogPos_nn _)) (hTail t ht0)
  -- Step 3: Bound S.card * log 2 ≤ Tail(2 * t)
  have hpart2_raw :
      (S.card : ℝ) * Real.log 2 ≤
        Real.log (Xv / ((d : ℝ) * (2 * t))) + (d : ℝ) * Real.sqrt (16 * t) := by
    have hterm : ∀ c ∈ S, Real.log 2 ≤ logPos ((2 * t) / (‖c‖ / R)) := by
      intro c hc
      rcases Multiset.mem_filter.mp hc with ⟨hc_root, hc_le⟩
      have hy_pos : 0 < ‖c‖ / R := div_pos (hcrit_pos c hc_root) hR_pos
      have hge2 : 2 ≤ (2 * t) / (‖c‖ / R) := by
        rw [le_div_iff₀ hy_pos]
        linarith
      exact le_trans (Real.log_le_log (by norm_num) hge2) (le_max_right 0 _)
    have hsum1 : (S.card : ℝ) * Real.log 2 ≤ (S.map (fun c => logPos ((2 * t) / (‖c‖ / R)))).sum := by
      have h := Multiset.sum_map_le_sum_map (fun _ => Real.log 2)
        (fun c => logPos ((2 * t) / (‖c‖ / R))) hterm
      simpa [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul] using h
    have htail2 := hTail (2 * t) (by positivity)
    have h16 : 8 * (2 * t) = 16 * t := by ring
    rw [h16] at htail2
    exact le_trans hsum1 (le_trans (hfilter_le _ (fun c => hlogPos_nn _)) htail2)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog1t_nn : 0 ≤ Real.log (1 / t) := Real.log_nonneg ((one_le_div ht0).mpr (by linarith))
  have hpart2 :
      (S.card : ℝ) * Real.log (1 / t) ≤
        (Real.log (1 / t) / Real.log 2) *
          (Real.log (Xv / ((d : ℝ) * (2 * t))) + (d : ℝ) * Real.sqrt (16 * t)) := by
    have hmul := mul_le_mul_of_nonneg_left hpart2_raw (div_nonneg hlog1t_nn (le_of_lt hlog2_pos))
    have hLHS : (Real.log (1 / t) / Real.log 2) * ((S.card : ℝ) * Real.log 2) =
        (S.card : ℝ) * Real.log (1 / t) := by
      field_simp [ne_of_gt hlog2_pos]
    linarith
  -- Multiply combined bound by n⁻¹ > 0
  have hcomb :
      (S.map (fun c => -Real.log (‖c‖ / R))).sum ≤
        (Real.log (Xv / ((d : ℝ) * t)) + (d : ℝ) * Real.sqrt (8 * t)) +
        (Real.log (1 / t) / Real.log 2) *
          (Real.log (Xv / ((d : ℝ) * (2 * t))) + (d : ℝ) * Real.sqrt (16 * t)) := by
    rw [hdecomp_sum]
    linarith
  have hfinal := mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr (le_of_lt hn_pos))
  linarith

/-! ### Part 2: Proposition 6.1 Full Contradiction Assembly -/

/-- Proposition 6.1 full contradiction assembly: combining `eq:inner-real-gain`,
    `T² ≤ k (V + k / a²)`, and the Beta-series secant lower bound contradicts weak failure
    `d |I| ≤ 1` when `k = o(log(c N r))`. -/
theorem prop_6_1_full_contradiction_assembly
    (a c c' C C_v C_e : ℝ) (ha : 0 < a) (hc : 0 < c) (hc' : 0 < c')
    (N k : ℕ → ℕ) (r V T v α_norm I_norm : ℕ → ℝ)
    (hN_pos : ∀ᶠ m in atTop, 0 < N m)
    (hk_pos : ∀ᶠ m in atTop, 1 ≤ k m)
    (hr_pos : ∀ᶠ m in atTop, 0 < r m)
    (hV_nonneg : ∀ m, 0 ≤ V m)
    (hNr_inf : Tendsto (fun m => (N m : ℝ) * r m) atTop atTop)
    (hk_olog : Tendsto (fun m => (k m : ℝ) / Real.log (c * (N m : ℝ) * r m)) atTop (𝓝 0))
    (hk_oN : Tendsto (fun m => (k m : ℝ) / (N m : ℝ)) atTop (𝓝 0))
    (hv_nonneg : ∀ m, 0 ≤ v m)
    (hv_zero : Tendsto v atTop (𝓝 0))
    (hα : ∀ᶠ m in atTop, 1 ≤ α_norm m)
    (hT2 : ∀ᶠ m in atTop, (T m) ^ 2 ≤ (k m : ℝ) * (V m + (k m : ℝ) / a ^ 2))
    (hI_lower : ∀ᶠ m in atTop,
      α_norm m * (1 + ((k m : ℝ) / 4 + (V m / (N m : ℝ)) * (Real.log (c * (N m : ℝ) * r m) - (k m : ℝ))) / (N m : ℝ)
        - C * (T m) ^ 2 / ((N m : ℝ) ^ 2))
        - C_v * v m / (N m : ℝ) - C_e * Real.exp (-c' * (N m : ℝ)) ≤
      ((N m + k m + 1 : ℕ) : ℝ) * I_norm m)
    (hweak : ∀ᶠ m in atTop, ((N m + k m + 1 : ℕ) : ℝ) * I_norm m ≤ 1) :
    False := by
  have _ := hr_pos
  set Cpos : ℝ := max 0 C
  set Cvpos : ℝ := max 0 C_v
  set Cepos : ℝ := max 0 C_e
  have hCpos_nn : 0 ≤ Cpos := le_max_left 0 C
  have hCvpos_nn : 0 ≤ Cvpos := le_max_left 0 C_v
  have hCepos_nn : 0 ≤ Cepos := le_max_left 0 C_e
  -- N m → ∞ since 1 / N m ≤ k m / N m → 0
  have hN_inf : Tendsto (fun m => (N m : ℝ)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    set ε : ℝ := 1 / (max B 1 + 1)
    have hε : 0 < ε := by dsimp [ε]; positivity
    have hsmall : ∀ᶠ m in atTop, (k m : ℝ) / (N m : ℝ) < ε :=
      hk_oN.eventually (Iio_mem_nhds hε)
    obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (hN_pos.and (hk_pos.and hsmall))
    refine ⟨M₀, fun m hm => ?_⟩
    obtain ⟨hNm, hkm, hlt⟩ := hM₀ m hm
    have hNR_pos : (0 : ℝ) < (N m : ℝ) := Nat.cast_pos.mpr hNm
    have hkR_ge1 : (1 : ℝ) ≤ (k m : ℝ) := Nat.one_le_cast.mpr hkm
    have h1 : 1 / (N m : ℝ) < ε := lt_of_le_of_lt (div_le_div_of_nonneg_right hkR_ge1 (le_of_lt hNR_pos)) hlt
    have h2 : 1 < ε * (N m : ℝ) := (div_lt_iff₀ hNR_pos).mp h1
    have h3 : max B 1 + 1 < (N m : ℝ) := by
      dsimp [ε] at h2
      have hpos : 0 < max B 1 + 1 := by positivity
      have := (lt_div_iff₀ hpos).mp (by rwa [one_div_mul_eq_div] at h2)
      linarith
    linarith [le_max_left B 1]
  -- log(c * N m * r m) → ∞
  have hlog_pos : ∀ᶠ m in atTop, 1 < Real.log (c * (N m : ℝ) * r m) := by
    have h1 : ∀ᶠ m in atTop, (Real.exp 1) / c < (N m : ℝ) * r m :=
      hNr_inf.eventually (Filter.eventually_gt_atTop (Real.exp 1 / c))
    filter_upwards [h1] with m hm
    have hprod : Real.exp 1 < c * (N m : ℝ) * r m := by
      have := (div_lt_iff₀ hc).mp hm
      linarith
    have hlog := Real.log_lt_log (Real.exp_pos 1) hprod
    rwa [Real.log_exp] at hlog
  -- Eventually (1 + Cpos) * k m ≤ log(c * N m * r m)
  have h1C_pos : 0 < 1 + Cpos := by linarith
  have hk_le_log : ∀ᶠ m in atTop, (1 + Cpos) * (k m : ℝ) ≤ Real.log (c * (N m : ℝ) * r m) := by
    have hsmall : ∀ᶠ m in atTop, (k m : ℝ) / Real.log (c * (N m : ℝ) * r m) < 1 / (1 + Cpos) :=
      hk_olog.eventually (Iio_mem_nhds (by positivity))
    filter_upwards [hlog_pos, hsmall] with m hL hlt
    have hL_pos : 0 < Real.log (c * (N m : ℝ) * r m) := by linarith
    have h1 := (div_lt_iff₀ hL_pos).mp hlt
    have h2 := mul_lt_mul_of_pos_left h1 h1C_pos
    have h3 : (1 + Cpos) * (1 / (1 + Cpos) * Real.log (c * (N m : ℝ) * r m)) =
        Real.log (c * (N m : ℝ) * r m) := by field_simp [ne_of_gt h1C_pos]
    linarith
  -- Eventually (Cpos / a^2) * (k m / N m) ≤ 1 / 8
  have hkN_small : ∀ᶠ m in atTop, (Cpos / a ^ 2) * ((k m : ℝ) / (N m : ℝ)) ≤ 1 / 8 := by
    have hbound : 0 < (1 / 8 : ℝ) / (Cpos / a ^ 2 + 1) := by positivity
    have hsmall : ∀ᶠ m in atTop, (k m : ℝ) / (N m : ℝ) < (1 / 8 : ℝ) / (Cpos / a ^ 2 + 1) :=
      hk_oN.eventually (Iio_mem_nhds hbound)
    filter_upwards [hsmall] with m hlt
    have hden_pos : 0 < Cpos / a ^ 2 + 1 := by positivity
    have h1 : (Cpos / a ^ 2 + 1) * ((k m : ℝ) / (N m : ℝ)) < 1 / 8 := by
      have := (lt_div_iff₀ hden_pos).mp hlt
      linarith
    have hknn : 0 ≤ (k m : ℝ) / (N m : ℝ) := by positivity
    nlinarith
  -- Eventually Cvpos * v m < 1 / 32
  have hv_small : ∀ᶠ m in atTop, Cvpos * v m < 1 / 32 := by
    have hbound : 0 < (1 / 32 : ℝ) / (Cvpos + 1) := by positivity
    have hsmall : ∀ᶠ m in atTop, v m < (1 / 32 : ℝ) / (Cvpos + 1) :=
      hv_zero.eventually (Iio_mem_nhds hbound)
    filter_upwards [hsmall] with m hlt
    have hden_pos : 0 < Cvpos + 1 := by positivity
    have h1 : (Cvpos + 1) * v m < 1 / 32 := by
      have := (lt_div_iff₀ hden_pos).mp hlt
      linarith
    nlinarith [hv_nonneg m]
  -- Eventually Cepos * N m * exp(-c' * N m) < 1 / 32
  have hexp_small : ∀ᶠ m in atTop, Cepos * (N m : ℝ) * Real.exp (-c' * (N m : ℝ)) < 1 / 32 := by
    set M_N : ℝ := 64 * (Cepos + 1) / c' ^ 2 + 1
    have hN_big : ∀ᶠ m in atTop, M_N < (N m : ℝ) :=
      hN_inf.eventually (Filter.eventually_gt_atTop M_N)
    filter_upwards [hN_pos, hN_big] with m hNm hbig
    have hNR_pos : (0 : ℝ) < (N m : ℝ) := Nat.cast_pos.mpr hNm
    have hx_pos : 0 < c' * (N m : ℝ) := mul_pos hc' hNR_pos
    have hexp_bound : Real.exp (-c' * (N m : ℝ)) ≤ 2 / (c' * (N m : ℝ)) ^ 2 := by
      have hsum := Real.sum_le_exp_of_nonneg (le_of_lt hx_pos) 3
      have hmem : 2 ∈ Finset.range 3 := Finset.mem_range.mpr (by norm_num)
      have hterm : (c' * (N m : ℝ)) ^ 2 / ((Nat.factorial 2 : ℕ) : ℝ) ≤
          ∑ j ∈ Finset.range 3, (c' * (N m : ℝ)) ^ j / (j.factorial : ℝ) :=
        Finset.single_le_sum (f := fun j : ℕ => (c' * (N m : ℝ)) ^ j / (j.factorial : ℝ))
          (fun j _ => by positivity) hmem
      have hle : (c' * (N m : ℝ)) ^ 2 / 2 ≤ Real.exp (c' * (N m : ℝ)) := by
        have : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num [Nat.factorial]
        rw [← this]
        exact le_trans hterm hsum
      have hrew : -c' * (N m : ℝ) = -(c' * (N m : ℝ)) := by ring
      rw [hrew, Real.exp_neg]
      have hinv := inv_anti₀ (by positivity : 0 < (c' * (N m : ℝ)) ^ 2 / 2) hle
      simpa [inv_div] using hinv
    have hstep1 : Cepos * (N m : ℝ) * Real.exp (-c' * (N m : ℝ)) ≤
        Cepos * (N m : ℝ) * (2 / (c' * (N m : ℝ)) ^ 2) :=
      mul_le_mul_of_nonneg_left hexp_bound (by positivity)
    have hstep2 : Cepos * (N m : ℝ) * (2 / (c' * (N m : ℝ)) ^ 2) =
        2 * Cepos / (c' ^ 2 * (N m : ℝ)) := by
      field_simp [ne_of_gt hc', ne_of_gt hNR_pos]
    have hstep3 : 2 * Cepos / (c' ^ 2 * (N m : ℝ)) < 1 / 32 := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 : 64 * (Cepos + 1) / c' ^ 2 < (N m : ℝ) := by dsimp [M_N] at hbig; linarith
      have h2 := (div_lt_iff₀ (by positivity : 0 < c' ^ 2)).mp h1
      linarith
    linarith
  -- Combine all eventually-true bounds at a single index m
  have hall := hN_pos.and (hk_pos.and (hα.and (hT2.and (hI_lower.and (hweak.and
    (hk_le_log.and (hkN_small.and (hv_small.and hexp_small))))))))
  obtain ⟨m, hNm, hkm, hαm, hT2m, hIm, hwm, hlogm, hkNm, hvm, hexpm⟩ := hall.exists
  have hNR_pos : (0 : ℝ) < (N m : ℝ) := Nat.cast_pos.mpr hNm
  have hkR_ge1 : (1 : ℝ) ≤ (k m : ℝ) := Nat.one_le_cast.mpr hkm
  have hVm_nn : 0 ≤ V m := hV_nonneg m
  have hCT2 : C * (T m) ^ 2 ≤ Cpos * (k m : ℝ) * V m + (Cpos / a ^ 2) * (k m : ℝ) ^ 2 := by
    have h1 : C * (T m) ^ 2 ≤ Cpos * (T m) ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_right 0 C) (sq_nonneg _)
    have h2 : Cpos * (T m) ^ 2 ≤ Cpos * ((k m : ℝ) * (V m + (k m : ℝ) / a ^ 2)) :=
      mul_le_mul_of_nonneg_left hT2m hCpos_nn
    have h3 : Cpos * ((k m : ℝ) * (V m + (k m : ℝ) / a ^ 2)) =
        Cpos * (k m : ℝ) * V m + (Cpos / a ^ 2) * (k m : ℝ) ^ 2 := by ring
    linarith
  have hbracket :
      1 + 1 / (8 * (N m : ℝ)) ≤
        1 + ((k m : ℝ) / 4 + (V m / (N m : ℝ)) * (Real.log (c * (N m : ℝ) * r m) - (k m : ℝ))) / (N m : ℝ)
          - C * (T m) ^ 2 / ((N m : ℝ) ^ 2) := by
    have hdiv_CT2 :
        C * (T m) ^ 2 / ((N m : ℝ) ^ 2) ≤
          (Cpos * (k m : ℝ) * V m + (Cpos / a ^ 2) * (k m : ℝ) ^ 2) / ((N m : ℝ) ^ 2) :=
      div_le_div_of_nonneg_right hCT2 (sq_nonneg _)
    have hsplit :
        ((k m : ℝ) / 4 + (V m / (N m : ℝ)) * (Real.log (c * (N m : ℝ) * r m) - (k m : ℝ))) / (N m : ℝ) -
          (Cpos * (k m : ℝ) * V m + (Cpos / a ^ 2) * (k m : ℝ) ^ 2) / ((N m : ℝ) ^ 2) =
        ((k m : ℝ) / (N m : ℝ)) * (1 / 4 - (Cpos / a ^ 2) * ((k m : ℝ) / (N m : ℝ))) +
          (V m / (N m : ℝ) ^ 2) * (Real.log (c * (N m : ℝ) * r m) - (1 + Cpos) * (k m : ℝ)) := by
      field_simp [ne_of_gt hNR_pos]
      ring
    have htermV : 0 ≤ (V m / (N m : ℝ) ^ 2) * (Real.log (c * (N m : ℝ) * r m) - (1 + Cpos) * (k m : ℝ)) :=
      mul_nonneg (by positivity) (by linarith)
    have htermk : 1 / (8 * (N m : ℝ)) ≤
        ((k m : ℝ) / (N m : ℝ)) * (1 / 4 - (Cpos / a ^ 2) * ((k m : ℝ) / (N m : ℝ))) := by
      have h1 : (1 / 8 : ℝ) ≤ 1 / 4 - (Cpos / a ^ 2) * ((k m : ℝ) / (N m : ℝ)) := by linarith
      have h2 : 1 / (N m : ℝ) ≤ (k m : ℝ) / (N m : ℝ) :=
        div_le_div_of_nonneg_right hkR_ge1 (le_of_lt hNR_pos)
      have h3 : (1 / (N m : ℝ)) * (1 / 8) ≤
          ((k m : ℝ) / (N m : ℝ)) * (1 / 4 - (Cpos / a ^ 2) * ((k m : ℝ) / (N m : ℝ))) :=
        mul_le_mul h2 h1 (by norm_num) (by positivity)
      have hrew : (1 / (N m : ℝ)) * (1 / 8) = 1 / (8 * (N m : ℝ)) := by ring
      linarith
    linarith
  have hα_mul :
      1 + 1 / (8 * (N m : ℝ)) ≤
        α_norm m * (1 + ((k m : ℝ) / 4 + (V m / (N m : ℝ)) * (Real.log (c * (N m : ℝ) * r m) - (k m : ℝ))) / (N m : ℝ)
          - C * (T m) ^ 2 / ((N m : ℝ) ^ 2)) := by
    have hpos : 0 ≤ 1 + 1 / (8 * (N m : ℝ)) := by positivity
    calc
      1 + 1 / (8 * (N m : ℝ)) = 1 * (1 + 1 / (8 * (N m : ℝ))) := (one_mul _).symm
      _ ≤ α_norm m * (1 + 1 / (8 * (N m : ℝ))) := mul_le_mul_of_nonneg_right hαm hpos
      _ ≤ _ := mul_le_mul_of_nonneg_left hbracket (by linarith)
  have hCv_term : C_v * v m / (N m : ℝ) < 1 / (32 * (N m : ℝ)) := by
    have h1 : C_v * v m ≤ Cvpos * v m := mul_le_mul_of_nonneg_right (le_max_right 0 C_v) (hv_nonneg m)
    have h2 : C_v * v m / (N m : ℝ) < (1 / 32) / (N m : ℝ) :=
      div_lt_div_of_pos_right (lt_of_le_of_lt h1 hvm) hNR_pos
    have h3 : (1 / 32 : ℝ) / (N m : ℝ) = 1 / (32 * (N m : ℝ)) := by ring
    linarith
  have hCe_term : C_e * Real.exp (-c' * (N m : ℝ)) < 1 / (32 * (N m : ℝ)) := by
    have h1 : C_e * Real.exp (-c' * (N m : ℝ)) ≤ Cepos * Real.exp (-c' * (N m : ℝ)) :=
      mul_le_mul_of_nonneg_right (le_max_right 0 C_e) (le_of_lt (Real.exp_pos _))
    have h2 : Cepos * Real.exp (-c' * (N m : ℝ)) < 1 / (32 * (N m : ℝ)) := by
      rw [lt_div_iff₀ (by positivity : 0 < 32 * (N m : ℝ))]
      linarith
    linarith
  have hpos_gap : 0 < 1 / (16 * (N m : ℝ)) := by positivity
  have hrew_gap : 1 / (8 * (N m : ℝ)) - 1 / (32 * (N m : ℝ)) - 1 / (32 * (N m : ℝ)) =
      1 / (16 * (N m : ℝ)) := by ring
  linarith

/-! ### Part 3: Section 6.3 Theorem 1.1 Fourier Upper-Bound Assembly -/

/-- Theorem 1.1 Section 6.3 Fourier upper-bound assembly: combining `u₁² + u₂² ≤ (R cos ϑ - L)²`
    with term bounds (i)–(iv) yields `∫₀^{2π} (u₁² + u₂²) dϑ ≤ π R² (1 + (3/2 + C ϱ₁ + ε) k / N)`. -/
theorem thm_1_1_fourier_upper_bound_assembly
    (R : ℝ) (hR : 0 < R) (N k_in k_out : ℕ) (hN : 0 < N)
    (u₁ u₂ L L_Ψ : ℝ → ℝ) (z_log : Fin (k_in + k_out) → ℝ → ℝ)
    (c_const C_Ψ C_in ϱ₁ ε_sq ε_Ψ ε_in ε_out : ℝ)
    (hdom : ∀ θ ∈ Set.Icc 0 (2 * Real.pi),
      u₁ θ ^ 2 + u₂ θ ^ 2 ≤ (R * Real.cos θ - L θ) ^ 2)
    (hdecomp : ∀ θ ∈ Set.Icc 0 (2 * Real.pi),
      L θ = c_const + (∑ i : Fin (k_in + k_out), z_log i θ) + L_Ψ θ)
    (hint_u : IntervalIntegrable (fun θ => u₁ θ ^ 2 + u₂ θ ^ 2) MeasureTheory.volume 0 (2 * Real.pi))
    (hint_L : IntervalIntegrable L MeasureTheory.volume 0 (2 * Real.pi))
    (hint_L2 : IntervalIntegrable (fun θ => L θ ^ 2) MeasureTheory.volume 0 (2 * Real.pi))
    (hint_LΨ : IntervalIntegrable (fun θ => Real.cos θ * L_Ψ θ) MeasureTheory.volume 0 (2 * Real.pi))
    (hint_z : ∀ i, IntervalIntegrable (fun θ => Real.cos θ * z_log i θ) MeasureTheory.volume 0 (2 * Real.pi))
    (hsq : (∫ θ in (0 : ℝ)..(2 * Real.pi), L θ ^ 2) ≤
      Real.pi * R ^ 2 * ε_sq * (((k_in + k_out : ℕ) : ℝ) / (N : ℝ)))
    (hΨ : -2 * R * (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ * L_Ψ θ) ≤
      Real.pi * R ^ 2 * (C_Ψ * ϱ₁ + ε_Ψ) * (((k_in + k_out : ℕ) : ℝ) / (N : ℝ)))
    (hin : ∀ i : Fin (k_in + k_out), i.1 < k_in →
      -2 * R * (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ * z_log i θ) ≤
        Real.pi * R ^ 2 / (N : ℝ) * (1 + C_in * ϱ₁ + ε_in))
    (hout : ∀ i : Fin (k_in + k_out), k_in ≤ i.1 →
      -2 * R * (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ * z_log i θ) ≤
        Real.pi * R ^ 2 / (N : ℝ) * (3 / 2 + ε_out))
    (hC_in : 0 ≤ C_in * ϱ₁ + ε_in)
    (hε_out : 0 ≤ ε_out) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), (u₁ θ ^ 2 + u₂ θ ^ 2)) ≤
      Real.pi * R ^ 2 *
        (1 + (3 / 2 + (C_Ψ + C_in) * ϱ₁ + (ε_sq + ε_Ψ + ε_in + ε_out)) *
          (((k_in + k_out : ℕ) : ℝ) / (N : ℝ))) := by
  have _ := hint_L
  have h2pi_nn : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  -- Basic trig integrals on [0, 2π]
  have hint_cos : (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ) = 0 := by
    have hF : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt Real.sin (Real.cos θ) θ :=
      fun θ _ => Real.hasDerivAt_sin θ
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      (Real.continuous_cos.intervalIntegrable 0 (2 * Real.pi))]
    simp [Real.sin_two_pi, Real.sin_zero]
  have hint_cos_sq : (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 2) = Real.pi := by
    set F : ℝ → ℝ := fun θ => θ / 2 + Real.sin (2 * θ) / 4
    have hF : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt F (Real.cos θ ^ 2) θ := by
      intro θ _
      have h1 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) θ := by
        simpa using (hasDerivAt_id θ).div_const 2
      have h2 : HasDerivAt (fun x : ℝ => 2 * x) 2 θ := by
        simpa [mul_one] using (hasDerivAt_id θ).const_mul (2 : ℝ)
      have h3 : HasDerivAt (fun x : ℝ => Real.sin (2 * x) / 4) (Real.cos (2 * θ) * 2 / 4) θ :=
        ((Real.hasDerivAt_sin (2 * θ)).comp θ h2).div_const 4
      have h4 := h1.fun_add h3
      convert h4 using 1
      rw [Real.cos_two_mul]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((by fun_prop : Continuous (fun θ => Real.cos θ ^ 2)).intervalIntegrable 0 (2 * Real.pi))]
    dsimp [F]
    have hsin4 : Real.sin (2 * (2 * Real.pi)) = 0 := by
      have : 2 * (2 * Real.pi) = ((4 : ℕ) : ℝ) * Real.pi := by push_cast; ring
      rw [this, Real.sin_nat_mul_pi]
    rw [hsin4, mul_zero, Real.sin_zero]
    ring
  -- Integrability and decomposition of cos θ * L θ
  set g : ℝ → ℝ := fun θ =>
    c_const * Real.cos θ + (∑ i : Fin (k_in + k_out), Real.cos θ * z_log i θ) +
      Real.cos θ * L_Ψ θ
  have hint_c_cos : IntervalIntegrable (fun θ => c_const * Real.cos θ)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (by fun_prop : Continuous _).intervalIntegrable 0 (2 * Real.pi)
  have hint_sum_z : IntervalIntegrable
      (fun θ => ∑ i : Fin (k_in + k_out), Real.cos θ * z_log i θ)
      MeasureTheory.volume 0 (2 * Real.pi) := by
    have hsum := IntervalIntegrable.sum Finset.univ (fun i _ => hint_z i)
    have hfun : (∑ i : Fin (k_in + k_out), fun θ => Real.cos θ * z_log i θ) =
        fun θ => ∑ i : Fin (k_in + k_out), Real.cos θ * z_log i θ := by
      ext θ; simp
    rwa [hfun] at hsum
  have hint_g : IntervalIntegrable g MeasureTheory.volume 0 (2 * Real.pi) :=
    (hint_c_cos.add hint_sum_z).add hint_LΨ
  have hcosL_eq_g : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), Real.cos θ * L θ = g θ := by
    intro θ hθ
    rw [Set.uIcc_of_le h2pi_nn] at hθ
    rw [hdecomp θ hθ]
    dsimp [g]
    rw [mul_add, mul_add, Finset.mul_sum]
    ring
  have hint_cosL : IntervalIntegrable (fun θ => Real.cos θ * L θ)
      MeasureTheory.volume 0 (2 * Real.pi) := by
    refine hint_g.congr ?_
    intro θ hθ
    have hθ' : θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi) := Set.uIoc_subset_uIcc hθ
    exact (hcosL_eq_g θ hθ').symm
  -- Expand (R cos θ - L θ)² and integrate
  have hint_rhs : IntervalIntegrable (fun θ => (R * Real.cos θ - L θ) ^ 2)
      MeasureTheory.volume 0 (2 * Real.pi) := by
    have hrew : (fun θ => (R * Real.cos θ - L θ) ^ 2) =
        fun θ => (R ^ 2 * Real.cos θ ^ 2 + (-2 * R) * (Real.cos θ * L θ)) + L θ ^ 2 := by
      ext θ; ring
    rw [hrew]
    have h1 : IntervalIntegrable (fun θ => R ^ 2 * Real.cos θ ^ 2)
        MeasureTheory.volume 0 (2 * Real.pi) :=
      (by fun_prop : Continuous _).intervalIntegrable 0 (2 * Real.pi)
    exact (h1.add (hint_cosL.const_mul (-2 * R))).add hint_L2
  have hstep_dom :
      (∫ θ in (0 : ℝ)..(2 * Real.pi), (u₁ θ ^ 2 + u₂ θ ^ 2)) ≤
        (∫ θ in (0 : ℝ)..(2 * Real.pi), (R * Real.cos θ - L θ) ^ 2) :=
    intervalIntegral.integral_mono_on h2pi_nn hint_u hint_rhs hdom
  have hstep_expand :
      (∫ θ in (0 : ℝ)..(2 * Real.pi), (R * Real.cos θ - L θ) ^ 2) =
        Real.pi * R ^ 2 +
        (-2 * R) * (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ * L θ) +
        (∫ θ in (0 : ℝ)..(2 * Real.pi), L θ ^ 2) := by
    have hrew : (fun θ => (R * Real.cos θ - L θ) ^ 2) =
        fun θ => (R ^ 2 * Real.cos θ ^ 2 + (-2 * R) * (Real.cos θ * L θ)) + L θ ^ 2 := by
      ext θ; ring
    rw [hrew]
    have h1 : IntervalIntegrable (fun θ => R ^ 2 * Real.cos θ ^ 2)
        MeasureTheory.volume 0 (2 * Real.pi) :=
      (by fun_prop : Continuous _).intervalIntegrable 0 (2 * Real.pi)
    rw [intervalIntegral.integral_add (h1.add (hint_cosL.const_mul (-2 * R))) hint_L2,
      intervalIntegral.integral_add h1 (hint_cosL.const_mul (-2 * R)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hint_cos_sq]
    ring
  have hcosL_int :
      (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ * L θ) =
        (∑ i : Fin (k_in + k_out), ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ * z_log i θ) +
        (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ * L_Ψ θ) := by
    rw [intervalIntegral.integral_congr hcosL_eq_g]
    dsimp [g]
    rw [intervalIntegral.integral_add (hint_c_cos.add hint_sum_z) hint_LΨ,
      intervalIntegral.integral_add hint_c_cos hint_sum_z,
      intervalIntegral.integral_const_mul, hint_cos, mul_zero, zero_add,
      intervalIntegral.integral_finsetSum (fun i _ => hint_z i)]
  -- Bound the sum over all k_in + k_out sites uniformly
  have hsum_z_bound :
      -2 * R * (∑ i : Fin (k_in + k_out), ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ * z_log i θ) ≤
        Real.pi * R ^ 2 * (3 / 2 + C_in * ϱ₁ + ε_in + ε_out) *
          (((k_in + k_out : ℕ) : ℝ) / (N : ℝ)) := by
    rw [Finset.mul_sum]
    have hterm : ∀ i : Fin (k_in + k_out),
        -2 * R * (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ * z_log i θ) ≤
          Real.pi * R ^ 2 / (N : ℝ) * (3 / 2 + C_in * ϱ₁ + ε_in + ε_out) := by
      intro i
      have hcoef_nn : 0 ≤ Real.pi * R ^ 2 / (N : ℝ) := by positivity
      by_cases hi : i.1 < k_in
      · have h1 := hin i hi
        have h2 : 1 + C_in * ϱ₁ + ε_in ≤ 3 / 2 + C_in * ϱ₁ + ε_in + ε_out := by linarith
        exact le_trans h1 (mul_le_mul_of_nonneg_left h2 hcoef_nn)
      · have h1 := hout i (Nat.le_of_not_lt hi)
        have h2 : 3 / 2 + ε_out ≤ 3 / 2 + C_in * ϱ₁ + ε_in + ε_out := by linarith
        exact le_trans h1 (mul_le_mul_of_nonneg_left h2 hcoef_nn)
    have h1 :
        ∑ i : Fin (k_in + k_out),
          (-2 * R * (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ * z_log i θ)) ≤
        ∑ _i : Fin (k_in + k_out),
          (Real.pi * R ^ 2 / (N : ℝ) * (3 / 2 + C_in * ϱ₁ + ε_in + ε_out)) :=
      Finset.sum_le_sum (fun i _ => hterm i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have hrew : ((k_in + k_out : ℕ) : ℝ) *
        (Real.pi * R ^ 2 / (N : ℝ) * (3 / 2 + C_in * ϱ₁ + ε_in + ε_out)) =
        Real.pi * R ^ 2 * (3 / 2 + C_in * ϱ₁ + ε_in + ε_out) *
          (((k_in + k_out : ℕ) : ℝ) / (N : ℝ)) := by ring
    linarith
  have hcross_bound :
      (-2 * R) * (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ * L θ) ≤
        Real.pi * R ^ 2 * (3 / 2 + (C_Ψ + C_in) * ϱ₁ + (ε_Ψ + ε_in + ε_out)) *
          (((k_in + k_out : ℕ) : ℝ) / (N : ℝ)) := by
    rw [hcosL_int, mul_add]
    linarith [hsum_z_bound, hΨ]
  linarith [hstep_dom, hstep_expand, hcross_bound, hsq]

end DualSmale.Proofs
end
end
