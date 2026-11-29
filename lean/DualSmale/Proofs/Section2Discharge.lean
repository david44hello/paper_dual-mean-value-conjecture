/-
DualSmale — Full discharge of `Section2ConformalHeightFact` combining the Section 2
conformal-mapping and potential-theory modules (`FirstInverseBranch.lean`, `BlaschkeSharp.lean`,
`RiemannMappingFull.lean`, `HomologicalCauchy.lean`, `RightHalfPlaneTools.lean`,
`ProperBlaschke.lean`, `MixedGrunsky.lean`), making Proposition 2.4 (`prop:local-mass`),
Theorem 1.3 (`thm:linear`), and Proposition 3.1 (`prop:lemniscate-scale`) 100% unconditional.
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import DualSmale.Defs.Basic
public import DualSmale.Defs.RatPos
public import DualSmale.Defs.BackgroundFacts
public import DualSmale.Proofs.RationalPositivity
public import DualSmale.Proofs.FirstInverseBranch
public import DualSmale.Proofs.BlaschkeSharp
public import DualSmale.Proofs.MixedGrunsky
public import DualSmale.Proofs.RiemannMappingFull
public import DualSmale.Proofs.HomologicalCauchy
public import DualSmale.Proofs.RightHalfPlaneTools
public import DualSmale.Proofs.ProperBlaschke
public import DualSmale.Proofs.ConformalAssembly
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.Analytic.Order

@[expose] public section

noncomputable section

namespace DualSmale.Proofs

open DualSmale Polynomial Complex Filter Metric Set Topology
open scoped Topology BigOperators Classical

/-! ### Part 1: Harmonic Maximum Principle & Odd-Reflection Holomorphic Extension -/

/-- Maximum principle for harmonic functions on a bounded open set `Ω ⊆ ℂ`: if `u` is harmonic on `Ω`,
    continuous on `closure Ω`, and `u ≤ M` on `frontier Ω`, then `u ≤ M` on `Ω`. -/
lemma s2_harmonic_le_of_frontier_le {Ω : Set ℂ} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {u : ℂ → ℝ} {M : ℝ}
    (hu_harm : InnerProductSpace.HarmonicOnNhd u Ω)
    (hu_cont : ContinuousOn u (closure Ω))
    (hu_bdry : ∀ z ∈ frontier Ω, u z ≤ M) :
    ∀ z ∈ Ω, u z ≤ M := by
  intro z₀ hz₀
  have hcl_comp : IsCompact (closure Ω) := hΩ_bdd.isCompact_closure
  obtain ⟨z_max, hz_max_cl, hmax⟩ :=
    hcl_comp.exists_isMaxOn ⟨z₀, subset_closure hz₀⟩ hu_cont
  suffices hle : u z_max ≤ M from le_trans (hmax (subset_closure hz₀)) hle
  by_cases hfr : z_max ∈ frontier Ω
  · exact hu_bdry z_max hfr
  · have hz_max_in : z_max ∈ Ω := by
      have h1 : z_max ∈ closure Ω \ frontier Ω := ⟨hz_max_cl, hfr⟩
      rwa [closure_diff_frontier, hΩ_open.interior_eq] at h1
    set U : Set ℂ := connectedComponentIn Ω z_max
    have hU_open : IsOpen U := hΩ_open.connectedComponentIn
    have hU_sub : U ⊆ Ω := connectedComponentIn_subset Ω z_max
    have hU_conn : IsPreconnected U := isPreconnected_connectedComponentIn
    have hU_zmax : z_max ∈ U := mem_connectedComponentIn hz_max_in
    have hconst : ∀ z ∈ U, u z = u z_max := by
      have hA_open : IsOpen {z ∈ U | u z = u z_max} := by
        rw [isOpen_iff_mem_nhds]
        rintro z ⟨hzU, hzeq⟩
        obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hU_open.mem_nhds hzU)
        have hharm_ball : InnerProductSpace.HarmonicOnNhd u (Metric.ball z r) :=
          hu_harm.mono (hball.trans hU_sub)
        obtain ⟨F, hF_an, hF_re⟩ :=
          InnerProductSpace.HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq hharm_ball
        have hexp_diff : DifferentiableOn ℂ (fun w => Complex.exp (F w)) (Metric.ball z r) :=
          (hF_an.differentiableOn).cexp
        have hexp_max : IsMaxOn (fun w => ‖Complex.exp (F w)‖) (Metric.ball z r) z := by
          intro w hw
          change ‖Complex.exp (F w)‖ ≤ ‖Complex.exp (F z)‖
          have hFw : (F w).re = u w := hF_re hw
          have hFz : (F z).re = u z := hF_re (Metric.mem_ball_self hr)
          rw [Complex.norm_exp, Complex.norm_exp, hFw, hFz, hzeq]
          exact Real.exp_le_exp.mpr (hmax (subset_closure (hU_sub (hball hw))))
        have hexp_eq := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
          (convex_ball z r).isPreconnected Metric.isOpen_ball hexp_diff (Metric.mem_ball_self hr) hexp_max
        filter_upwards [Metric.ball_mem_nhds z hr] with w hw
        refine ⟨hball hw, ?_⟩
        have hnorm_eq := congrArg norm (hexp_eq hw)
        simp only [Function.const_apply] at hnorm_eq
        have hFw : (F w).re = u w := hF_re hw
        have hFz : (F z).re = u z := hF_re (Metric.mem_ball_self hr)
        rw [Complex.norm_exp, Complex.norm_exp, hFw, hFz] at hnorm_eq
        exact (Real.exp_injective hnorm_eq).trans hzeq
      have hB_open : IsOpen {z ∈ U | u z ≠ u z_max} := by
        rw [isOpen_iff_mem_nhds]
        rintro z ⟨hzU, hzne⟩
        have hcont_z : ContinuousAt u z :=
          (hu_cont z (subset_closure (hU_sub hzU))).continuousAt
            (Filter.mem_of_superset (hΩ_open.mem_nhds (hU_sub hzU)) subset_closure)
        exact Filter.inter_mem (hU_open.mem_nhds hzU) (hcont_z.eventually_ne hzne)
      intro z hz
      by_contra hne
      have hcov : U ⊆ {w ∈ U | u w = u z_max} ∪ {w ∈ U | u w ≠ u z_max} := by
        intro w hw; by_cases h : u w = u z_max <;> [exact Or.inl ⟨hw, h⟩; exact Or.inr ⟨hw, h⟩]
      obtain ⟨w, _, ⟨_, hweq⟩, ⟨_, hwne⟩⟩ :=
        hU_conn _ _ hA_open hB_open hcov ⟨z_max, hU_zmax, hU_zmax, rfl⟩ ⟨z, hz, hz, hne⟩
      exact hwne hweq
    have hfront_U_ne : (frontier U).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hU_cl : IsClosed U := isClosed_of_closure_subset (fun x hx => by
        by_contra hnot; exact (Set.eq_empty_iff_forall_notMem.mp hempty x) ⟨hx, by rwa [hU_open.interior_eq]⟩)
      have hU_univ : U = univ :=
        (isClopen_iff.mp ⟨hU_cl, hU_open⟩).resolve_left (Set.nonempty_of_mem hU_zmax).ne_empty
      obtain ⟨R, hR⟩ := hΩ_bdd.subset_closedBall (0 : ℂ)
      have hbig : ((max R 0 + 1 : ℝ) : ℂ) ∈ Ω := hU_sub (by rw [hU_univ]; trivial)
      have hle := mem_closedBall_zero_iff.mp (hR hbig)
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hle
      linarith [le_max_left R 0]
    obtain ⟨b, hb_frontU⟩ := hfront_U_ne
    have hb_clU : b ∈ closure U := frontier_subset_closure hb_frontU
    have hb_notU : b ∉ U := by
      intro hmem; exact hb_frontU.2 (hU_open.interior_eq.symm ▸ hmem)
    have hb_frontΩ : b ∈ frontier Ω := by
      refine ⟨closure_mono hU_sub hb_clU, ?_⟩
      rw [hΩ_open.interior_eq]
      intro hbΩ
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hΩ_open.mem_nhds hbΩ)
      obtain ⟨w, hwU, hw_ball⟩ := Metric.mem_closure_iff.mp hb_clU r hr
      have hw_ball' : w ∈ Metric.ball b r := Metric.mem_ball.mpr (by rwa [dist_comm])
      have hconn_union : IsPreconnected (U ∪ Metric.ball b r) :=
        hU_conn.union w hwU hw_ball' (convex_ball b r).isPreconnected
      have hsub_union : U ∪ Metric.ball b r ⊆ Ω := union_subset hU_sub hball
      exact hb_notU (hconn_union.subset_connectedComponentIn (Or.inl hU_zmax) hsub_union
        (Or.inr (Metric.mem_ball_self hr)))
    have hub_eq : u b = u z_max := by
      have hne_nhds : (𝓝[U] b).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hb_clU
      have hlim : Tendsto u (𝓝[U] b) (𝓝 (u b)) :=
        (hu_cont b (closure_mono hU_sub hb_clU)).mono_left
          (nhdsWithin_mono b (hU_sub.trans subset_closure))
      have hconst_lim : Tendsto u (𝓝[U] b) (𝓝 (u z_max)) :=
        tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall (fun x hx => (hconst x hx).symm))
      exact tendsto_nhds_unique hlim hconst_lim
    linarith [hu_bdry b hb_frontΩ]

private lemma odd_reflection_deriv_re_pos {η : ℝ} (hη : 0 < η)
    {h : ℂ → ℝ} (hh_cont : ContinuousOn h (Metric.closedBall 0 η ∩ {u : ℂ | 0 ≤ u.re}))
    (hh_pos : ∀ u ∈ Metric.closedBall (0 : ℂ) η, 0 < u.re → 0 < h u)
    (htilde_odd : ∀ u : ℂ, ‖u‖ ≤ η →
      (if 0 ≤ (-star u).re then h (-star u) else -h (-star (-star u))) =
        -(if 0 ≤ u.re then h u else -h (-star u)))
    (htilde_cont : ContinuousOn (fun u => if 0 ≤ u.re then h u else -h (-star u)) (Metric.closedBall 0 η))
    {F : ℂ → ℂ} (hF0 : F 0 = 0) (hF_hasDeriv0 : HasDerivAt F (deriv F 0) 0)
    (hF_re_P : ∀ u ∈ Metric.ball (0 : ℂ) η,
      (F u).re = if u ∈ Metric.ball (0 : ℂ) η then
        Real.circleAverage (poissonKernel 0 u • fun v => if 0 ≤ v.re then h v else -h (-star v)) 0 η
      else if 0 ≤ u.re then h u else -h (-star u)) :
    0 < (deriv F 0).re := by
  let htilde : ℂ → ℝ := fun u => if 0 ≤ u.re then h u else -h (-star u)
  let P : ℂ → ℝ := fun u =>
    if u ∈ Metric.ball (0 : ℂ) η then Real.circleAverage (poissonKernel 0 u • htilde) 0 η else htilde u
  have hre_d : HasDerivAt (fun t : ℝ => (F (t : ℂ)).re) (deriv F 0).re (0 : ℝ) := by
    have hcomp : HasDerivAt (fun t : ℝ => F (t : ℂ)) (deriv F 0) (0 : ℝ) := by
      simpa using hF_hasDeriv0.comp_ofReal
    simpa [Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hcomp
  have htend : Tendsto (fun t : ℝ => P (t : ℂ) / t) (𝓝[>] 0) (𝓝 (deriv F 0).re) := by
    have hslope' := (hasDerivAt_iff_tendsto_slope.mp hre_d).mono_left
      (nhdsWithin_mono (0 : ℝ) (fun t (ht : 0 < t) => ne_of_gt ht))
    refine hslope'.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hη] with t ht
    have ht_ball : (t : ℂ) ∈ Metric.ball (0 : ℂ) η := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht.1)]
      exact ht.2
    simp only [slope_def_field, sub_zero, Complex.ofReal_zero, hF0, Complex.zero_re,
      hF_re_P _ ht_ball]; rfl
  -- Compute lower bound on `P (t : ℂ) / t` on `(0, η / 2)` by folding the Poisson integral to `[-π/2, π/2]`!
  set g_bd : ℝ → ℝ := fun θ => Real.cos θ * h ((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
  have hg_cont : ContinuousOn g_bd (Icc (-(Real.pi / 2)) (Real.pi / 2)) := by
    refine Real.continuous_cos.continuousOn.mul ?_
    refine hh_cont.comp (continuous_const.mul (Complex.continuous_exp.comp
      (Complex.continuous_ofReal.mul continuous_const))).continuousOn ?_
    intro θ hθ
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt hη), Complex.norm_exp_ofReal_mul_I, mul_one]
    · change 0 ≤ ((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).re
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.exp_ofReal_mul_I_re]
      exact mul_nonneg (le_of_lt hη) (Real.cos_nonneg_of_mem_Icc hθ)
  have hsub_int : Icc (-(Real.pi / 4)) (Real.pi / 4) ⊆ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    intro θ hθ; constructor <;> linarith [hθ.1, hθ.2, Real.pi_pos]
  obtain ⟨θ₀, hθ₀, hmin⟩ := isCompact_Icc.exists_isMinOn
    ⟨0, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩⟩ (hg_cont.mono hsub_int)
  have hmin_pos : 0 < g_bd θ₀ := by
    dsimp [g_bd]
    have hcos_pos : 0 < Real.cos θ₀ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ₀.1, Real.pi_pos], by linarith [hθ₀.2, Real.pi_pos]⟩
    have hre_pos : 0 < ((η : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I)).re := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.exp_ofReal_mul_I_re]
      exact mul_pos hη hcos_pos
    have hcb : (η : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I) ∈ Metric.closedBall (0 : ℂ) η := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt hη), Complex.norm_exp_ofReal_mul_I, mul_one]
    exact mul_pos hcos_pos (hh_pos _ hcb hre_pos)
  have hint_pos : 0 < ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), g_bd θ := by
    have hnn : ∀ θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2), 0 ≤ g_bd θ := by
      intro θ hθ
      dsimp [g_bd]
      have hcos_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc hθ
      have hcb : (η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.closedBall (0 : ℂ) η := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (le_of_lt hη), Complex.norm_exp_ofReal_mul_I, mul_one]
      by_cases hc0 : Real.cos θ = 0
      · rw [hc0, zero_mul]
      · have hcos_p : 0 < Real.cos θ := lt_of_le_of_ne hcos_nn (Ne.symm hc0)
        have hre_p : 0 < ((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).re := by
          rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
            Complex.exp_ofReal_mul_I_re]; exact mul_pos hη hcos_p
        exact mul_nonneg hcos_nn (le_of_lt (hh_pos _ hcb hre_p))
    have hint_full : IntervalIntegrable g_bd MeasureTheory.volume (-(Real.pi / 2)) (Real.pi / 2) :=
      hg_cont.intervalIntegrable_of_Icc (by linarith [Real.pi_pos])
    have h1 : (∫ θ in (-(Real.pi / 2))..(Real.pi / 2), g_bd θ) =
        (∫ θ in (-(Real.pi / 2))..(-(Real.pi / 4)), g_bd θ) +
        (∫ θ in (-(Real.pi / 4))..(Real.pi / 4), g_bd θ) +
        (∫ θ in (Real.pi / 4)..(Real.pi / 2), g_bd θ) := by
      have hI1 : IntervalIntegrable g_bd MeasureTheory.volume (-(Real.pi / 2)) (-(Real.pi / 4)) :=
        (hg_cont.mono (fun θ hθ => ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩)).intervalIntegrable_of_Icc (by linarith [Real.pi_pos])
      have hI2 : IntervalIntegrable g_bd MeasureTheory.volume (-(Real.pi / 4)) (Real.pi / 4) :=
        (hg_cont.mono hsub_int).intervalIntegrable_of_Icc (by linarith [Real.pi_pos])
      have hI3 : IntervalIntegrable g_bd MeasureTheory.volume (Real.pi / 4) (Real.pi / 2) :=
        (hg_cont.mono (fun θ hθ => ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩)).intervalIntegrable_of_Icc (by linarith [Real.pi_pos])
      have hA := intervalIntegral.integral_add_adjacent_intervals hI1 hI2
      have hB := intervalIntegral.integral_add_adjacent_intervals (hI1.trans hI2) hI3
      linarith
    have hL : 0 ≤ ∫ θ in (-(Real.pi / 2))..(-(Real.pi / 4)), g_bd θ :=
      intervalIntegral.integral_nonneg (by linarith [Real.pi_pos])
        (fun θ hθ => hnn θ ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩)
    have hR : 0 ≤ ∫ θ in (Real.pi / 4)..(Real.pi / 2), g_bd θ :=
      intervalIntegral.integral_nonneg (by linarith [Real.pi_pos])
        (fun θ hθ => hnn θ ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩)
    have hM : (Real.pi / 2) * g_bd θ₀ ≤ ∫ θ in (-(Real.pi / 4))..(Real.pi / 4), g_bd θ := by
      have hconst_int : ∫ _ in (-(Real.pi / 4))..(Real.pi / 4), g_bd θ₀ = (Real.pi / 2) * g_bd θ₀ := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [← hconst_int]
      exact intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
        intervalIntegrable_const
        ((hg_cont.mono hsub_int).intervalIntegrable_of_Icc (by linarith [Real.pi_pos]))
        (fun θ hθ => hmin hθ)
    have hpos_M : 0 < (Real.pi / 2) * g_bd θ₀ := mul_pos (by linarith [Real.pi_pos]) hmin_pos
    linarith
  set c_low : ℝ := (24 / (25 * Real.pi * η)) * ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), g_bd θ
  have hc_low_pos : 0 < c_low := by dsimp [c_low]; positivity
  have hlow_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, c_low ≤ P (t : ℂ) / t := by
    filter_upwards [Ioo_mem_nhdsGT (half_pos hη)] with t ht
    have ht_lt : t < η := by linarith [ht.2]
    have ht_ball : (t : ℂ) ∈ Metric.ball (0 : ℂ) η := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht.1)]
      exact ht_lt
    -- Express `P (t : ℂ)` as an integral over `[-π/2, π/2]` using periodicity + oddness of `htilde`
    let f_pk : ℝ → ℝ := fun θ => poissonKernel 0 (t : ℂ) (circleMap 0 η θ) * htilde (circleMap 0 η θ)
    have hf_per : Function.Periodic f_pk (2 * Real.pi) := by
      intro θ
      have h1 : Complex.exp (((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
          Complex.exp ((θ : ℂ) * Complex.I) := by
        rw [Complex.ofReal_add, add_mul, Complex.exp_add]
        have h2pi : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
          simpa [Complex.ofReal_mul, Complex.ofReal_ofNat] using Complex.exp_two_pi_mul_I
        rw [h2pi, mul_one]
      have hcm : circleMap 0 η (θ + 2 * Real.pi) = circleMap 0 η θ := by simp only [circleMap, h1]
      dsimp [f_pk]; rw [hcm]
    have hf_cont : Continuous f_pk := by
      have hcm : Continuous (circleMap (0 : ℂ) η) := continuous_circleMap 0 η
      have hht : Continuous (fun θ => htilde (circleMap 0 η θ)) :=
        htilde_cont.comp_continuous hcm (fun θ => by
          rw [Metric.mem_closedBall, dist_zero_right]; simp [abs_of_pos hη])
      have hpk : Continuous (fun θ => poissonKernel 0 (t : ℂ) (circleMap 0 η θ)) := by
        have heq : (fun θ => poissonKernel 0 (t : ℂ) (circleMap 0 η θ)) =
            fun θ => (‖circleMap 0 η θ‖ ^ 2 - ‖(t : ℂ)‖ ^ 2) / ‖circleMap 0 η θ - (t : ℂ)‖ ^ 2 := by
          ext θ; simp [poissonKernel_def]
        rw [heq]
        refine Continuous.div ((hcm.norm.pow 2).sub continuous_const)
          (((hcm.sub continuous_const).norm.pow 2)) (fun θ => ?_)
        have hne : circleMap (0 : ℂ) η θ - (t : ℂ) ≠ 0 := by
          intro h0
          have h1 := congrArg norm (sub_eq_zero.mp h0)
          simp [abs_of_pos hη, abs_of_pos ht.1] at h1
          linarith
        exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
      exact hpk.mul hht
    have hPt_eq : P (t : ℂ) = (2 * Real.pi)⁻¹ * ∫ θ in (-(Real.pi / 2))..(3 * Real.pi / 2), f_pk θ := by
      dsimp [P]; rw [if_pos ht_ball]
      simp only [Real.circleAverage, smul_eq_mul, Pi.smul_apply]
      congr 1
      have hshift := hf_per.intervalIntegral_add_eq (-(Real.pi / 2)) 0
      have h1 : -(Real.pi / 2) + 2 * Real.pi = 3 * Real.pi / 2 := by ring
      have h2 : (0 : ℝ) + 2 * Real.pi = 2 * Real.pi := by ring
      rw [h1, h2] at hshift
      exact hshift.symm
    have hsplit : (∫ θ in (-(Real.pi / 2))..(3 * Real.pi / 2), f_pk θ) =
        (∫ θ in (-(Real.pi / 2))..(Real.pi / 2), f_pk θ) +
        (∫ θ in (Real.pi / 2)..(3 * Real.pi / 2), f_pk θ) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _)).symm
    have hfold : (∫ θ in (Real.pi / 2)..(3 * Real.pi / 2), f_pk θ) =
        ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), f_pk (Real.pi - θ) := by
      have h1 := intervalIntegral.integral_comp_sub_left f_pk Real.pi
        (a := -(Real.pi / 2)) (b := Real.pi / 2)
      have h2 : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
      have h3 : Real.pi - -(Real.pi / 2) = 3 * Real.pi / 2 := by ring
      rw [h2, h3] at h1
      exact h1.symm
    have hPt_semi : P (t : ℂ) = (2 * Real.pi)⁻¹ *
        ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), (f_pk θ + f_pk (Real.pi - θ)) := by
      have hadd := intervalIntegral.integral_add (a := -(Real.pi / 2)) (b := Real.pi / 2)
        (hf_cont.intervalIntegrable (μ := MeasureTheory.volume) _ _)
        ((hf_cont.comp ((continuous_const (y := Real.pi)).sub continuous_id)).intervalIntegrable (μ := MeasureTheory.volume) _ _)
      dsimp only [Function.comp_def, Pi.sub_apply, id_eq] at hadd
      rw [hPt_eq, hsplit, hfold, ← hadd]
    have hintegrand_ge : ∀ θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2),
        (48 * t / (25 * η)) * g_bd θ ≤ f_pk θ + f_pk (Real.pi - θ) := by
      intro θ hθ
      have hcm_eq : circleMap (0 : ℂ) η θ = (η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
        simp [circleMap]
      have hcm_ref : circleMap (0 : ℂ) η (Real.pi - θ) = -star (circleMap (0 : ℂ) η θ) := by
        simp only [circleMap, zero_add, Complex.star_def, map_mul, Complex.conj_ofReal]
        have hexp : Complex.exp (((Real.pi - θ : ℝ) : ℂ) * Complex.I) =
            -starRingEnd ℂ (Complex.exp ((θ : ℂ) * Complex.I)) := by
          rw [← Complex.exp_conj, Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I]
          simp [map_mul, Complex.conj_ofReal, Complex.conj_I, div_eq_mul_inv, Complex.exp_neg]
        rw [hexp]; ring
      have hcm_norm : ‖circleMap (0 : ℂ) η θ‖ = η := by simp [abs_of_pos hη]
      have hht_pos : htilde (circleMap (0 : ℂ) η θ) = h ((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
        dsimp [htilde]
        rw [hcm_eq, if_pos]
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.exp_ofReal_mul_I_re]
        exact mul_nonneg (le_of_lt hη) (Real.cos_nonneg_of_mem_Icc hθ)
      have hht_ref : htilde (circleMap (0 : ℂ) η (Real.pi - θ)) =
          -h ((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
        rw [hcm_ref]
        have hodd : htilde (-star (circleMap (0 : ℂ) η θ)) = -htilde (circleMap (0 : ℂ) η θ) :=
          htilde_odd (circleMap (0 : ℂ) η θ) (le_of_eq hcm_norm)
        rw [hodd, hht_pos]
      have hD1 : ‖circleMap (0 : ℂ) η θ - (t : ℂ)‖ ^ 2 = η ^ 2 + t ^ 2 - 2 * η * t * Real.cos θ := by
        rw [hcm_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
        have hcs := Real.cos_sq_add_sin_sq θ
        nlinarith
      have hD2 : ‖circleMap (0 : ℂ) η (Real.pi - θ) - (t : ℂ)‖ ^ 2 = η ^ 2 + t ^ 2 + 2 * η * t * Real.cos θ := by
        rw [hcm_ref, hcm_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
          Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
        have hcs := Real.cos_sq_add_sin_sq θ
        nlinarith
      have hD1_pos : 0 < η ^ 2 + t ^ 2 - 2 * η * t * Real.cos θ := by
        have hle1 : Real.cos θ ≤ 1 := Real.cos_le_one θ
        nlinarith [sq_pos_of_pos (sub_pos.mpr ht_lt), mul_pos hη ht.1]
      have hD2_pos : 0 < η ^ 2 + t ^ 2 + 2 * η * t * Real.cos θ := by
        have hnn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc hθ
        nlinarith [sq_pos_of_pos hη, mul_pos hη ht.1]
      have hsum_eq : f_pk θ + f_pk (Real.pi - θ) =
          (4 * η * t * (η ^ 2 - t ^ 2) / ((η ^ 2 + t ^ 2 - 2 * η * t * Real.cos θ) *
            (η ^ 2 + t ^ 2 + 2 * η * t * Real.cos θ))) * g_bd θ := by
        dsimp [f_pk, g_bd]
        rw [hht_pos, hht_ref]
        simp only [poissonKernel_def, sub_zero, hcm_norm,
          show ‖circleMap (0 : ℂ) η (Real.pi - θ)‖ = η by simp [abs_of_pos hη],
          show ‖(t : ℂ)‖ = t by rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht.1)],
          hD1, hD2]
        have hfrac : (η ^ 2 - t ^ 2) / (η ^ 2 + t ^ 2 - 2 * η * t * Real.cos θ) -
            (η ^ 2 - t ^ 2) / (η ^ 2 + t ^ 2 + 2 * η * t * Real.cos θ) =
            4 * η * t * (η ^ 2 - t ^ 2) * Real.cos θ /
              ((η ^ 2 + t ^ 2 - 2 * η * t * Real.cos θ) * (η ^ 2 + t ^ 2 + 2 * η * t * Real.cos θ)) := by
          rw [div_sub_div _ _ (ne_of_gt hD1_pos) (ne_of_gt hD2_pos)]; congr 1; ring
        calc
          (η ^ 2 - t ^ 2) / (η ^ 2 + t ^ 2 - 2 * η * t * Real.cos θ) * h ((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
              (η ^ 2 - t ^ 2) / (η ^ 2 + t ^ 2 + 2 * η * t * Real.cos θ) * -h ((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
              = ((η ^ 2 - t ^ 2) / (η ^ 2 + t ^ 2 - 2 * η * t * Real.cos θ) -
                  (η ^ 2 - t ^ 2) / (η ^ 2 + t ^ 2 + 2 * η * t * Real.cos θ)) *
                  h ((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by ring
          _ = _ := by rw [hfrac]; ring
      rw [hsum_eq]
      have hg_nn : 0 ≤ g_bd θ := by
        dsimp [g_bd]
        have hcos_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc hθ
        by_cases hc0 : Real.cos θ = 0
        · rw [hc0, zero_mul]
        · have hcos_p : 0 < Real.cos θ := lt_of_le_of_ne hcos_nn (Ne.symm hc0)
          have hcb : (η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.closedBall (0 : ℂ) η := by
            rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (le_of_lt hη), Complex.norm_exp_ofReal_mul_I, mul_one]
          have hre_p : 0 < ((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).re := by
            rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
              Complex.exp_ofReal_mul_I_re]; exact mul_pos hη hcos_p
          exact mul_nonneg hcos_nn (le_of_lt (hh_pos _ hcb hre_p))
      refine mul_le_mul_of_nonneg_right ?_ hg_nn
      have hden_le : (η ^ 2 + t ^ 2 - 2 * η * t * Real.cos θ) * (η ^ 2 + t ^ 2 + 2 * η * t * Real.cos θ) ≤
          (5 / 4 * η ^ 2) ^ 2 := by
        have hprod : (η ^ 2 + t ^ 2 - 2 * η * t * Real.cos θ) * (η ^ 2 + t ^ 2 + 2 * η * t * Real.cos θ) =
            (η ^ 2 + t ^ 2) ^ 2 - (2 * η * t * Real.cos θ) ^ 2 := by ring
        rw [hprod]
        have ht_sq : t ^ 2 ≤ (η / 2) ^ 2 := pow_le_pow_left₀ (le_of_lt ht.1) (le_of_lt ht.2) 2
        have h1 : η ^ 2 + t ^ 2 ≤ 5 / 4 * η ^ 2 := by linarith
        have h2 : (η ^ 2 + t ^ 2) ^ 2 ≤ (5 / 4 * η ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        linarith [sq_nonneg (2 * η * t * Real.cos θ)]
      have hnum_ge : 4 * η * t * (3 / 4 * η ^ 2) ≤ 4 * η * t * (η ^ 2 - t ^ 2) := by
        have ht_sq : t ^ 2 ≤ (η / 2) ^ 2 := pow_le_pow_left₀ (le_of_lt ht.1) (le_of_lt ht.2) 2
        have h1 : 3 / 4 * η ^ 2 ≤ η ^ 2 - t ^ 2 := by linarith
        have ht1 : 0 < t := ht.1
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
      have ht1 : 0 < t := ht.1
      have h4nn : 0 ≤ 4 * η * t * (η ^ 2 - t ^ 2) := by
        have h0 : 0 ≤ 4 * η * t * (3 / 4 * η ^ 2) := by positivity
        linarith
      have hstep1 := div_le_div₀ h4nn hnum_ge (mul_pos hD1_pos hD2_pos) hden_le
      have hstep2 : 48 * t / (25 * η) = 4 * η * t * (3 / 4 * η ^ 2) / (5 / 4 * η ^ 2) ^ 2 := by
        field_simp [ne_of_gt hη]; ring
      exact le_trans (le_of_eq hstep2) hstep1
    have hint_ge : (48 * t / (25 * η)) * (∫ θ in (-(Real.pi / 2))..(Real.pi / 2), g_bd θ) ≤
        ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), (f_pk θ + f_pk (Real.pi - θ)) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
        ((continuousOn_const.mul hg_cont).intervalIntegrable_of_Icc (by linarith [Real.pi_pos]))
        ((hf_cont.add (hf_cont.comp (continuous_const.sub continuous_id))).intervalIntegrable _ _)
        hintegrand_ge
    rw [hPt_semi]
    have hdiv_ge := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hint_ge (inv_nonneg.mpr (by positivity : 0 ≤ 2 * Real.pi)))
      (le_of_lt ht.1)
    have halg : (2 * Real.pi)⁻¹ * (48 * t / (25 * η) * ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), g_bd θ) / t =
        c_low := by
      dsimp [c_low]
      field_simp [ne_of_gt Real.pi_pos, ne_of_gt hη, ne_of_gt ht.1]
      ring
    linarith
  have hge : c_low ≤ (deriv F 0).re := ge_of_tendsto htend hlow_ev
  linarith

/-- Odd Schwarz reflection for a positive harmonic function `h` on a right half-disc
    `ball 0 η ∩ {Re u > 0}` vanishing continuously on the imaginary diameter: produces a holomorphic
    function `F` on `ball 0 η` with `F 0 = 0`, `deriv F 0 = (α : ℂ)` (`0 < α`), and `(F u).re = h u`
    for all `u ∈ ball 0 η` with `0 < u.re`. -/
lemma odd_reflection_holomorphic_extension {η : ℝ} (hη : 0 < η)
    {h : ℂ → ℝ}
    (hh_harm : InnerProductSpace.HarmonicOnNhd h (Metric.ball 0 η ∩ {u : ℂ | 0 < u.re}))
    (hh_cont : ContinuousOn h (Metric.closedBall 0 η ∩ {u : ℂ | 0 ≤ u.re}))
    (hh_pos : ∀ u ∈ Metric.closedBall (0 : ℂ) η, 0 < u.re → 0 < h u)
    (hh_zero : ∀ y : ℝ, |y| ≤ η → h ((y : ℂ) * Complex.I) = 0) :
    ∃ (F : ℂ → ℂ) (α : ℝ),
      0 < α ∧
      DifferentiableOn ℂ F (Metric.ball 0 η) ∧
      F 0 = 0 ∧
      deriv F 0 = (α : ℂ) ∧
      (∀ u ∈ Metric.ball (0 : ℂ) η, 0 < u.re → (F u).re = h u) := by
  let htilde : ℂ → ℝ := fun u => if 0 ≤ u.re then h u else -h (-star u)
  have htilde_odd : ∀ u : ℂ, ‖u‖ ≤ η → htilde (-star u) = -htilde u := by
    intro u hu
    dsimp [htilde]
    rcases lt_trichotomy u.re 0 with hlt | heq | hgt
    · rw [if_pos (by linarith), if_neg (not_le.mpr hlt), neg_neg]
    · set y : ℝ := u.im
      have hu_im : u = (y : ℂ) * Complex.I := by apply Complex.ext <;> simp [heq, y]
      have hneg_im : -(starRingEnd ℂ) u = (y : ℂ) * Complex.I := by apply Complex.ext <;> simp [heq, y]
      have hle : |y| ≤ η := le_trans (Complex.abs_im_le_norm u) hu
      rw [if_pos (by linarith), if_pos (by linarith), hneg_im, hu_im, hh_zero y hle, neg_zero]
    · rw [if_neg (by linarith), if_pos (le_of_lt hgt)]
      have hinv : -(starRingEnd ℂ) (-(starRingEnd ℂ) u) = u := by simp
      rw [hinv]
  have htilde_cont : ContinuousOn htilde (Metric.closedBall 0 η) := by
    have hleft_cl : IsClosed (Metric.closedBall (0 : ℂ) η ∩ {u : ℂ | 0 ≤ u.re}) :=
      Metric.isClosed_closedBall.inter (isClosed_le continuous_const Complex.continuous_re)
    have hright_cl : IsClosed (Metric.closedBall (0 : ℂ) η ∩ {u : ℂ | u.re ≤ 0}) :=
      Metric.isClosed_closedBall.inter (isClosed_le Complex.continuous_re continuous_const)
    have hright_cont : ContinuousOn (fun u => -h (-star u)) (Metric.closedBall 0 η ∩ {u : ℂ | u.re ≤ 0}) := by
      refine (hh_cont.comp (Complex.continuous_conj.neg).continuousOn ?_).neg
      intro u hu
      refine ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hu.1, ?_⟩
      change 0 ≤ (-star u).re
      simp only [Complex.neg_re, Complex.star_def, Complex.conj_re]
      linarith [show u.re ≤ 0 from hu.2]
    have hcov : Metric.closedBall (0 : ℂ) η =
        (Metric.closedBall 0 η ∩ {u : ℂ | 0 ≤ u.re}) ∪ (Metric.closedBall 0 η ∩ {u : ℂ | u.re ≤ 0}) := by
      ext u; constructor
      · intro hu; rcases le_total 0 u.re with h1 | h2 <;> [exact Or.inl ⟨hu, h1⟩; exact Or.inr ⟨hu, h2⟩]
      · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
    have h1 : ContinuousOn htilde (Metric.closedBall 0 η ∩ {u : ℂ | 0 ≤ u.re}) :=
      hh_cont.congr (fun u hu => by dsimp [htilde]; rw [if_pos (show 0 ≤ u.re from hu.2)])
    have h2 : ContinuousOn htilde (Metric.closedBall 0 η ∩ {u : ℂ | u.re ≤ 0}) := by
      refine hright_cont.congr (fun u hu => ?_)
      dsimp [htilde]
      split_ifs with h0
      · have hre0 : u.re = 0 := le_antisymm hu.2 h0
        set y : ℝ := u.im
        have hu_im : u = (y : ℂ) * Complex.I := by apply Complex.ext <;> simp [hre0, y]
        have hneg_im : -(starRingEnd ℂ) u = (y : ℂ) * Complex.I := by apply Complex.ext <;> simp [hre0, y]
        have hle : |y| ≤ η := le_trans (Complex.abs_im_le_norm u)
          (by simpa [Metric.mem_closedBall, dist_zero_right] using hu.1)
        rw [hneg_im, hu_im, hh_zero y hle, neg_zero]
      · rfl
    rw [hcov]
    exact h1.union_of_isClosed h2 hleft_cl hright_cl
  let F₀ : ℂ → ℂ := fun u =>
    Real.circleAverage (fun z => herglotzRieszKernel 0 u z • (htilde z : ℂ)) 0 η
  have htilde_ci_C : CircleIntegrable (fun z : ℂ => (htilde z : ℂ)) 0 η :=
    (Complex.continuous_ofReal.comp_continuousOn
      (htilde_cont.mono Metric.sphere_subset_closedBall)).circleIntegrable (le_of_lt hη)
  have htilde_ci_R : CircleIntegrable htilde 0 η :=
    (htilde_cont.mono Metric.sphere_subset_closedBall).circleIntegrable (le_of_lt hη)
  have hF₀_diff : DifferentiableOn ℂ F₀ (Metric.ball 0 η) :=
    (differentiableOn_circleAverage_herglotzRieszKernel_smul htilde_ci_C).mono (fun z hz hs => by
      rw [abs_of_pos hη, Metric.mem_sphere, dist_zero_right] at hs
      rw [Metric.mem_ball, dist_zero_right] at hz; linarith)
  let P : ℂ → ℝ := fun u =>
    if u ∈ Metric.ball (0 : ℂ) η then Real.circleAverage (poissonKernel 0 u • htilde) 0 η else htilde u
  have hF₀_re : ∀ u ∈ Metric.ball (0 : ℂ) η, (F₀ u).re = P u := by
    intro u hu
    dsimp [P]; rw [if_pos hu]
    change (Real.circleAverage (fun z => herglotzRieszKernel 0 u z • (htilde z : ℂ)) 0 η).re = _
    have hu_ns : u ∉ Metric.sphere (0 : ℂ) |η| := by
      rw [abs_of_pos hη, Metric.mem_sphere, dist_zero_right]
      rw [Metric.mem_ball, dist_zero_right] at hu; linarith
    rw [re_circleAverage_herglotzRieszKernel_smul htilde_ci_R hu_ns]
    refine Real.circleAverage_congr_sphere (fun z _ => ?_)
    simp [poissonKernel_eq_re_herglotzRieszKernel]
  have hP_harm : InnerProductSpace.HarmonicOnNhd P (Metric.ball 0 η) := by
    have hF₀_an : AnalyticOnNhd ℂ F₀ (Metric.ball 0 η) := hF₀_diff.analyticOnNhd Metric.isOpen_ball
    intro u hu
    have hev : P =ᶠ[𝓝 u] fun w => (F₀ w).re :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hu) (fun w hw => (hF₀_re w hw).symm)
    exact (InnerProductSpace.harmonicAt_congr_nhds hev).mpr (hF₀_an u hu).harmonicAt_re
  -- Odd symmetry of `P` on `ball 0 η`
  have hP_odd : ∀ u ∈ Metric.ball (0 : ℂ) η, P (-star u) = -P u := by
    intro u hu
    have hu_neg : -(starRingEnd ℂ) u ∈ Metric.ball (0 : ℂ) η := by
      simpa [Metric.mem_ball, dist_zero_right] using hu
    dsimp [P]
    rw [if_pos hu_neg, if_pos hu]
    simp only [Real.circleAverage, smul_eq_mul, Pi.mul_apply]
    rw [← mul_neg, ← intervalIntegral.integral_neg]
    congr 1
    have hper : Function.Periodic
        (fun θ : ℝ => poissonKernel 0 (-star u) (circleMap 0 η θ) * htilde (circleMap 0 η θ)) (2 * Real.pi) := by
      intro θ
      have h1 : Complex.exp (((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
          Complex.exp ((θ : ℂ) * Complex.I) := by
        rw [Complex.ofReal_add, add_mul, Complex.exp_add]
        have h2pi : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
          simp [Complex.ofReal_mul, Complex.ofReal_ofNat]
        rw [h2pi, mul_one]
      have hcm : circleMap 0 η (θ + 2 * Real.pi) = circleMap 0 η θ := by simp only [circleMap, h1]
      dsimp only; rw [hcm]
    have href : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        poissonKernel 0 (-star u) (circleMap 0 η θ) * htilde (circleMap 0 η θ)) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        poissonKernel 0 (-star u) (circleMap 0 η (Real.pi - θ)) * htilde (circleMap 0 η (Real.pi - θ)) := by
      have h1 := intervalIntegral.integral_comp_sub_left
        (fun φ : ℝ => poissonKernel 0 (-star u) (circleMap 0 η φ) * htilde (circleMap 0 η φ)) Real.pi
        (a := 0) (b := 2 * Real.pi)
      have h2 : Real.pi - 2 * Real.pi = -Real.pi := by ring
      have h3 : Real.pi - 0 = Real.pi := by ring
      rw [h2, h3] at h1
      have h4 := hper.intervalIntegral_add_eq (-Real.pi) 0
      have h5 : -Real.pi + 2 * Real.pi = Real.pi := by ring
      have h6 : (0 : ℝ) + 2 * Real.pi = 2 * Real.pi := by ring
      rw [h5, h6] at h4
      linarith [h1, h4]
    simp only [Complex.star_def] at href
    rw [href]
    refine intervalIntegral.integral_congr (fun θ _ => ?_)
    have hcm_ref : circleMap 0 η (Real.pi - θ) = -star (circleMap 0 η θ) := by
      simp only [circleMap, zero_add, Complex.star_def, map_mul, Complex.conj_ofReal]
      have hexp : Complex.exp (((Real.pi - θ : ℝ) : ℂ) * Complex.I) =
          -starRingEnd ℂ (Complex.exp ((θ : ℂ) * Complex.I)) := by
        rw [← Complex.exp_conj, Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I]
        simp [map_mul, Complex.conj_ofReal, Complex.conj_I, div_eq_mul_inv, Complex.exp_neg]
      rw [hexp]; ring
    have hcm_norm : ‖circleMap 0 η θ‖ = η := by simp [abs_of_pos hη]
    rw [hcm_ref, htilde_odd (circleMap 0 η θ) (le_of_eq hcm_norm)]
    have hpk : poissonKernel 0 (-star u) (-star (circleMap 0 η θ)) = poissonKernel 0 u (circleMap 0 η θ) := by
      simp only [poissonKernel_def, sub_zero, norm_neg, norm_star]
      have hsub : -star (circleMap 0 η θ) - -star u = -star (circleMap 0 η θ - u) := by
        simp [map_sub]; ring
      rw [hsub, norm_neg, norm_star]
    simp only [Complex.star_def] at hpk ⊢
    rw [hpk]; ring
  have hP_imag_zero : ∀ y : ℝ, |y| < η → P ((y : ℂ) * Complex.I) = 0 := by
    intro y hy
    have hmem : (y : ℂ) * Complex.I ∈ Metric.ball (0 : ℂ) η := by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_I, mul_one]; exact hy
    have hself : -star ((y : ℂ) * Complex.I) = (y : ℂ) * Complex.I := by
      simp [Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I]
    have h1 := hP_odd ((y : ℂ) * Complex.I) hmem
    rw [hself] at h1
    linarith
  -- Boundary continuity of `P` on `closedBall 0 η`
  have hP_cont : ContinuousOn P (Metric.closedBall 0 η) := by
    intro ζ hζ
    by_cases hζ_in : ζ ∈ Metric.ball (0 : ℂ) η
    · exact ((hP_harm ζ hζ_in).1.continuousAt).continuousWithinAt
    · have hζ_sph : ζ ∈ Metric.sphere (0 : ℂ) η := by
        rw [Metric.mem_closedBall, dist_zero_right] at hζ
        rw [Metric.mem_ball, dist_zero_right] at hζ_in
        rw [Metric.mem_sphere, dist_zero_right]; linarith
      have hPζ : P ζ = htilde ζ := by dsimp [P]; rw [if_neg hζ_in]
      obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : ℂ) η).image_of_continuousOn htilde_cont).isBounded.subset_closedBall (0 : ℝ)
      have hM_bound : ∀ z ∈ Metric.closedBall (0 : ℂ) η, |htilde z| ≤ max M 1 := fun z hz =>
        le_trans (by simpa [Metric.mem_closedBall, Real.dist_eq] using hM ⟨z, hz, rfl⟩) (le_max_left _ _)
      rw [ContinuousWithinAt, hPζ, Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨δ, hδ, hδ_cont⟩ := Metric.continuousWithinAt_iff.mp (htilde_cont ζ hζ) (ε / 2) (half_pos hε)
      have hMpos : (0 : ℝ) < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      have hδ_rad : 0 < min (δ / 2) (ε * (δ / 2) ^ 2 / (16 * η * max M 1)) :=
        lt_min (half_pos hδ) (by positivity)
      refine Filter.eventually_of_mem (inter_mem_nhdsWithin _ (Metric.ball_mem_nhds ζ hδ_rad)) ?_
      rintro u ⟨hu_cb, hu_near⟩
      by_cases hu_ball : u ∈ Metric.ball (0 : ℂ) η
      · have hpk_one : Real.circleAverage (poissonKernel 0 u) 0 η = 1 := by
          have h1 := InnerProductSpace.HarmonicOnNhd.circleAverage_poissonKernel_smul
            (f := fun _ : ℂ => (1 : ℝ)) (c := 0) (R := η) (InnerProductSpace.harmonicOnNhd_const 1) hu_ball
          have heq : (poissonKernel 0 u • fun _ : ℂ => (1 : ℝ)) = poissonKernel 0 u := funext fun _ => mul_one _
          rw [heq] at h1; exact h1
        have hpk_cont : ContinuousOn (poissonKernel 0 u) (Metric.sphere 0 η) := by
          have heq : poissonKernel 0 u = fun z => (‖z‖ ^ 2 - ‖u‖ ^ 2) / ‖z - u‖ ^ 2 := by
            ext z; simp [poissonKernel_def]
          rw [heq]
          refine ((continuousOn_id.norm.pow 2).sub continuousOn_const).div
            (((continuousOn_id.sub continuousOn_const).norm.pow 2)) (fun z hz => ?_)
          have hzu : z - u ≠ 0 := by
            intro h0; have h1 : z = u := sub_eq_zero.mp h0
            rw [Metric.mem_sphere, dist_zero_right] at hz
            rw [Metric.mem_ball, dist_zero_right] at hu_ball
            rw [h1] at hz; linarith
          exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hzu)
        have hdiff : P u - htilde ζ =
            Real.circleAverage (fun z => poissonKernel 0 u z * (htilde z - htilde ζ)) 0 η := by
          dsimp [P]; rw [if_pos hu_ball]
          have hci1 : CircleIntegrable (fun z => poissonKernel 0 u z * htilde z) 0 η :=
            (hpk_cont.mul (htilde_cont.mono Metric.sphere_subset_closedBall)).circleIntegrable (le_of_lt hη)
          have hci2 : CircleIntegrable (fun z => poissonKernel 0 u z * htilde ζ) 0 η :=
            (hpk_cont.mul continuousOn_const).circleIntegrable (le_of_lt hη)
          have heq : (fun z => poissonKernel 0 u z * (htilde z - htilde ζ)) =
              (fun z => poissonKernel 0 u z * htilde z) - (fun z => poissonKernel 0 u z * htilde ζ) := by
            ext z; simp [mul_sub]
          rw [heq, Real.circleAverage_sub hci1 hci2]
          have hconst : Real.circleAverage (fun z => poissonKernel 0 u z * htilde ζ) 0 η = htilde ζ := by
            have h1 : Real.circleAverage (fun z => poissonKernel 0 u z * htilde ζ) 0 η =
                Real.circleAverage (poissonKernel 0 u) 0 η * htilde ζ := by
              simp only [Real.circleAverage, smul_eq_mul, intervalIntegral.integral_mul_const]; ring
            rw [h1, hpk_one, one_mul]
          change Real.circleAverage (fun z => poissonKernel 0 u z * htilde z) 0 η - htilde ζ = _
          linarith
        rw [Real.dist_eq, hdiff]
        have hu_norm_lt : ‖u‖ < η := by simpa [Metric.mem_ball, dist_zero_right] using hu_ball
        have hu_dist_δ : ‖u - ζ‖ < δ / 2 := by
          simpa [Metric.mem_ball, dist_eq_norm] using Metric.ball_subset_ball (min_le_left _ _) hu_near
        have hu_dist_eps : ‖u - ζ‖ < ε * (δ / 2) ^ 2 / (16 * η * max M 1) := by
          simpa [Metric.mem_ball, dist_eq_norm] using Metric.ball_subset_ball (min_le_right _ _) hu_near
        have hptwise : ∀ z ∈ Metric.sphere (0 : ℂ) η,
            |poissonKernel 0 u z * (htilde z - htilde ζ)| ≤ poissonKernel 0 u z * (ε / 2) + (ε / 4) := by
          intro z hz
          have hz_norm : ‖z‖ = η := by simpa [Metric.mem_sphere, dist_zero_right] using hz
          have hpk_nn : 0 ≤ poissonKernel 0 u z := by
            simp only [poissonKernel_def, sub_zero, hz_norm]
            exact div_nonneg (by nlinarith [norm_nonneg u]) (sq_nonneg _)
          rw [abs_mul, abs_of_nonneg hpk_nn]
          by_cases hclose : dist z ζ < δ
          · have hlt := hδ_cont (Metric.sphere_subset_closedBall hz) hclose
            rw [Real.dist_eq] at hlt
            have h1 : poissonKernel 0 u z * |htilde z - htilde ζ| ≤ poissonKernel 0 u z * (ε / 2) :=
              mul_le_mul_of_nonneg_left (le_of_lt hlt) hpk_nn
            linarith
          · push Not at hclose
            have hzu_ge : δ / 2 ≤ ‖z - u‖ := by
              rw [dist_eq_norm] at hclose
              have htri : ‖z - ζ‖ ≤ ‖z - u‖ + ‖u - ζ‖ := by
                calc ‖z - ζ‖ = ‖(z - u) + (u - ζ)‖ := by ring_nf
                  _ ≤ ‖z - u‖ + ‖u - ζ‖ := norm_add_le _ _
              linarith
            have hpk_small : poissonKernel 0 u z ≤ 2 * η * ‖u - ζ‖ / (δ / 2) ^ 2 := by
              simp only [poissonKernel_def, sub_zero, hz_norm]
              have hnum : η ^ 2 - ‖u‖ ^ 2 ≤ 2 * η * ‖u - ζ‖ := by
                have h1 : η - ‖u‖ ≤ ‖u - ζ‖ := by
                  have := norm_sub_norm_le ζ u
                  rw [show ‖ζ‖ = η by simpa [Metric.mem_sphere, dist_zero_right] using hζ_sph, norm_sub_rev] at this
                  exact this
                nlinarith [norm_nonneg u, hη]
              exact div_le_div₀ (by positivity) hnum (sq_pos_of_pos (half_pos hδ))
                (pow_le_pow_left₀ (le_of_lt (half_pos hδ)) hzu_ge 2)
            have hdiff_le : |htilde z - htilde ζ| ≤ 2 * max M 1 := by
              have h1 := hM_bound z (Metric.sphere_subset_closedBall hz)
              have h2 := hM_bound ζ hζ
              linarith [abs_sub (htilde z) (htilde ζ)]
            have hprod_le : poissonKernel 0 u z * |htilde z - htilde ζ| ≤ ε / 4 := by
              have hlt1 := (lt_div_iff₀ (by positivity : 0 < 16 * η * max M 1)).mp hu_dist_eps
              have hlt2 : (2 * η * ‖u - ζ‖ / (δ / 2) ^ 2) * (2 * max M 1) < ε / 4 := by
                have hden : 0 < (δ / 2) ^ 2 := sq_pos_of_pos (half_pos hδ)
                rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
                linarith
              have h1 := mul_le_mul hpk_small hdiff_le (abs_nonneg _) (by positivity)
              linarith
            have h2 : 0 ≤ poissonKernel 0 u z * (ε / 2) := mul_nonneg hpk_nn (by linarith)
            linarith
        have hci_abs : CircleIntegrable (fun z => |poissonKernel 0 u z * (htilde z - htilde ζ)|) 0 η :=
          ((hpk_cont.mul ((htilde_cont.mono Metric.sphere_subset_closedBall).sub continuousOn_const)).abs).circleIntegrable (le_of_lt hη)
        have hci_rhs : CircleIntegrable (fun z => poissonKernel 0 u z * (ε / 2) + ε / 4) 0 η :=
          ((hpk_cont.mul continuousOn_const).add continuousOn_const).circleIntegrable (le_of_lt hη)
        have habs_le : |Real.circleAverage (fun z => poissonKernel 0 u z * (htilde z - htilde ζ)) 0 η| ≤
            Real.circleAverage (fun z => |poissonKernel 0 u z * (htilde z - htilde ζ)|) 0 η := by
          simpa [Real.norm_eq_abs] using Real.norm_circleAverage_le_circleAverage_norm
            (f := fun z => poissonKernel 0 u z * (htilde z - htilde ζ)) (c := 0) (R := η)
        have hmono : Real.circleAverage (fun z => |poissonKernel 0 u z * (htilde z - htilde ζ)|) 0 η ≤
            Real.circleAverage (fun z => poissonKernel 0 u z * (ε / 2) + ε / 4) 0 η :=
          Real.circleAverage_mono hci_abs hci_rhs (fun z hz => hptwise z (by rwa [abs_of_pos hη] at hz))
        have hrhs_val : Real.circleAverage (fun z => poissonKernel 0 u z * (ε / 2) + ε / 4) 0 η =
            3 * ε / 4 := by
          have hci_a : CircleIntegrable (fun z => poissonKernel 0 u z * (ε / 2)) 0 η :=
            (hpk_cont.mul continuousOn_const).circleIntegrable (le_of_lt hη)
          have hci_b : CircleIntegrable (fun _ : ℂ => ε / 4) 0 η := circleIntegrable_const _ _ _
          have hadd := Real.circleAverage_add hci_a hci_b
          have hmul : Real.circleAverage (fun z => poissonKernel 0 u z * (ε / 2)) 0 η =
              Real.circleAverage (poissonKernel 0 u) 0 η * (ε / 2) := by
            simp only [Real.circleAverage, smul_eq_mul, intervalIntegral.integral_mul_const]; ring
          have hcst := Real.circleAverage_const (a := ε / 4) (c := 0) (R := η)
          change Real.circleAverage ((fun z => poissonKernel 0 u z * (ε / 2)) + (fun _ => ε / 4)) 0 η = _
          rw [hadd, hmul, hpk_one, hcst]
          ring
        linarith
      · have hPu : P u = htilde u := by dsimp [P]; rw [if_neg hu_ball]
        rw [hPu]
        have hlt : dist u ζ < δ := lt_trans
          (by simpa [Metric.mem_ball] using Metric.ball_subset_ball (min_le_left _ _) hu_near)
          (by linarith)
        exact lt_trans (hδ_cont hu_cb hlt) (by linarith)
  -- Identify `P = h` on `H_η := ball 0 η ∩ {Re > 0}` by the harmonic max/min principle!
  set H : Set ℂ := Metric.ball (0 : ℂ) η ∩ {u : ℂ | 0 < u.re}
  have hH_open : IsOpen H := Metric.isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)
  have hH_bdd : Bornology.IsBounded H := Metric.isBounded_ball.subset inter_subset_left
  have hclH_sub : closure H ⊆ Metric.closedBall (0 : ℂ) η ∩ {u : ℂ | 0 ≤ u.re} := by
    refine closure_minimal ?_ (Metric.isClosed_closedBall.inter (isClosed_le continuous_const Complex.continuous_re))
    rintro u ⟨hu1, hu2⟩
    exact ⟨Metric.ball_subset_closedBall hu1, le_of_lt (show 0 < u.re from hu2)⟩
  have hfrontH_eq : ∀ u ∈ frontier H, P u = h u := by
    intro u hu
    have hu_cl := hclH_sub (frontier_subset_closure hu)
    have hu_notH : u ∉ H := by intro hm; exact hu.2 (hH_open.interior_eq.symm ▸ hm)
    by_cases hre0 : u.re = 0
    · have hu_im : u = (u.im : ℂ) * Complex.I := by apply Complex.ext <;> simp [hre0]
      have him_le : |u.im| ≤ η := le_trans (Complex.abs_im_le_norm u)
        (by simpa [Metric.mem_closedBall, dist_zero_right] using hu_cl.1)
      rw [hu_im, hh_zero u.im him_le]
      by_cases hlt : |u.im| < η
      · exact hP_imag_zero u.im hlt
      · have hnotball : (u.im : ℂ) * Complex.I ∉ Metric.ball (0 : ℂ) η := by
          rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            Complex.norm_I, mul_one]; linarith
        dsimp [P]; rw [if_neg hnotball]; dsimp [htilde]
        rw [if_pos (by simp), hh_zero u.im him_le]
    · have hu_re_pos : 0 < u.re := lt_of_le_of_ne hu_cl.2 (Ne.symm hre0)
      have hnotball : u ∉ Metric.ball (0 : ℂ) η := fun hb => hu_notH ⟨hb, hu_re_pos⟩
      dsimp [P]; rw [if_neg hnotball]; dsimp [htilde]; rw [if_pos (show 0 ≤ u.re from hu_cl.2)]
  have hP_eq_h : ∀ u ∈ H, P u = h u := by
    have h1 := s2_harmonic_le_of_frontier_le hH_open hH_bdd (M := 0)
      ((hP_harm.mono inter_subset_left).sub hh_harm)
      ((hP_cont.mono (hclH_sub.trans inter_subset_left)).sub (hh_cont.mono hclH_sub))
      (fun u hu => by simp [hfrontH_eq u hu])
    have h2 := s2_harmonic_le_of_frontier_le hH_open hH_bdd (M := 0)
      (hh_harm.sub (hP_harm.mono inter_subset_left))
      ((hh_cont.mono hclH_sub).sub (hP_cont.mono (hclH_sub.trans inter_subset_left)))
      (fun u hu => by simp [hfrontH_eq u hu])
    intro u hu
    have ha := h1 u hu; have hb := h2 u hu
    simp only [Pi.sub_apply] at ha hb
    linarith
  -- Set `F u := F₀ u - F₀ 0`
  let F : ℂ → ℂ := fun u => F₀ u - F₀ 0
  have hF_diff : DifferentiableOn ℂ F (Metric.ball 0 η) := hF₀_diff.sub (differentiableOn_const _)
  have hF0 : F 0 = 0 := sub_self _
  have hF0_re : (F₀ 0).re = 0 := by
    rw [hF₀_re 0 (Metric.mem_ball_self hη)]
    simpa using hP_imag_zero 0 (by simpa using hη)
  have hF_re_P : ∀ u ∈ Metric.ball (0 : ℂ) η, (F u).re = P u := by
    intro u hu
    change (F₀ u - F₀ 0).re = P u
    rw [Complex.sub_re, hF₀_re u hu, hF0_re, sub_zero]
  have hF_re_h : ∀ u ∈ Metric.ball (0 : ℂ) η, 0 < u.re → (F u).re = h u := fun u hu hre =>
    (hF_re_P u hu).trans (hP_eq_h u ⟨hu, hre⟩)
  -- Show `(deriv F 0).im = 0` from `(F (y * I)).re = 0` for `|y| < η`
  have hF_hasDeriv0 : HasDerivAt F (deriv F 0) 0 :=
    (hF_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hη))).hasDerivAt
  have hderiv_im : (deriv F 0).im = 0 := by
    have hpath : HasDerivAt (fun y : ℝ => (y : ℂ) * Complex.I) Complex.I 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I
    have hF_fd : HasFDerivAt F (deriv F 0 • (1 : ℂ →L[ℝ] ℂ)) (((0 : ℝ) : ℂ) * Complex.I) := by
      simpa using hF_hasDeriv0.complexToReal_fderiv
    have hcomp : HasDerivAt (fun y : ℝ => F ((y : ℂ) * Complex.I)) (deriv F 0 * Complex.I) (0 : ℝ) := by
      simpa [Function.comp_def, smul_apply, one_apply_eq_self, smul_eq_mul] using hF_fd.comp_hasDerivAt (0 : ℝ) hpath
    have hre_d : HasDerivAt (fun y : ℝ => (F ((y : ℂ) * Complex.I)).re) (deriv F 0 * Complex.I).re (0 : ℝ) :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hcomp
    have hre_zero : (fun y : ℝ => (F ((y : ℂ) * Complex.I)).re) =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℝ) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hη] with y hy
      have hy_abs : |y| < η := by simpa [Metric.mem_ball, Real.dist_eq] using hy
      have hy_ball : (y : ℂ) * Complex.I ∈ Metric.ball (0 : ℂ) η := by
        rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_I, mul_one]; exact hy_abs
      rw [hF_re_P _ hy_ball, hP_imag_zero y hy_abs]
    have h0 := hre_d.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hre_zero)
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_sub] at h0
    linarith
  have hderiv_re_pos : 0 < (deriv F 0).re :=
    odd_reflection_deriv_re_pos hη hh_cont hh_pos htilde_odd htilde_cont hF0 hF_hasDeriv0 hF_re_P
  refine ⟨F, (deriv F 0).re, hderiv_re_pos, hF_diff, hF0, ?_, hF_re_h⟩
  apply Complex.ext <;> simp [hderiv_im]

/-! ### Part 2: Normalized Tangent-Disc Uniformization `ξ : U_s ≃ ℍ` -/

/-- Tangent disc characterization: for `w ≠ 0` and `s > 0`, `w ∈ tangentDisc v s ↔ 0 < (s v / w - 1/2).re`. -/
private lemma mem_tangentDisc_iff_re_pos {v w : ℂ} {s : ℝ} (hs : 0 < s) (hw : w ≠ 0) :
    w ∈ tangentDisc v s ↔ 0 < ((s : ℂ) * v / w - (1 / 2 : ℂ)).re := by
  have hw_pos : 0 < Complex.normSq w := Complex.normSq_pos.mpr hw
  have h1 : ‖w - (s : ℂ) * v‖ < s * ‖v‖ ↔ ‖w - (s : ℂ) * v‖ ^ 2 < (s * ‖v‖) ^ 2 := by
    constructor
    · intro h; nlinarith [norm_nonneg (w - (s : ℂ) * v), mul_nonneg (le_of_lt hs) (norm_nonneg v)]
    · intro h; nlinarith [norm_nonneg (w - (s : ℂ) * v), mul_nonneg (le_of_lt hs) (norm_nonneg v)]
  have h2 : ‖w - (s : ℂ) * v‖ ^ 2 - (s * ‖v‖) ^ 2 =
      -2 * Complex.normSq w * ((s : ℂ) * v / w - (1 / 2 : ℂ)).re := by
    have hns_sub : ‖w - (s : ℂ) * v‖ ^ 2 = Complex.normSq (w - (s : ℂ) * v) :=
      (Complex.normSq_eq_norm_sq _).symm
    have hns_v : ‖v‖ ^ 2 = Complex.normSq v := (Complex.normSq_eq_norm_sq _).symm
    rw [hns_sub, mul_pow, hns_v, Complex.sub_re, Complex.div_re,
      show ((1 / 2 : ℂ)).re = 1 / 2 by norm_num]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    have hne : w.re * w.re + w.im * w.im ≠ 0 := by
      simpa [Complex.normSq_apply] using ne_of_gt hw_pos
    have hne2 : w.re ^ 2 + w.im ^ 2 ≠ 0 := fun h0 => hne (by linear_combination h0)
    field_simp [hne, hne2]
    ring
  change ‖w - (s : ℂ) * v‖ < s * ‖v‖ ↔ _
  rw [h1]
  constructor
  · intro h; nlinarith [h2, hw_pos]
  · intro h; nlinarith [h2, hw_pos]

/-- Complete tangent-disc uniformization for any `s > 1/2`: constructs `ξ : U_s ≃ ℍ` with
    `W(z) / ξ(z) → 1` as `z → 0` within `U_s`, `ξ(f(s v / (W + 1/2))) = W + O(1)` at `∞`,
    and Corollary 2.2's kernel-to-secant bounds on `U_s`. -/
private lemma exists_tangentDisc_uniformization {d : ℕ} (hd : 2 ≤ d) {P : ℂ[X]} (hP : IsNormalized d P)
    {f : ℂ → ℂ} {ρ : ℝ} {v c₁ : ℂ}
    (hinv : IsFirstInverseBranch P f ρ) (hsing : IsFirstSingularTarget P f ρ v c₁)
    {s : ℝ} (hs : 1 / 2 < s) :
    let Us := connectedComponentIn (P.eval ⁻¹' tangentDisc v s) c₁
    HasNoHoles Us ∧
    c₁ ∈ Us ∧
    (∀ w ∈ Metric.ball (0 : ℂ) ρ ∩ tangentDisc v s, f w ∈ Us) ∧
    (∀ t : ℝ, 0 < t → t < 1 → f ((t : ℂ) * v) ∈ Us) ∧
    ∃ ξ : ℂ → ℂ,
      DifferentiableOn ℂ ξ Us ∧
      BijOn ξ Us rightHalfPlane ∧
      (∃ (R₀ C : ℝ), 0 < R₀ ∧ ∀ W : ℂ, 0 < W.re → s < ‖W + (1 / 2 : ℂ)‖ → R₀ ≤ ‖W‖ →
        ‖ξ (f ((s : ℂ) * v / (W + (1 / 2 : ℂ)))) - W‖ ≤ C) ∧
      (∀ z ∈ Us,
        2 * (ξ z).re / ((d : ℝ) * s ^ 2) ≤ ‖v‖ ^ 2 / ‖z‖ ^ 2 ∧
        (2 * (ξ z).re / (d : ℝ)) * (‖P.eval z‖ / (s * ‖v‖)) ^ 2 ≤ ‖P.eval z / z‖ ^ 2) := by
  intro Us
  have hρ : 0 < ρ := hinv.1
  have hv_norm : ‖v‖ = ρ := hsing.1
  have hv_pos : 0 < ‖v‖ := hv_norm.symm ▸ hρ
  have hv_ne : v ≠ 0 := norm_pos_iff.mp hv_pos
  have hs_pos : 0 < s := by linarith
  have hc₁_mem : c₁ ∈ P.eval ⁻¹' tangentDisc v s := by
    change ‖P.eval c₁ - (s : ℂ) * v‖ < s * ‖v‖
    rw [hsing.2.2.1]
    have heq : v - (s : ℂ) * v = ((1 - s : ℝ) : ℂ) * v := by push_cast; ring
    rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have habs : |1 - s| < s := abs_lt.mpr ⟨by linarith, by linarith⟩
    exact mul_lt_mul_of_pos_right habs hv_pos
  have hUs_noHoles : HasNoHoles Us := by
    have heq : P.eval ⁻¹' tangentDisc v s = {z : ℂ | ‖P.eval z - (s : ℂ) * v‖ < s * ‖v‖} := rfl
    rw [show Us = connectedComponentIn {z : ℂ | ‖P.eval z - (s : ℂ) * v‖ < s * ‖v‖} c₁ from by rw [← heq]]
    exact hasNoHoles_polySublevel_component P ((s : ℂ) * v) (s * ‖v‖) (by rw [hP.1]; omega) hc₁_mem
  have hUs_open : IsOpen Us := hUs_noHoles.1
  have hc₁_Us : c₁ ∈ Us := mem_connectedComponentIn hc₁_mem
  have h0_not_Us : (0 : ℂ) ∉ Us := by
    intro h0
    have hmem : ‖P.eval 0 - (s : ℂ) * v‖ < s * ‖v‖ := connectedComponentIn_subset _ c₁ h0
    rw [hP.2.1, zero_sub, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hs_pos)] at hmem
    exact lt_irrefl _ hmem
  -- Step 1: Radial lift `f(t v) ∈ Us` for all `t ∈ (0, 1)`, and `f '' (ball 0 ρ ∩ tangentDisc v s) ⊆ Us`
  have hrad_Us : ∀ t : ℝ, 0 < t → t < 1 → f ((t : ℂ) * v) ∈ Us := by
    have hball_mem : ∀ t ∈ Ioo (0 : ℝ) 1, (t : ℂ) * v ∈ Metric.ball (0 : ℂ) ρ := fun t ht => by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht.1), hv_norm]
      nlinarith [ht.2, hρ]
    have hpre : ∀ t ∈ Ioo (0 : ℝ) 1, f ((t : ℂ) * v) ∈ P.eval ⁻¹' tangentDisc v s := fun t ht => by
      change ‖P.eval (f ((t : ℂ) * v)) - (s : ℂ) * v‖ < s * ‖v‖
      rw [hinv.2.2.2.1 _ (hball_mem t ht)]
      have heq : (t : ℂ) * v - (s : ℂ) * v = ((t - s : ℝ) : ℂ) * v := by push_cast; ring
      rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_lt_mul_of_pos_right (abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩) hv_pos
    have hcont : ContinuousOn (fun t : ℝ => f ((t : ℂ) * v)) (Ioo 0 1) :=
      hinv.2.1.continuousOn.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn hball_mem
    obtain ⟨t₀, ht₀_mem, ht₀_Us⟩ : ∃ t₀ ∈ Ioo (0 : ℝ) 1, f ((t₀ : ℂ) * v) ∈ Us := by
      have hev := hsing.2.2.2.eventually (hUs_open.mem_nhds hc₁_Us)
      obtain ⟨a, ha1, ha_ev⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hev
      let t₀ : ℝ := (max a 0 + 1) / 2
      have ht₀0 : 0 < t₀ := by dsimp [t₀]; linarith [le_max_right a 0]
      have ht₀1 : t₀ < 1 := by dsimp [t₀]; linarith [max_lt ha1 zero_lt_one]
      have ht₀a : a < t₀ := by dsimp [t₀]; linarith [le_max_left a 0, max_lt ha1 zero_lt_one]
      exact ⟨t₀, ⟨ht₀0, ht₀1⟩, ha_ev ⟨ht₀a, ht₀1⟩⟩
    have hconn : IsPreconnected ((fun t : ℝ => f ((t : ℂ) * v)) '' Ioo 0 1) :=
      isPreconnected_Ioo.image _ hcont
    have hcomp_eq : connectedComponentIn (P.eval ⁻¹' tangentDisc v s) (f ((t₀ : ℂ) * v)) = Us :=
      (connectedComponentIn_eq ht₀_Us).symm
    intro t ht0 ht1
    rw [← hcomp_eq]
    exact hconn.subset_connectedComponentIn ⟨t₀, ht₀_mem, rfl⟩
      (by rintro _ ⟨u, hu, rfl⟩; exact hpre u hu) ⟨t, ⟨ht0, ht1⟩, rfl⟩
  have hf_inter_Us : ∀ w ∈ Metric.ball (0 : ℂ) ρ ∩ tangentDisc v s, f w ∈ Us := by
    have hconv : Convex ℝ (Metric.ball (0 : ℂ) ρ ∩ tangentDisc v s) :=
      (convex_ball 0 ρ).inter (by
        have heq : tangentDisc v s = Metric.ball ((s : ℂ) * v) (s * ‖v‖) := by
          ext w; simp [tangentDisc, Metric.mem_ball, dist_eq_norm]
        rw [heq]; exact convex_ball _ _)
    have hcont : ContinuousOn f (Metric.ball (0 : ℂ) ρ ∩ tangentDisc v s) :=
      hinv.2.1.continuousOn.mono inter_subset_left
    have hhalf_mem : ((1 / 2 : ℝ) : ℂ) * v ∈ Metric.ball (0 : ℂ) ρ ∩ tangentDisc v s := by
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num), hv_norm]
        linarith
      · change ‖((1 / 2 : ℝ) : ℂ) * v - (s : ℂ) * v‖ < s * ‖v‖
        have heq : ((1 / 2 : ℝ) : ℂ) * v - (s : ℂ) * v = ((1 / 2 - s : ℝ) : ℂ) * v := by push_cast; ring
        rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_lt_mul_of_pos_right (abs_lt.mpr ⟨by linarith, by linarith⟩) hv_pos
    have hhalf_Us : f (((1 / 2 : ℝ) : ℂ) * v) ∈ Us := hrad_Us (1 / 2) (by norm_num) (by norm_num)
    have hcomp_eq : connectedComponentIn (P.eval ⁻¹' tangentDisc v s) (f (((1 / 2 : ℝ) : ℂ) * v)) = Us :=
      (connectedComponentIn_eq hhalf_Us).symm
    have hsub : f '' (Metric.ball (0 : ℂ) ρ ∩ tangentDisc v s) ⊆
        connectedComponentIn (P.eval ⁻¹' tangentDisc v s) (f (((1 / 2 : ℝ) : ℂ) * v)) :=
      (hconv.isPreconnected.image f hcont).subset_connectedComponentIn
        ⟨_, hhalf_mem, rfl⟩ (by rintro _ ⟨w, hw, rfl⟩; show P.eval (f w) ∈ tangentDisc v s; rw [hinv.2.2.2.1 w hw.1]; exact hw.2)
    intro w hw
    rw [← hcomp_eq]
    exact hsub ⟨w, hw, rfl⟩
  -- Step 2: Riemann map `φ : Us ≃ 𝔻` with inverse `ψ : 𝔻 ≃ Us`
  obtain ⟨φ, ψ, hφ_diff, hψ_diff, hφ_bij, hψ_bij, hψφ, hφψ, _, _, _⟩ :=
    riemann_mapping_of_hasSqrt (isAnalyticallySimplyConnected_of_hasNoHoles hUs_noHoles)
      (fun huniv => h0_not_Us (by rw [huniv]; trivial)) hc₁_Us
  -- Step 3: Coordinate `w(u) = 2 s v u / (u + 1)` on half-disc `H_δ`, and boundary limit `‖φ(f(w(u)))‖ → 1`
  let wMap : ℂ → ℂ := fun u => 2 * (s : ℂ) * v * u / (u + 1)
  let δ₀ : ℝ := min (1 / 2) (1 / (8 * s))
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (by positivity)
  have hδ₀_le : δ₀ ≤ 1 / 2 := min_le_left _ _
  have hwMap_den_ne : ∀ u : ℂ, ‖u‖ ≤ δ₀ → u + 1 ≠ 0 := by
    intro u hu h0
    have : ‖u‖ = 1 := by
      have : u = -1 := eq_neg_of_add_eq_zero_left h0
      rw [this, norm_neg, norm_one]
    linarith
  have hwMap_ball : ∀ u : ℂ, ‖u‖ ≤ δ₀ → wMap u ∈ Metric.ball (0 : ℂ) ρ := by
    intro u hu
    rw [Metric.mem_ball, dist_zero_right]
    have hden_ge : 1 / 2 ≤ ‖u + 1‖ := by
      have h1 := norm_sub_norm_le (1 : ℂ) (-u)
      rw [norm_one, norm_neg, sub_neg_eq_add, add_comm] at h1
      linarith
    have hnum : ‖2 * (s : ℂ) * v * u‖ ≤ 2 * s * ρ * δ₀ := by
      rw [norm_mul, norm_mul, norm_mul, norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt hs_pos), hv_norm]
      have : 0 ≤ 2 * s * ρ := by positivity
      nlinarith
    dsimp [wMap]
    rw [norm_div, div_lt_iff₀ (by linarith)]
    have hδ_s : δ₀ ≤ 1 / (8 * s) := min_le_right _ _
    have h1 : 2 * s * ρ * δ₀ ≤ ρ / 4 := by
      have : 2 * s * δ₀ ≤ 1 / 4 := by
        have h2 := mul_le_mul_of_nonneg_left hδ_s (by positivity : 0 ≤ 2 * s)
        have h3 : 2 * s * (1 / (8 * s)) = 1 / 4 := by field_simp [ne_of_gt hs_pos]; ring
        linarith
      nlinarith
    nlinarith
  have hwMap_W : ∀ u : ℂ, u ≠ 0 → u + 1 ≠ 0 →
      (s : ℂ) * v / wMap u - (1 / 2 : ℂ) = 1 / (2 * u) := by
    intro u hu hu1
    have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs_pos)
    dsimp [wMap]
    field_simp [hsc, hv_ne, hu, hu1]
    ring
  have hwMap_in_Δ : ∀ u : ℂ, ‖u‖ ≤ δ₀ → 0 < u.re → wMap u ∈ tangentDisc v s := by
    intro u hu hre
    have hu_ne : u ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hre; linarith
    have hu1 : u + 1 ≠ 0 := hwMap_den_ne u hu
    have hw_ne : wMap u ≠ 0 := div_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hs_pos))) hv_ne) hu_ne) hu1
    rw [mem_tangentDisc_iff_re_pos hs_pos hw_ne, hwMap_W u hu_ne hu1]
    rw [one_div, Complex.inv_re]
    have hre2 : (2 * u).re = 2 * u.re := by simp
    rw [hre2]
    exact div_pos (by linarith) (Complex.normSq_pos.mpr (mul_ne_zero two_ne_zero hu_ne))
  have hwMap_not_Δ_imag : ∀ y : ℝ, |y| ≤ δ₀ → wMap ((y : ℂ) * Complex.I) ∉ tangentDisc v s := by
    intro y hy
    by_cases hy0 : y = 0
    · subst hy0
      change ¬ ‖wMap ((0 : ℝ) * Complex.I) - (s : ℂ) * v‖ < s * ‖v‖
      simp [wMap, abs_of_pos hs_pos]
    · have hu_ne : (y : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hy0) Complex.I_ne_zero
      have hu_norm : ‖(y : ℂ) * Complex.I‖ ≤ δ₀ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]; exact hy
      have hu1 : (y : ℂ) * Complex.I + 1 ≠ 0 := hwMap_den_ne _ hu_norm
      have hw_ne : wMap ((y : ℂ) * Complex.I) ≠ 0 := div_ne_zero
        (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hs_pos))) hv_ne) hu_ne) hu1
      rw [mem_tangentDisc_iff_re_pos hs_pos hw_ne, hwMap_W _ hu_ne hu1]
      rw [one_div, Complex.inv_re]
      simp [Complex.mul_re]
  let g : ℂ → ℂ := fun u => φ (f (wMap u))
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 δ₀ ∩ {u : ℂ | 0 < u.re}) := by
    intro u ⟨hu1, hu2⟩
    have hu_le : ‖u‖ ≤ δ₀ := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hu1)
    have hw_d : DifferentiableAt ℂ wMap u :=
      ((differentiableAt_const _).mul differentiableAt_id).div
        (differentiableAt_id.add (differentiableAt_const 1)) (hwMap_den_ne u hu_le)
    have hf_d : DifferentiableAt ℂ f (wMap u) :=
      hinv.2.1.differentiableAt (Metric.isOpen_ball.mem_nhds (hwMap_ball u hu_le))
    have hfw_Us : f (wMap u) ∈ Us := hf_inter_Us (wMap u) ⟨hwMap_ball u hu_le, hwMap_in_Δ u hu_le hu2⟩
    have hφ_d : DifferentiableAt ℂ φ (f (wMap u)) :=
      hφ_diff.differentiableAt (hUs_open.mem_nhds hfw_Us)
    exact (hφ_d.comp (wMap u) hf_d |>.comp u hw_d).differentiableWithinAt
  have hg_lt1 : ∀ u ∈ Metric.closedBall (0 : ℂ) δ₀, 0 < u.re → ‖g u‖ < 1 := by
    intro u hu hre
    have hu_le : ‖u‖ ≤ δ₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
    have hfw_Us : f (wMap u) ∈ Us := hf_inter_Us (wMap u) ⟨hwMap_ball u hu_le, hwMap_in_Δ u hu_le hre⟩
    exact mem_ball_zero_iff.mp (hφ_bij.mapsTo hfw_Us)
  -- Boundary limit `‖g u‖ → 1` as `u → i y` (`|y| ≤ δ₀`) from `closedBall 0 δ₀ ∩ {Re > 0}`
  have hg_bdry : ∀ y : ℝ, |y| ≤ δ₀ →
      Tendsto (fun u => ‖g u‖) (𝓝[Metric.closedBall (0 : ℂ) δ₀ ∩ {u : ℂ | 0 < u.re}] ((y : ℂ) * Complex.I)) (𝓝 1) := by
    intro y hy
    rw [Metric.tendsto_nhds]
    intro ε hε
    by_contra hnot
    -- Extract sequence `u_n → i y` in `closedBall 0 δ₀ ∩ {Re > 0}` with `‖g (u_n)‖ ≤ 1 - ε`!
    have hex_seq : ∀ n : ℕ, ∃ u ∈ Metric.closedBall (0 : ℂ) δ₀ ∩ {u : ℂ | 0 < u.re},
        dist u ((y : ℂ) * Complex.I) < 1 / ((n : ℝ) + 1) ∧ ε ≤ |‖g u‖ - 1| := by
      intro n
      by_contra hall
      push Not at hall
      apply hnot
      refine Filter.eventually_of_mem
        (inter_mem_nhdsWithin _ (Metric.ball_mem_nhds ((y : ℂ) * Complex.I) (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))) ?_
      rintro u ⟨huS, huB⟩
      rw [Real.dist_eq]
      exact hall u huS (by simpa [Metric.mem_ball] using huB)
    choose u hu_mem hu_dist hu_eps using hex_seq
    have hu_lim : Tendsto u atTop (𝓝 ((y : ℂ) * Complex.I)) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
      refine ⟨N, fun n hn => ?_⟩
      have hle : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by
        have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      exact lt_trans (hu_dist n) (lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) hle) hN)
    have hgu_le : ∀ n, g (u n) ∈ Metric.closedBall (0 : ℂ) (1 - min ε (1 / 2)) := by
      intro n
      have hlt1 := hg_lt1 (u n) (hu_mem n).1 (hu_mem n).2
      have hge := hu_eps n
      rw [abs_of_neg (by linarith)] at hge
      rw [Metric.mem_closedBall, dist_zero_right]
      have : min ε (1 / 2) ≤ ε := min_le_left _ _
      linarith
    obtain ⟨ζ_lim, hζ_cb, φ_sub, hφ_mono, hζ_lim⟩ :=
      (isCompact_closedBall (0 : ℂ) (1 - min ε (1 / 2))).tendsto_subseq hgu_le
    have hζ_ball : ζ_lim ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right] at hζ_cb
      rw [Metric.mem_ball, dist_zero_right]
      have : 0 < min ε (1 / 2) := lt_min hε (by norm_num)
      linarith
    have hψ_cont : ContinuousAt ψ ζ_lim :=
      (hψ_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hζ_ball)).continuousAt
    have hfw_sub_lim1 : Tendsto (fun k => f (wMap (u (φ_sub k)))) atTop (𝓝 (ψ ζ_lim)) := by
      have h1 := hψ_cont.tendsto.comp hζ_lim
      refine h1.congr (fun k => ?_)
      have hmem_Us : f (wMap (u (φ_sub k))) ∈ Us :=
        hf_inter_Us _ ⟨hwMap_ball _ (by simpa [Metric.mem_closedBall, dist_zero_right] using (hu_mem (φ_sub k)).1),
          hwMap_in_Δ _ (by simpa [Metric.mem_closedBall, dist_zero_right] using (hu_mem (φ_sub k)).1) (hu_mem (φ_sub k)).2⟩
      exact hψφ _ hmem_Us
    have hfw_cont : ContinuousAt (fun z => f (wMap z)) ((y : ℂ) * Complex.I) := by
      have hy_le : ‖(y : ℂ) * Complex.I‖ ≤ δ₀ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]; exact hy
      have hw_d : ContinuousAt wMap ((y : ℂ) * Complex.I) :=
        (((continuousAt_const.mul continuousAt_id).div (continuousAt_id.add continuousAt_const)
          (hwMap_den_ne _ hy_le)))
      have hf_d : ContinuousAt f (wMap ((y : ℂ) * Complex.I)) :=
        (hinv.2.1.differentiableAt (Metric.isOpen_ball.mem_nhds (hwMap_ball _ hy_le))).continuousAt
      exact hf_d.comp hw_d
    have hfw_sub_lim2 : Tendsto (fun k => f (wMap (u (φ_sub k)))) atTop (𝓝 (f (wMap ((y : ℂ) * Complex.I)))) :=
      hfw_cont.tendsto.comp (hu_lim.comp hφ_mono.tendsto_atTop)
    have heq : ψ ζ_lim = f (wMap ((y : ℂ) * Complex.I)) := tendsto_nhds_unique hfw_sub_lim1 hfw_sub_lim2
    have hmem_Us : f (wMap ((y : ℂ) * Complex.I)) ∈ Us := heq ▸ hψ_bij.mapsTo hζ_ball
    have hP_in : P.eval (f (wMap ((y : ℂ) * Complex.I))) ∈ tangentDisc v s :=
      connectedComponentIn_subset (P.eval ⁻¹' tangentDisc v s) c₁ hmem_Us
    have hy_le : ‖(y : ℂ) * Complex.I‖ ≤ δ₀ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]; exact hy
    rw [hinv.2.2.2.1 _ (hwMap_ball _ hy_le)] at hP_in
    exact hwMap_not_Δ_imag y hy hP_in
  -- Step 4: Shrink to `η ∈ (0, δ₀)` where `1/2 < ‖g u‖ < 1` on `closedBall 0 η ∩ {Re > 0}`, apply odd reflection!
  obtain ⟨η₀, hη₀_pos, hη₀_half⟩ : ∃ η₀ > 0, ∀ u ∈ Metric.closedBall (0 : ℂ) δ₀ ∩ {u : ℂ | 0 < u.re},
      ‖u‖ < η₀ → 1 / 2 < ‖g u‖ := by
    have h0 := Metric.tendsto_nhds.mp (hg_bdry 0 (by simp [le_of_lt hδ₀_pos])) (1 / 2) (by norm_num)
    have h0' : {u : ℂ | dist ‖g u‖ 1 < 1 / 2} ∈ 𝓝[Metric.closedBall (0 : ℂ) δ₀ ∩ {u : ℂ | 0 < u.re}] (0 : ℂ) :=
      Filter.eventually_iff.mp (by simpa only [Complex.ofReal_zero, zero_mul] using h0)
    obtain ⟨η₀, hη₀, hball⟩ := Metric.mem_nhdsWithin_iff.mp h0'
    refine ⟨η₀, hη₀, fun u hu hnorm => ?_⟩
    have hdist : dist ‖g u‖ 1 < 1 / 2 := hball ⟨by simpa [Metric.mem_ball, dist_zero_right] using hnorm, hu⟩
    rw [Real.dist_eq, abs_lt] at hdist
    linarith
  set η : ℝ := min (δ₀ / 2) (η₀ / 2)
  have hη_pos : 0 < η := lt_min (half_pos hδ₀_pos) (half_pos hη₀_pos)
  have hη_lt_δ₀ : η < δ₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hη_lt_η₀ : η < η₀ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hg_gt_half : ∀ u ∈ Metric.closedBall (0 : ℂ) η, 0 < u.re → 1 / 2 < ‖g u‖ := by
    intro u hu hre
    have hu_le : ‖u‖ ≤ η := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
    exact hη₀_half u ⟨by rw [Metric.mem_closedBall, dist_zero_right]; linarith, hre⟩ (by linarith)
  let hLog : ℂ → ℝ := fun u => if 0 < u.re then -Real.log ‖g u‖ else 0
  have hhLog_harm : InnerProductSpace.HarmonicOnNhd hLog (Metric.ball 0 η ∩ {u : ℂ | 0 < u.re}) := by
    intro u ⟨hu1, hu2⟩
    have hopen : IsOpen (Metric.ball (0 : ℂ) η ∩ {w : ℂ | 0 < w.re}) :=
      Metric.isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)
    have hgu_ne : g u ≠ 0 := by
      have := hg_gt_half u (Metric.ball_subset_closedBall hu1) hu2
      exact norm_pos_iff.mp (by linarith)
    have hg_an : AnalyticAt ℂ g u :=
      (hg_diff.mono (inter_subset_inter_left _ (Metric.ball_subset_ball (le_of_lt hη_lt_δ₀)))).analyticAt
        (hopen.mem_nhds ⟨hu1, hu2⟩)
    have hharm_log : InnerProductSpace.HarmonicAt (fun w => -Real.log ‖g w‖) u :=
      (hg_an.harmonicAt_log_norm hgu_ne).neg
    refine (InnerProductSpace.harmonicAt_congr_nhds ?_).mpr hharm_log
    filter_upwards [hopen.mem_nhds ⟨hu1, hu2⟩] with w ⟨_, hw2⟩
    dsimp [hLog]; rw [if_pos (show 0 < w.re from hw2)]
  have hhLog_cont : ContinuousOn hLog (Metric.closedBall 0 η ∩ {u : ℂ | 0 ≤ u.re}) := by
    intro u ⟨hu_cb, hu_re⟩
    by_cases hre0 : u.re = 0
    · have hu_im : u = (u.im : ℂ) * Complex.I := by apply Complex.ext <;> simp [hre0]
      have him_le : |u.im| ≤ δ₀ := le_trans (Complex.abs_im_le_norm u)
        (le_trans (by simpa [Metric.mem_closedBall, dist_zero_right] using hu_cb) (le_of_lt hη_lt_δ₀))
      have hlim_norm := (hg_bdry u.im him_le).mono_left
        (nhdsWithin_mono _ (inter_subset_inter_left _ (Metric.closedBall_subset_closedBall (le_of_lt hη_lt_δ₀))))
      have hlim_log : Tendsto (fun w => -Real.log ‖g w‖)
          (𝓝[Metric.closedBall (0 : ℂ) η ∩ {w : ℂ | 0 < w.re}] u) (𝓝 0) := by
        rw [hu_im]
        have h1 := ((Real.continuousAt_log one_ne_zero).neg.tendsto).comp hlim_norm
        simpa [Function.comp_def, Real.log_one] using h1
      rw [ContinuousWithinAt, show hLog u = 0 by dsimp [hLog]; rw [if_neg (by linarith)], Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨δ, hδ, hδ_ball⟩ := Metric.mem_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp hlim_log ε hε)
      refine Filter.eventually_of_mem (inter_mem_nhdsWithin _ (Metric.ball_mem_nhds u hδ)) ?_
      rintro w ⟨⟨hw_cb, hw_re⟩, hw_ball⟩
      by_cases hw0 : 0 < w.re
      · dsimp [hLog]; rw [if_pos hw0]
        exact hδ_ball ⟨hw_ball, ⟨hw_cb, hw0⟩⟩
      · dsimp [hLog]; rw [if_neg hw0, dist_self]; exact hε
    · have hu_pos : 0 < u.re := lt_of_le_of_ne hu_re (Ne.symm hre0)
      have hu_δ₀ : u ∈ Metric.ball (0 : ℂ) δ₀ ∩ {w : ℂ | 0 < w.re} :=
        ⟨Metric.closedBall_subset_ball hη_lt_δ₀ hu_cb, hu_pos⟩
      have hopen : IsOpen (Metric.ball (0 : ℂ) δ₀ ∩ {w : ℂ | 0 < w.re}) :=
        Metric.isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)
      have hg_cont : ContinuousAt g u := (hg_diff.differentiableAt (hopen.mem_nhds hu_δ₀)).continuousAt
      have hgu_ne : ‖g u‖ ≠ 0 := ne_of_gt (lt_trans (by norm_num) (hg_gt_half u hu_cb hu_pos))
      have hcont_at : ContinuousAt (fun w => -Real.log ‖g w‖) u :=
        (ContinuousAt.comp (g := Real.log) (f := fun w => ‖g w‖) (Real.continuousAt_log hgu_ne) hg_cont.norm).neg
      have hev : hLog =ᶠ[𝓝 u] fun w => -Real.log ‖g w‖ := by
        filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hu_pos] with w hw
        dsimp [hLog]; rw [if_pos hw]
      exact (hcont_at.congr hev.symm).continuousWithinAt
  have hhLog_pos : ∀ u ∈ Metric.closedBall (0 : ℂ) η, 0 < u.re → 0 < hLog u := by
    intro u hu hre
    dsimp [hLog]; rw [if_pos hre]
    have hlt1 := hg_lt1 u (Metric.closedBall_subset_closedBall (le_of_lt hη_lt_δ₀) hu) hre
    have hpos := lt_trans (by norm_num : (0 : ℝ) < 1 / 2) (hg_gt_half u hu hre)
    have : Real.log ‖g u‖ < 0 := Real.log_neg hpos hlt1
    linarith
  have hhLog_zero : ∀ y : ℝ, |y| ≤ η → hLog ((y : ℂ) * Complex.I) = 0 := by
    intro y _; dsimp [hLog]; rw [if_neg (by simp)]
  obtain ⟨G, α, hα_pos, hG_diff, hG0, hG_deriv0, hG_re⟩ :=
    odd_reflection_holomorphic_extension hη_pos hhLog_harm hhLog_cont hhLog_pos hhLog_zero
  -- Step 5: On `H_η := ball 0 η ∩ {Re > 0}`, `g u * exp (G u)` has constant modulus `1`, hence equals `e₀`!
  set Hη : Set ℂ := Metric.ball (0 : ℂ) η ∩ {u : ℂ | 0 < u.re}
  have hHη_open : IsOpen Hη := Metric.isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)
  have hHη_conn : IsPreconnected Hη := by
    have hrhp_conv : Convex ℝ {u : ℂ | 0 < u.re} := by
      intro x hx y hy a b ha hb hab
      change 0 < (a • x + b • y).re
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        rw [hb1]; linarith [show 0 < y.re from hy]
      · nlinarith [show 0 < x.re from hx, show 0 < y.re from hy]
    exact ((convex_ball (0 : ℂ) η).inter hrhp_conv).isPreconnected
  have hnorm_geG : ∀ u ∈ Hη, ‖g u * Complex.exp (G u)‖ = 1 := by
    intro u ⟨hu1, hu2⟩
    rw [norm_mul, Complex.norm_exp, hG_re u hu1 hu2]
    dsimp [hLog]; rw [if_pos (show 0 < u.re from hu2), Real.exp_neg, Real.exp_log (lt_trans (by norm_num) (hg_gt_half u (Metric.ball_subset_closedBall hu1) hu2))]
    exact mul_inv_cancel₀ (ne_of_gt (lt_trans (by norm_num) (hg_gt_half u (Metric.ball_subset_closedBall hu1) hu2)))
  have hu₀_mem : ((η / 2 : ℝ) : ℂ) ∈ Hη := by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
    · simp; linarith
  set e₀ : ℂ := g ((η / 2 : ℝ) : ℂ) * Complex.exp (G ((η / 2 : ℝ) : ℂ))
  have he₀_norm : ‖e₀‖ = 1 := hnorm_geG _ hu₀_mem
  have he₀_ne : e₀ ≠ 0 := norm_pos_iff.mp (by rw [he₀_norm]; exact one_pos)
  have hg_eq_exp : ∀ u ∈ Hη, g u = e₀ * Complex.exp (-G u) := by
    have hdiff_prod : DifferentiableOn ℂ (fun u => g u * Complex.exp (G u)) Hη :=
      (hg_diff.mono (inter_subset_inter_left _ (Metric.ball_subset_ball (le_of_lt hη_lt_δ₀)))).mul
        (hG_diff.mono inter_subset_left).cexp
    have hmax : IsMaxOn (fun u => ‖g u * Complex.exp (G u)‖) Hη ((η / 2 : ℝ) : ℂ) := by
      intro u hu
      change ‖g u * Complex.exp (G u)‖ ≤ ‖g ((η / 2 : ℝ) : ℂ) * Complex.exp (G ((η / 2 : ℝ) : ℂ))‖
      rw [hnorm_geG u hu, hnorm_geG _ hu₀_mem]
    have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hHη_conn hHη_open hdiff_prod hu₀_mem hmax
    intro u hu
    have h1 : g u * Complex.exp (G u) = e₀ := hconst hu
    calc g u = (g u * Complex.exp (G u)) * Complex.exp (-G u) := by
          rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
      _ = e₀ * Complex.exp (-G u) := by rw [h1]
  -- Step 6: Define `ξ z := ((α / 4 : ℝ) : ℂ) * (e₀ + φ z) / (e₀ - φ z)` and verify all properties!
  let ξ : ℂ → ℂ := fun z => ((α / 4 : ℝ) : ℂ) * (e₀ + φ z) / (e₀ - φ z)
  have hden_ne : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, e₀ - ζ ≠ 0 := by
    intro ζ hζ h0
    have h1 : ζ = e₀ := (sub_eq_zero.mp h0).symm
    rw [h1, Metric.mem_ball, dist_zero_right, he₀_norm] at hζ
    exact lt_irrefl 1 hζ
  have hξ_diff : DifferentiableOn ℂ ξ Us := by
    intro z hz
    have hφz := hφ_bij.mapsTo hz
    exact ((differentiableWithinAt_const _).mul ((differentiableWithinAt_const e₀).add (hφ_diff z hz))).div
      ((differentiableWithinAt_const e₀).sub (hφ_diff z hz)) (hden_ne (φ z) hφz)
  have hξ_bij : BijOn ξ Us rightHalfPlane := by
    have hre_pos : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, 0 < (((α / 4 : ℝ) : ℂ) * (e₀ + ζ) / (e₀ - ζ)).re := by
      intro ζ hζ
      have hζ1 : ‖ζ‖ < 1 := mem_ball_zero_iff.mp hζ
      have hne := hden_ne ζ hζ
      have hre_cay : ((e₀ + ζ) / (e₀ - ζ)).re = (1 - ‖ζ‖ ^ 2) / ‖e₀ - ζ‖ ^ 2 := by
        rw [Complex.div_re, Complex.normSq_eq_norm_sq]
        have hnum : (e₀ + ζ).re * (e₀ - ζ).re + (e₀ + ζ).im * (e₀ - ζ).im = 1 - ‖ζ‖ ^ 2 := by
          have he1 : e₀.re ^ 2 + e₀.im ^ 2 = 1 := by
            have := Complex.normSq_eq_norm_sq e₀
            rw [he₀_norm, one_pow, Complex.normSq_apply] at this; linarith
          have hζ2 : ζ.re ^ 2 + ζ.im ^ 2 = ‖ζ‖ ^ 2 := by
            have := Complex.normSq_eq_norm_sq ζ
            rw [Complex.normSq_apply] at this; linarith
          simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
          linarith
        rw [← add_div, hnum]
      rw [mul_div_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hre_cay]
      exact mul_pos (by linarith) (div_pos (by nlinarith [norm_nonneg ζ]) (sq_pos_of_pos (norm_pos_iff.mpr hne)))
    refine ⟨fun z hz => hre_pos (φ z) (hφ_bij.mapsTo hz), ?_, ?_⟩
    · intro z₁ hz₁ z₂ hz₂ heq
      have h1 := hden_ne (φ z₁) (hφ_bij.mapsTo hz₁)
      have h2 := hden_ne (φ z₂) (hφ_bij.mapsTo hz₂)
      have hαc : ((α / 4 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
      dsimp [ξ] at heq
      have hdiv : (e₀ + φ z₁) / (e₀ - φ z₁) = (e₀ + φ z₂) / (e₀ - φ z₂) := by
        rw [mul_div_assoc, mul_div_assoc] at heq
        exact mul_left_cancel₀ hαc heq
      have hcross : (e₀ + φ z₁) * (e₀ - φ z₂) = (e₀ + φ z₂) * (e₀ - φ z₁) :=
        (div_eq_div_iff h1 h2).mp hdiv
      have hφeq : φ z₁ = φ z₂ := by
        have h3 : 2 * e₀ * (φ z₁ - φ z₂) = 0 := by linear_combination hcross
        exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left (mul_ne_zero two_ne_zero he₀_ne))
      exact hφ_bij.injOn hz₁ hz₂ hφeq
    · intro w hw
      have hw_re : 0 < w.re := hw
      have hden : w + ((α / 4 : ℝ) : ℂ) ≠ 0 := by
        intro h0
        have := congrArg Complex.re h0
        simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at this
        linarith
      let ζ : ℂ := e₀ * (w - ((α / 4 : ℝ) : ℂ)) / (w + ((α / 4 : ℝ) : ℂ))
      have hζ_ball : ζ ∈ Metric.ball (0 : ℂ) 1 := by
        rw [Metric.mem_ball, dist_zero_right]
        dsimp [ζ]
        rw [norm_div, norm_mul, he₀_norm, one_mul, div_lt_one (norm_pos_iff.mpr hden)]
        have hdiff : ‖w + ((α / 4 : ℝ) : ℂ)‖ ^ 2 - ‖w - ((α / 4 : ℝ) : ℂ)‖ ^ 2 = α * w.re := by
          simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
            Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
            Complex.ofReal_re, Complex.ofReal_im]
          ring
        have hpos : 0 < α * w.re := mul_pos hα_pos hw_re
        nlinarith [norm_nonneg (w + ((α / 4 : ℝ) : ℂ)), norm_nonneg (w - ((α / 4 : ℝ) : ℂ))]
      refine ⟨ψ ζ, hψ_bij.mapsTo hζ_ball, ?_⟩
      dsimp [ξ]
      rw [hφψ ζ hζ_ball]
      have hne_sub : e₀ - ζ ≠ 0 := hden_ne ζ hζ_ball
      have h1 : e₀ + ζ = 2 * e₀ * w / (w + ((α / 4 : ℝ) : ℂ)) := by
        dsimp [ζ]; field_simp [hden]; ring
      have h2 : e₀ - ζ = 2 * e₀ * ((α / 4 : ℝ) : ℂ) / (w + ((α / 4 : ℝ) : ℂ)) := by
        dsimp [ζ]; field_simp [hden]; ring
      rw [h1, h2]
      have hαc : ((α / 4 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
      field_simp [hden, he₀_ne, hαc]
  -- Step 7: Asymptotics near `u = 0` via `dslope`!
  let E : ℂ → ℂ := fun u => 1 - Complex.exp (-G u)
  have hE_diff : DifferentiableOn ℂ E (Metric.ball 0 η) :=
    (differentiableOn_const 1).sub hG_diff.neg.cexp
  have hE0 : E 0 = 0 := by simp [E, hG0]
  have hE_deriv0 : HasDerivAt E (α : ℂ) 0 := by
    have hG_at : HasDerivAt G (α : ℂ) 0 := by
      have h1 := (hG_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hη_pos))).hasDerivAt
      rwa [hG_deriv0] at h1
    have hG_neg : HasDerivAt (fun u => -G u) (-(α : ℂ)) 0 := hG_at.neg
    have h1 := (hasDerivAt_const (0 : ℂ) (1 : ℂ)).sub hG_neg.cexp
    have h2 : (0 : ℂ) - Complex.exp (-G 0) * -(α : ℂ) = (α : ℂ) := by rw [hG0]; simp
    rw [h2] at h1; exact h1
  let q₁ : ℂ → ℂ := dslope E 0
  have hq₁_diff : DifferentiableOn ℂ q₁ (Metric.ball 0 η) :=
    (Complex.differentiableOn_dslope (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hη_pos))).mpr hE_diff
  have hq₁0 : q₁ 0 = (α : ℂ) := by
    dsimp [q₁]; rw [dslope_same, hE_deriv0.deriv]
  have hE_eq : ∀ u : ℂ, u * q₁ u = E u := fun u => by
    simpa [q₁, hE0, smul_eq_mul] using sub_smul_dslope E 0 u
  let N : ℂ → ℂ := fun u => ((α / 4 : ℝ) : ℂ) * (1 + Complex.exp (-G u)) - q₁ u / 2
  have hN_diff : DifferentiableOn ℂ N (Metric.ball 0 η) :=
    ((differentiableOn_const _).mul ((differentiableOn_const 1).add hG_diff.neg.cexp)).sub (hq₁_diff.div_const 2)
  have hN0 : N 0 = 0 := by
    dsimp [N]; rw [hG0, hq₁0, neg_zero, Complex.exp_zero]; push_cast; ring
  let q₂ : ℂ → ℂ := dslope N 0
  have hq₂_diff : DifferentiableOn ℂ q₂ (Metric.ball 0 η) :=
    (Complex.differentiableOn_dslope (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hη_pos))).mpr hN_diff
  have hN_eq : ∀ u : ℂ, u * q₂ u = N u := fun u => by
    simpa [q₂, hN0, smul_eq_mul] using sub_smul_dslope N 0 u
  have hq₁_cont0 : ContinuousAt q₁ 0 :=
    (hq₁_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hη_pos))).continuousAt
  have hq₂_cont0 : ContinuousAt q₂ 0 :=
    (hq₂_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hη_pos))).continuousAt
  have hαc_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hα_pos)
  have hdiff_cont0 : ContinuousAt (fun u => q₂ u / q₁ u) 0 :=
    hq₂_cont0.div hq₁_cont0 (by rwa [hq₁0])
  obtain ⟨η₁, hη₁_pos, hη₁_lt, hη₁_bd⟩ :
      ∃ η₁ : ℝ, 0 < η₁ ∧ η₁ < η ∧ ∃ C : ℝ, ∀ u ∈ Metric.ball (0 : ℂ) η₁, ‖q₂ u / q₁ u‖ ≤ C ∧ q₁ u ≠ 0 := by
    obtain ⟨r₁, hr₁, hr₁_bd⟩ := Metric.continuousAt_iff.mp hdiff_cont0 1 zero_lt_one
    obtain ⟨r₂, hr₂, hr₂_ne⟩ := Metric.mem_nhds_iff.mp (hq₁_cont0.eventually_ne (by rwa [hq₁0]))
    refine ⟨min (min r₁ r₂) (η / 2), lt_min (lt_min hr₁ hr₂) (half_pos hη_pos),
      lt_of_le_of_lt (min_le_right _ _) (by linarith), ‖q₂ 0 / q₁ 0‖ + 1, fun u hu => ?_⟩
    have hu1 : dist u 0 < r₁ := lt_of_lt_of_le (by simpa [Metric.mem_ball] using hu)
      (le_trans (min_le_left _ _) (min_le_left _ _))
    have hu2 : u ∈ Metric.ball (0 : ℂ) r₂ := Metric.ball_subset_ball
      (le_trans (min_le_left _ _) (min_le_right _ _)) hu
    have hd := hr₁_bd hu1
    rw [dist_eq_norm] at hd
    refine ⟨?_, hr₂_ne hu2⟩
    have htri := norm_sub_norm_le (q₂ u / q₁ u) (q₂ 0 / q₁ 0)
    linarith
  rcases hη₁_bd with ⟨C_asymp, hC_asymp⟩
  -- Key identity on `Hη`: `ξ (f (wMap u)) - 1 / (2 * u) = q₂ u / q₁ u`!
  have hξ_diff_eq : ∀ u ∈ Hη, u ∈ Metric.ball (0 : ℂ) η₁ →
      ξ (f (wMap u)) - 1 / (2 * u) = q₂ u / q₁ u := by
    intro u hu hu1
    have hu_ne : u ≠ 0 := fun h0 => by have hu2 : 0 < u.re := hu.2; rw [h0, Complex.zero_re] at hu2; linarith
    have hq1_ne : q₁ u ≠ 0 := (hC_asymp u hu1).2
    have hφ_eq : φ (f (wMap u)) = e₀ * Complex.exp (-G u) := hg_eq_exp u hu
    have hξ_val : ξ (f (wMap u)) = ((α / 4 : ℝ) : ℂ) * (1 + Complex.exp (-G u)) / (u * q₁ u) := by
      dsimp [ξ]
      rw [hφ_eq]
      have h1 : e₀ + e₀ * Complex.exp (-G u) = e₀ * (1 + Complex.exp (-G u)) := by ring
      have h2 : e₀ - e₀ * Complex.exp (-G u) = e₀ * (u * q₁ u) := by rw [hE_eq u]; dsimp [E]; ring
      rw [h1, h2]
      field_simp [he₀_ne, hu_ne, hq1_ne]
    rw [hξ_val]
    have hN_val := hN_eq u
    dsimp [N] at hN_val
    have hN_val' : ((α / 4 : ℝ) : ℂ) * (1 + Complex.exp (-G u)) = q₁ u / 2 + u * q₂ u := by
      linear_combination -hN_val
    rw [hN_val']
    field_simp [hu_ne, hq1_ne]
    ring
  -- Deduce `O(1)` bound in the `W`-coordinate for `‖W‖ ≥ R₀`!
  have hW_asymp : ∃ (R₀ C : ℝ), 0 < R₀ ∧ ∀ W : ℂ, 0 < W.re → s < ‖W + (1 / 2 : ℂ)‖ → R₀ ≤ ‖W‖ →
      ‖ξ (f ((s : ℂ) * v / (W + (1 / 2 : ℂ)))) - W‖ ≤ C := by
    refine ⟨1 / η₁, C_asymp, by positivity, fun W hWre hWs hWR => ?_⟩
    have hW_ne : W ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hWre; linarith
    have hW12_ne : W + (1 / 2 : ℂ) ≠ 0 := by
      intro h0
      have := congrArg Complex.re h0
      simp only [Complex.add_re, show ((1 / 2 : ℂ)).re = 1 / 2 by norm_num, Complex.zero_re] at this
      linarith
    let u : ℂ := 1 / (2 * W)
    have hu_re : 0 < u.re := by
      dsimp [u]; rw [one_div, Complex.inv_re]
      exact div_pos (by simp; linarith) (Complex.normSq_pos.mpr (mul_ne_zero two_ne_zero hW_ne))
    have hu_norm : ‖u‖ < η₁ := by
      dsimp [u]
      rw [one_div, norm_inv, norm_mul, norm_ofNat]
      have hW_pos : 0 < ‖W‖ := norm_pos_iff.mpr hW_ne
      have h1 : 2 / η₁ ≤ 2 * ‖W‖ := by
        have := mul_le_mul_of_nonneg_left hWR (by norm_num : (0 : ℝ) ≤ 2)
        linarith [show 2 * (1 / η₁) = 2 / η₁ by ring]
      rw [inv_lt_iff_one_lt_mul₀ (by positivity)]
      have : 2 * ‖W‖ * η₁ ≥ 2 := by
        have := mul_le_mul_of_nonneg_right h1 (le_of_lt hη₁_pos)
        rwa [div_mul_cancel₀ _ (ne_of_gt hη₁_pos)] at this
      linarith
    have hu_ball1 : u ∈ Metric.ball (0 : ℂ) η₁ := mem_ball_zero_iff.mpr hu_norm
    have hu_Hη : u ∈ Hη := ⟨Metric.ball_subset_ball (le_of_lt hη₁_lt) hu_ball1, hu_re⟩
    have hw_eq : wMap u = (s : ℂ) * v / (W + (1 / 2 : ℂ)) := by
      dsimp [wMap, u]
      have h1 : (1 : ℂ) / (2 * W) + 1 = (2 * W + 1) / (2 * W) := by field_simp [hW_ne]; ring
      have h2 : 2 * W + 1 ≠ 0 := by
        intro h0; apply hW12_ne; linear_combination h0 / 2
      rw [h1]
      field_simp [hW_ne, hW12_ne, h2]
    have h12u : 1 / (2 * u) = W := by dsimp [u]; field_simp [hW_ne]
    rw [← hw_eq, ← h12u, hξ_diff_eq u hu_Hη hu_ball1]
    exact (hC_asymp u hu_ball1).1
  -- Step 8: Verify `((s v / P z - 1/2) / ξ z) → 1` as `z → 0` within `Us`, then apply `cor_2_2_kernel_secant_bound`!
  have hξ_asymp : Tendsto (fun z => ((s : ℂ) * v / P.eval z - (1 / 2 : ℂ)) / ξ z) (𝓝[Us] 0) (𝓝 1) := by
    -- Near `0`, `P` is a local diffeomorphism with `f (P z) = z`!
    have hP_an : AnalyticAt ℂ (fun z : ℂ => P.eval z) 0 :=
      (P.differentiable.differentiableOn.analyticOnNhd isOpen_univ) 0 (Set.mem_univ 0)
    have hP'_ne : deriv (fun z : ℂ => P.eval z) 0 ≠ 0 := by
      rw [(P.hasDerivAt 0).deriv, hP.2.2]; exact one_ne_zero
    set loc : ℂ → ℂ := hP_an.hasStrictDerivAt.localInverse _ _ _ hP'_ne
    have hloc_left : ∀ᶠ z in 𝓝 (0 : ℂ), loc (P.eval z) = z :=
      hP_an.hasStrictDerivAt.eventually_left_inverse hP'_ne
    have hf_eq_loc : f =ᶠ[𝓝 (0 : ℂ)] loc := by
      have hf_cont0 : ContinuousAt f 0 :=
        (hinv.2.1.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ))).continuousAt
      have h1 : ∀ᶠ w in 𝓝 (0 : ℂ), loc (P.eval (f w)) = f w :=
        hf_cont0.eventually (by rwa [hinv.2.2.1])
      filter_upwards [h1, Metric.ball_mem_nhds (0 : ℂ) hρ] with w hw1 hwB
      rw [hinv.2.2.2.1 w hwB] at hw1
      exact hw1.symm
    have hP_cont0 : ContinuousAt (fun z : ℂ => P.eval z) 0 := P.continuous.continuousAt
    have hfP_ev : ∀ᶠ z in 𝓝 (0 : ℂ), f (P.eval z) = z := by
      have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), f (P.eval z) = loc (P.eval z) :=
        hP_cont0.eventually (by rwa [show (fun z => P.eval z) 0 = 0 from hP.2.1])
      filter_upwards [h1, hloc_left] with z hz1 hz2
      exact hz1.trans hz2
    -- Map `z ↦ u(z) := P z / (2 s v - P z)` tends to `0` as `z → 0`!
    let uOfZ : ℂ → ℂ := fun z => P.eval z / (2 * (s : ℂ) * v - P.eval z)
    have h2sv_ne : 2 * (s : ℂ) * v ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hs_pos))) hv_ne
    have huOfZ_lim : Tendsto uOfZ (𝓝[Us] 0) (𝓝 0) := by
      have h1 : Tendsto uOfZ (𝓝 0) (𝓝 0) := by
        have hc : ContinuousAt uOfZ 0 :=
          hP_cont0.div (continuousAt_const.sub hP_cont0) (by simpa [hP.2.1] using h2sv_ne)
        simpa [uOfZ, hP.2.1] using hc.tendsto
      exact h1.mono_left nhdsWithin_le_nhds
    -- On `Hη`, `(1 / (2 u)) / ξ(f(wMap u)) = (2 / α) * q₁ u / (1 + exp (-G u)) → 1`!
    have hquot_lim : Tendsto (fun u => ((2 / α : ℝ) : ℂ) * q₁ u / (1 + Complex.exp (-G u))) (𝓝 0) (𝓝 1) := by
      have hG_cont0 : ContinuousAt G 0 :=
        (hG_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hη_pos))).continuousAt
      have hden_cont : ContinuousAt (fun u => 1 + Complex.exp (-G u)) 0 :=
        continuousAt_const.add hG_cont0.neg.cexp
      have hden0 : 1 + Complex.exp (-G 0) = 2 := by rw [hG0]; norm_num
      have hc : ContinuousAt (fun u => ((2 / α : ℝ) : ℂ) * q₁ u / (1 + Complex.exp (-G u))) 0 :=
        (continuousAt_const.mul hq₁_cont0).div hden_cont (by rw [hden0]; exact two_ne_zero)
      have hval : ((2 / α : ℝ) : ℂ) * q₁ 0 / (1 + Complex.exp (-G 0)) = 1 := by
        rw [hq₁0, hden0]; push_cast; field_simp [hαc_ne]
      have ht := hc.tendsto; rwa [hval] at ht
    refine (hquot_lim.comp huOfZ_lim).congr' ?_
    have hu_small : ∀ᶠ z in 𝓝[Us] 0, uOfZ z ∈ Metric.ball (0 : ℂ) η₁ :=
      huOfZ_lim.eventually (Metric.ball_mem_nhds 0 hη₁_pos)
    have hP_small : ∀ᶠ z in 𝓝[Us] 0, ‖P.eval z‖ < s * ‖v‖ := by
      have h1 : Tendsto (fun z => ‖P.eval z‖) (𝓝 0) (𝓝 0) := by
        simpa [hP.2.1] using hP_cont0.norm.tendsto
      exact (h1.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds (mul_pos hs_pos hv_pos))
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hfP_ev, hu_small, hP_small] with z hzUs hfz hu1 hPs
    have hPz_Δ : P.eval z ∈ tangentDisc v s := connectedComponentIn_subset (P.eval ⁻¹' tangentDisc v s) c₁ hzUs
    have hPz_ne : P.eval z ≠ 0 := by
      intro h0
      have h1 : ‖P.eval z - (s : ℂ) * v‖ < s * ‖v‖ := hPz_Δ
      rw [h0, zero_sub, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hs_pos)] at h1
      exact lt_irrefl _ h1
    have hden_ne' : 2 * (s : ℂ) * v - P.eval z ≠ 0 := by
      intro h0
      have heq : P.eval z = 2 * (s : ℂ) * v := (sub_eq_zero.mp h0).symm
      rw [heq, norm_mul, norm_mul, norm_ofNat, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hs_pos)] at hPs
      linarith [mul_pos hs_pos hv_pos]
    set u := uOfZ z
    have hu_ne : u ≠ 0 := div_ne_zero hPz_ne hden_ne'
    have hu_p1_ne : u + 1 ≠ 0 := by
      have h1 : u + 1 = 2 * (s : ℂ) * v / (2 * (s : ℂ) * v - P.eval z) := by
        dsimp [u, uOfZ]; field_simp [hden_ne']; ring
      rw [h1]; exact div_ne_zero h2sv_ne hden_ne'
    have hw_u : wMap u = P.eval z := by
      dsimp [wMap, u, uOfZ]
      have h1 : P.eval z / (2 * (s : ℂ) * v - P.eval z) + 1 = 2 * (s : ℂ) * v / (2 * (s : ℂ) * v - P.eval z) := by
        field_simp [hden_ne']; ring
      have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs_pos)
      rw [h1]; field_simp [hden_ne', h2sv_ne, hsc]
    have hW_u : (s : ℂ) * v / P.eval z - (1 / 2 : ℂ) = 1 / (2 * u) := by
      rw [← hw_u]; exact hwMap_W u hu_ne hu_p1_ne
    have hu_re : 0 < u.re := by
      have hW_re : 0 < ((s : ℂ) * v / P.eval z - (1 / 2 : ℂ)).re :=
        (mem_tangentDisc_iff_re_pos hs_pos hPz_ne).mp hPz_Δ
      rw [hW_u, one_div, Complex.inv_re] at hW_re
      have h2u_pos : 0 < Complex.normSq (2 * u) := Complex.normSq_pos.mpr (mul_ne_zero two_ne_zero hu_ne)
      have : 0 < (2 * u).re := (div_pos_iff_of_pos_right h2u_pos).mp hW_re
      simpa using this
    have hu_Hη : u ∈ Hη := ⟨Metric.ball_subset_ball (le_of_lt hη₁_lt) hu1, hu_re⟩
    have hφ_eq : φ z = e₀ * Complex.exp (-G u) := by
      have h1 := hg_eq_exp u hu_Hη
      dsimp [g] at h1
      rwa [hw_u, hfz] at h1
    have hq1_ne : q₁ u ≠ 0 := (hC_asymp u hu1).2
    have h1pe_ne : 1 + Complex.exp (-G u) ≠ 0 := by
      intro h0
      have hφ_neg : φ z = -e₀ := by rw [hφ_eq]; linear_combination e₀ * h0
      have hnorm := congrArg norm hφ_neg
      rw [norm_neg, he₀_norm] at hnorm
      have hlt := mem_ball_zero_iff.mp (hφ_bij.mapsTo hzUs)
      linarith
    have hξ_val : ξ z = ((α / 4 : ℝ) : ℂ) * (1 + Complex.exp (-G u)) / (u * q₁ u) := by
      dsimp [ξ]
      rw [hφ_eq]
      have h1 : e₀ + e₀ * Complex.exp (-G u) = e₀ * (1 + Complex.exp (-G u)) := by ring
      have h2 : e₀ - e₀ * Complex.exp (-G u) = e₀ * (u * q₁ u) := by rw [hE_eq u]; dsimp [E]; ring
      rw [h1, h2]
      field_simp [he₀_ne, hu_ne, hq1_ne]
    change ((2 / α : ℝ) : ℂ) * q₁ u / (1 + Complex.exp (-G u)) = ((s : ℂ) * v / P.eval z - (1 / 2 : ℂ)) / ξ z
    rw [hW_u, hξ_val]
    have hα4_ne : ((α / 4 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    push_cast
    field_simp [hu_ne, hq1_ne, h1pe_ne, hαc_ne, hα4_ne]
    ring
  -- Step 9: Apply `cor_2_2_kernel_secant_bound`!
  have hcor : ∀ z ∈ Us,
      2 * (ξ z).re / ((d : ℝ) * s ^ 2) ≤ ‖v‖ ^ 2 / ‖z‖ ^ 2 ∧
      (2 * (ξ z).re / (d : ℝ)) * (‖P.eval z‖ / (s * ‖v‖)) ^ 2 ≤ ‖P.eval z / z‖ ^ 2 := by
    intro z hz
    exact cor_2_2_kernel_secant_bound hd hP hv_pos hs ⟨c₁, hc₁_mem, rfl⟩
      ⟨f, ρ, hρ, hinv.2.1, hinv.2.2.1, hinv.2.2.2.1, fun t ht0 htρ _ =>
        hrad_Us t ht0 (by rw [hv_norm] at htρ; exact (mul_lt_iff_lt_one_left hρ).mp htρ)⟩
      hξ_diff hξ_bij hξ_asymp hz
  exact ⟨hUs_noHoles, hc₁_Us, hf_inter_Us, hrad_Us, ξ, hξ_diff, hξ_bij, hW_asymp, hcor⟩

/-! ### Part 3: Proper Component Blaschke & Critical-Multiplicity Engine -/

/-- Properness of `B = μ ∘ P ∘ ψ : 𝔻 → 𝔻` for a biholomorphism `ψ : 𝔻 ≃ V` onto a connected
    component `V` of `P⁻¹(D)` and a biholomorphism `μ : D ≃ 𝔻` of a bounded open set `D`. -/
lemma s2_poly_bounded_preimage {d : ℕ} (hd : 2 ≤ d) {P : ℂ[X]} (hdeg : P.natDegree = d)
    (R : ℝ) : ∃ M : ℝ, 0 < M ∧ ∀ z : ℂ, ‖P.eval z‖ ≤ R → ‖z‖ ≤ M := by
  have hlead_ne : P.leadingCoeff ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr (by intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg; omega)
  have hlead_pos : 0 < ‖P.leadingCoeff‖ := norm_pos_iff.mpr hlead_ne
  set B : ℝ := ∑ j ∈ Finset.range d, ‖P.coeff j‖
  set M : ℝ := max 1 (max (2 * B / ‖P.leadingCoeff‖) (2 * max R 0 / ‖P.leadingCoeff‖ + 1))
  refine ⟨M, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun w hw => ?_⟩
  by_contra hgt; push Not at hgt
  have hw1 : 1 ≤ ‖w‖ := le_trans (le_max_left _ _) (le_of_lt hgt)
  have hsum : P.eval w = ∑ j ∈ Finset.range (d + 1), P.coeff j * w ^ j :=
    Polynomial.eval_eq_sum_range' (p := P) (by omega) w
  have htail : ‖P.eval w - P.leadingCoeff * w ^ d‖ ≤ B * ‖w‖ ^ (d - 1) := by
    rw [hsum, Finset.sum_range_succ, ← hdeg, ← Polynomial.leadingCoeff, hdeg, add_sub_cancel_right]
    calc
      ‖∑ j ∈ Finset.range d, P.coeff j * w ^ j‖ ≤ ∑ j ∈ Finset.range d, ‖P.coeff j * w ^ j‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range d, ‖P.coeff j‖ * ‖w‖ ^ (d - 1) :=
            Finset.sum_le_sum (fun j hj => by
              rw [norm_mul, norm_pow]
              exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw1 (by have := Finset.mem_range.mp hj; omega)) (norm_nonneg _))
      _ = B * ‖w‖ ^ (d - 1) := (Finset.sum_mul _ _ _).symm
  have htri : ‖P.leadingCoeff‖ * ‖w‖ ^ d - B * ‖w‖ ^ (d - 1) ≤ ‖P.eval w‖ := by
    have h1 := norm_sub_norm_le (P.leadingCoeff * w ^ d) (P.leadingCoeff * w ^ d - P.eval w)
    rw [sub_sub_cancel, norm_mul, norm_pow, norm_sub_rev] at h1; linarith
  have h1 : 2 * B ≤ ‖P.leadingCoeff‖ * ‖w‖ := by
    have := (div_lt_iff₀ hlead_pos).mp (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hgt)
    linarith
  have h2 : 2 * max R 0 < ‖P.leadingCoeff‖ * ‖w‖ := by
    have hgt2 : 2 * max R 0 / ‖P.leadingCoeff‖ < ‖w‖ := by
      linarith [lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hgt]
    have hmul := (div_lt_iff₀ hlead_pos).mp hgt2; linarith
  have hpow : ‖w‖ ^ d = ‖w‖ ^ (d - 1) * ‖w‖ := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
  have hpow_ge1 : 1 ≤ ‖w‖ ^ (d - 1) := one_le_pow₀ hw1
  have h3 : (‖P.leadingCoeff‖ / 2) * ‖w‖ ≤ ‖P.eval w‖ := by
    have ha : (‖P.leadingCoeff‖ / 2) * ‖w‖ * ‖w‖ ^ (d - 1) ≤ ‖P.leadingCoeff‖ * ‖w‖ ^ d - B * ‖w‖ ^ (d - 1) := by
      rw [hpow]; nlinarith [pow_nonneg (norm_nonneg w) (d - 1)]
    have hb : (‖P.leadingCoeff‖ / 2) * ‖w‖ ≤ (‖P.leadingCoeff‖ / 2) * ‖w‖ * ‖w‖ ^ (d - 1) := by
      nlinarith [mul_pos (half_pos hlead_pos) (lt_of_lt_of_le zero_lt_one hw1)]
    linarith
  linarith [le_max_left R 0]

lemma proper_of_component_riemann_map {d : ℕ} (hd : 2 ≤ d) {P : ℂ[X]} (hP : IsNormalized d P)
    {D : Set ℂ} (hD_open : IsOpen D) (hD_bdd : Bornology.IsBounded D)
    {c₀ : ℂ} (hc₀ : P.eval c₀ ∈ D)
    {φ ψ : ℂ → ℂ}
    (hφ_diff : DifferentiableOn ℂ φ (connectedComponentIn (P.eval ⁻¹' D) c₀))
    (hψ_bij : BijOn ψ (Metric.ball 0 1) (connectedComponentIn (P.eval ⁻¹' D) c₀))
    (hφψ : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, φ (ψ ζ) = ζ)
    {μ μ_inv : ℂ → ℂ}
    (hμ_bij : BijOn μ D (Metric.ball 0 1))
    (hμ_inv_cont : ContinuousOn μ_inv (Metric.ball 0 1))
    (hμ_inv_mem : ∀ w ∈ Metric.ball (0 : ℂ) 1, μ_inv w ∈ D)
    (hμ_left : ∀ z ∈ D, μ_inv (μ z) = z) :
    ∀ ε > 0, ∃ r ∈ Ioo (0 : ℝ) 1, ∀ ζ ∈ Metric.ball (0 : ℂ) 1, r ≤ ‖ζ‖ → 1 - ε < ‖μ (P.eval (ψ ζ))‖ := by
  set V : Set ℂ := connectedComponentIn (P.eval ⁻¹' D) c₀
  have hV_open : IsOpen V := (hD_open.preimage P.continuous).connectedComponentIn
  -- `V` is bounded since `D` is bounded and `deg P = d ≥ 2`!
  obtain ⟨R_D, hR_D⟩ := hD_bdd.subset_closedBall (0 : ℂ)
  obtain ⟨M, _, hM_bdd⟩ := s2_poly_bounded_preimage hd hP.1 (max R_D 1)
  have hV_bdd : ∀ z ∈ V, z ∈ Metric.closedBall (0 : ℂ) M := by
    intro z hz
    have hPz : P.eval z ∈ D := connectedComponentIn_subset (P.eval ⁻¹' D) c₀ hz
    have hle : ‖P.eval z‖ ≤ max R_D 1 :=
      le_trans (by simpa [Metric.mem_closedBall, dist_zero_right] using hR_D hPz) (le_max_left _ _)
    exact mem_closedBall_zero_iff.mpr (hM_bdd z hle)
  intro ε hε
  by_contra hnot
  push Not at hnot
  have hex_seq : ∀ n : ℕ, ∃ ζ ∈ Metric.ball (0 : ℂ) 1,
      1 - 1 / ((n : ℝ) + 2) ≤ ‖ζ‖ ∧ ‖μ (P.eval (ψ ζ))‖ ≤ 1 - ε := by
    intro n
    have hr_mem : 1 - 1 / ((n : ℝ) + 2) ∈ Ioo (0 : ℝ) 1 := by
      have h1 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      have h2 : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      exact ⟨by linarith, by linarith⟩
    exact hnot (1 - 1 / ((n : ℝ) + 2)) hr_mem
  choose ζ hζ_ball hζ_norm hB_le using hex_seq
  have hV_mem : ∀ n, ψ (ζ n) ∈ Metric.closedBall (0 : ℂ) M := fun n =>
    hV_bdd (ψ (ζ n)) (hψ_bij.mapsTo (hζ_ball n))
  obtain ⟨z_lim, _, s₁, hs₁_mono, hz_lim⟩ :=
    (isCompact_closedBall (0 : ℂ) M).tendsto_subseq hV_mem
  have hB_cb : ∀ k, μ (P.eval (ψ (ζ (s₁ k)))) ∈ Metric.closedBall (0 : ℂ) (1 - min ε (1 / 2)) := by
    intro k
    rw [Metric.mem_closedBall, dist_zero_right]
    have : min ε (1 / 2) ≤ ε := min_le_left _ _
    linarith [hB_le (s₁ k)]
  obtain ⟨w_lim, hw_cb, s₂, hs₂_mono, hw_lim⟩ :=
    (isCompact_closedBall (0 : ℂ) (1 - min ε (1 / 2))).tendsto_subseq hB_cb
  have hw_ball : w_lim ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right] at hw_cb
    rw [Metric.mem_ball, dist_zero_right]
    have : 0 < min ε (1 / 2) := lt_min hε (by norm_num)
    linarith
  have hP_lim1 : Tendsto (fun j => P.eval (ψ (ζ (s₁ (s₂ j))))) atTop (𝓝 (P.eval z_lim)) :=
    P.continuous.continuousAt.tendsto.comp (hz_lim.comp hs₂_mono.tendsto_atTop)
  have hP_lim2 : Tendsto (fun j => P.eval (ψ (ζ (s₁ (s₂ j))))) atTop (𝓝 (μ_inv w_lim)) := by
    have hcont := (hμ_inv_cont w_lim hw_ball).continuousAt (Metric.isOpen_ball.mem_nhds hw_ball)
    refine (hcont.tendsto.comp hw_lim).congr (fun j => ?_)
    exact hμ_left _ (connectedComponentIn_subset (P.eval ⁻¹' D) c₀ (hψ_bij.mapsTo (hζ_ball (s₁ (s₂ j)))))
  have hPz_eq : P.eval z_lim = μ_inv w_lim := tendsto_nhds_unique hP_lim1 hP_lim2
  have hPz_D : P.eval z_lim ∈ D := hPz_eq ▸ hμ_inv_mem w_lim hw_ball
  -- Since `z_lim ∈ closure V` and `P.eval z_lim ∈ D`, we get `z_lim ∈ V`!
  have hz_clV : z_lim ∈ closure V :=
    mem_closure_of_tendsto (hz_lim.comp hs₂_mono.tendsto_atTop)
      (Eventually.of_forall fun j => hψ_bij.mapsTo (hζ_ball (s₁ (s₂ j))))
  have hz_V : z_lim ∈ V := by
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp ((hD_open.preimage P.continuous).mem_nhds hPz_D)
    obtain ⟨w, hwV, hw_ball'⟩ := Metric.mem_closure_iff.mp hz_clV r hr
    have hw_in : w ∈ Metric.ball z_lim r := Metric.mem_ball.mpr (by rwa [dist_comm])
    have hconn : IsPreconnected (V ∪ Metric.ball z_lim r) :=
      isPreconnected_connectedComponentIn.union w hwV hw_in (convex_ball z_lim r).isPreconnected
    have hc₀_V : c₀ ∈ V := mem_connectedComponentIn hc₀
    exact hconn.subset_connectedComponentIn (Or.inl hc₀_V)
      (union_subset (connectedComponentIn_subset _ c₀) hball) (Or.inr (Metric.mem_ball_self hr))
  -- Now `ζ (s₁ (s₂ j)) = φ (ψ (ζ (s₁ (s₂ j)))) → φ z_lim ∈ ball 0 1`, contradicting `‖ζ n‖ → 1`!
  have hφ_cont : ContinuousAt φ z_lim := (hφ_diff.differentiableAt (hV_open.mem_nhds hz_V)).continuousAt
  have hζ_lim : Tendsto (fun j => ‖ζ (s₁ (s₂ j))‖) atTop (𝓝 ‖φ z_lim‖) := by
    have h1 := hφ_cont.norm.tendsto.comp (hz_lim.comp hs₂_mono.tendsto_atTop)
    refine h1.congr (fun j => ?_)
    dsimp only [Function.comp_def]
    rw [hφψ _ (hζ_ball (s₁ (s₂ j)))]
  have hζ_to1 : Tendsto (fun j => ‖ζ (s₁ (s₂ j))‖) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ?_ tendsto_const_nhds
      (Eventually.of_forall fun j => hζ_norm (s₁ (s₂ j)))
      (Eventually.of_forall fun j => le_of_lt (mem_ball_zero_iff.mp (hζ_ball (s₁ (s₂ j)))))
    have h0 : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
      have hinv0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.sub hinv0
    exact h0.comp (hs₁_mono.comp hs₂_mono).tendsto_atTop
  have hnorm1 : ‖φ z_lim‖ = 1 := tendsto_nhds_unique hζ_lim hζ_to1
  have hlt1 : ‖φ z_lim‖ < 1 := by
    have h1 : φ z_lim ∈ Metric.ball (0 : ℂ) 1 := by
      obtain ⟨ζ₀, hζ₀, hψζ₀⟩ := hψ_bij.surjOn hz_V
      rw [← hψζ₀, hφψ ζ₀ hζ₀]; exact hζ₀
    exact mem_ball_zero_iff.mp h1
  linarith

/-- Analytic order of a finite Blaschke critical factorization `∏ j, (z - u j) / (1 - star (u j) * z) * q z`
    at `ζ ∈ ball 0 1` equals the multiplicity of `ζ` in `List.ofFn u`. -/
lemma multiset_count_ofFn {m : ℕ} (u : Fin m → ℂ) (ζ : ℂ) :
    ((List.ofFn u : List ℂ) : Multiset ℂ).count ζ = (Finset.univ.filter (fun j : Fin m => u j = ζ)).card := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ]
    change (u 0 ::ₘ ((List.ofFn (fun j : Fin m => u j.succ) : List ℂ) : Multiset ℂ)).count ζ = _
    rw [Multiset.count_cons, ih (fun j : Fin m => u j.succ)]
    have hcard : (Finset.univ.filter (fun j : Fin (m + 1) => u j = ζ)).card =
        (if u 0 = ζ then 1 else 0) + (Finset.univ.filter (fun j : Fin m => u j.succ = ζ)).card := by
      rw [Finset.card_filter, Fin.sum_univ_succ, ← Finset.card_filter]
    rw [hcard]; by_cases h : u 0 = ζ
    · rw [if_pos h, if_pos h.symm]; ring
    · rw [if_neg h, if_neg (Ne.symm h)]; ring

lemma analyticOrderAt_blaschke_crit_fac {m : ℕ} {u : Fin m → ℂ} {q : ℂ → ℂ}
    (hu : ∀ j, ‖u j‖ < 1) (hq_diff : DifferentiableOn ℂ q (Metric.ball 0 1))
    (hq_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, q z ≠ 0) {ζ : ℂ} (hζ : ζ ∈ Metric.ball (0 : ℂ) 1) :
    analyticOrderAt (fun z => (∏ j : Fin m, (z - u j) / (1 - star (u j) * z)) * q z) ζ =
      ((((List.ofFn u : List ℂ) : Multiset ℂ).count ζ : ℕ) : ℕ∞) := by
  have hq_an : AnalyticAt ℂ q ζ := hq_diff.analyticAt (Metric.isOpen_ball.mem_nhds hζ)
  have hq_ord : analyticOrderAt q ζ = 0 := hq_an.analyticOrderAt_eq_zero.mpr (hq_ne ζ hζ)
  have hmb_an : ∀ j : Fin m, AnalyticAt ℂ (fun z => (z - u j) / (1 - star (u j) * z)) ζ := fun j =>
    (differentiableOn_mobiusDisk (hu j)).analyticAt (Metric.isOpen_ball.mem_nhds hζ)
  have hmb_ord : ∀ j : Fin m,
      analyticOrderAt (fun z => (z - u j) / (1 - star (u j) * z)) ζ = if u j = ζ then 1 else 0 := by
    intro j
    by_cases hju : u j = ζ
    · subst hju
      rw [if_pos rfl]
      exact (hmb_an j).analyticOrderAt_eq_natCast.mpr
        ⟨fun w => (1 - star (u j) * w)⁻¹,
          (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).inv
            (mobiusDisk_denom_ne_zero (hu j) (le_of_lt (mem_ball_zero_iff.mp hζ))),
          inv_ne_zero (mobiusDisk_denom_ne_zero (hu j) (le_of_lt (mem_ball_zero_iff.mp hζ))),
          Eventually.of_forall fun w => by simp [div_eq_mul_inv, smul_eq_mul]⟩
    · rw [if_neg hju]
      refine (hmb_an j).analyticOrderAt_eq_zero.mpr (fun h0 => ?_)
      have hd := mobiusDisk_denom_ne_zero (hu j) (le_of_lt (mem_ball_zero_iff.mp hζ))
      exact hju (sub_eq_zero.mp ((div_eq_zero_iff.mp h0).resolve_right hd)).symm
  have hprod_an : ∀ S : Finset (Fin m),
      AnalyticAt ℂ (fun z => ∏ j ∈ S, (z - u j) / (1 - star (u j) * z)) ζ := by
    intro S; induction S using Finset.induction_on with
    | empty => simpa using analyticAt_const
    | insert a S ha ih =>
      have heq : (fun z => ∏ j ∈ insert a S, (z - u j) / (1 - star (u j) * z)) =
          (fun z => ((z - u a) / (1 - star (u a) * z)) * ∏ j ∈ S, (z - u j) / (1 - star (u j) * z)) := by
        ext z; exact Finset.prod_insert ha
      rw [heq]; exact (hmb_an a).mul ih
  have hprod_ord : ∀ S : Finset (Fin m),
      analyticOrderAt (fun z => ∏ j ∈ S, (z - u j) / (1 - star (u j) * z)) ζ =
        ∑ j ∈ S, (if u j = ζ then (1 : ℕ∞) else 0) := by
    intro S; induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty]
      exact analyticAt_const.analyticOrderAt_eq_zero.mpr one_ne_zero
    | insert a S ha ih =>
      have heq : (fun z => ∏ j ∈ insert a S, (z - u j) / (1 - star (u j) * z)) =
          (fun z => ((z - u a) / (1 - star (u a) * z)) * ∏ j ∈ S, (z - u j) / (1 - star (u j) * z)) := by
        ext z; exact Finset.prod_insert ha
      rw [heq]
      change analyticOrderAt ((fun z => (z - u a) / (1 - star (u a) * z)) * (fun z => ∏ j ∈ S, (z - u j) / (1 - star (u j) * z))) ζ = _
      rw [analyticOrderAt_mul (hmb_an a) (hprod_an S), hmb_ord a, ih, Finset.sum_insert ha]
  change analyticOrderAt ((fun z => ∏ j : Fin m, (z - u j) / (1 - star (u j) * z)) * q) ζ = _
  rw [analyticOrderAt_mul (hprod_an Finset.univ) hq_an, hq_ord, add_zero, hprod_ord Finset.univ]
  have hcount : (((List.ofFn u : List ℂ) : Multiset ℂ).count ζ) =
      (Finset.univ.filter (fun j : Fin m => u j = ζ)).card := multiset_count_ofFn u ζ
  rw [hcount]
  have hsum_nat : (∑ j : Fin m, (if u j = ζ then (1 : ℕ∞) else 0)) =
      (((∑ j : Fin m, if u j = ζ then (1 : ℕ) else 0) : ℕ) : ℕ∞) := by
    push_cast
    refine Finset.sum_congr rfl (fun j _ => by split_ifs <;> simp)
  rw [hsum_nat, Finset.sum_boole]
  simp

/-- Analytic order of `w ↦ P'.eval (ψ w)` at `ζ` where `ψ` is analytic at `ζ` with `deriv ψ ζ ≠ 0`
    equals `P'.roots.count (ψ ζ)`. -/
lemma analyticOrderAt_poly_comp_bihol {Q : ℂ[X]} (hQ : Q ≠ 0) {ψ : ℂ → ℂ} {ζ : ℂ}
    (hψ_an : AnalyticAt ℂ ψ ζ) (hψ'_ne : deriv ψ ζ ≠ 0) :
    analyticOrderAt (fun w => Q.eval (ψ w)) ζ = ((Q.roots.count (ψ ζ) : ℕ) : ℕ∞) := by
  set c : ℂ := ψ ζ
  set k : ℕ := Q.rootMultiplicity c
  have hk_eq : Q.roots.count c = k := Polynomial.count_roots Q
  obtain ⟨R, hQR⟩ := Polynomial.pow_rootMultiplicity_dvd Q c
  have hRc_ne : R.eval c ≠ 0 := by
    intro h0
    obtain ⟨S, hRS⟩ := Polynomial.dvd_iff_isRoot.mpr h0
    have hdvd : (X - C c) ^ (k + 1) ∣ Q := by
      refine ⟨S, ?_⟩
      rw [hQR, hRS, pow_succ]; ring
    have hle := (Polynomial.le_rootMultiplicity_iff hQ).mpr hdvd
    omega
  have hR_an : AnalyticAt ℂ (fun w => R.eval (ψ w)) ζ :=
    AnalyticAt.comp (g := fun y => R.eval y) (f := ψ)
      ((R.differentiable.differentiableOn.analyticOnNhd isOpen_univ) c (Set.mem_univ c)) hψ_an
  have hR_ord : analyticOrderAt (fun w => R.eval (ψ w)) ζ = 0 :=
    hR_an.analyticOrderAt_eq_zero.mpr hRc_ne
  have hsub_an : AnalyticAt ℂ (fun w => ψ w - c) ζ := hψ_an.sub analyticAt_const
  have hsub_ord : analyticOrderAt (fun w => ψ w - c) ζ = 1 := by
    refine hsub_an.analyticOrderAt_eq_natCast.mpr ⟨dslope ψ ζ, ?_, ?_, ?_⟩
    · obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hψ_an.eventually_analyticAt
      exact ((Complex.differentiableOn_dslope (Metric.ball_mem_nhds ζ hr)).mpr
        (fun w hw => (hball w hw).differentiableAt.differentiableWithinAt)).analyticAt (Metric.ball_mem_nhds ζ hr)
    · rw [dslope_same]; exact hψ'_ne
    · exact Eventually.of_forall fun w => by
        simpa [c, smul_eq_mul] using (sub_smul_dslope ψ ζ w).symm
  have hpow_an : ∀ n : ℕ, AnalyticAt ℂ (fun w => (ψ w - c) ^ n) ζ := fun n => hsub_an.pow n
  have hpow_ord : ∀ n : ℕ, analyticOrderAt (fun w => (ψ w - c) ^ n) ζ = (n : ℕ∞) := by
    intro n; induction n with
    | zero =>
      simpa using (analyticAt_const (v := (1 : ℂ))).analyticOrderAt_eq_zero.mpr one_ne_zero
    | succ n ih =>
      have heq : (fun w => (ψ w - c) ^ (n + 1)) = (fun w => (ψ w - c) ^ n * (ψ w - c)) := by
        ext w; rw [pow_succ]
      rw [heq]
      change analyticOrderAt ((fun w => (ψ w - c) ^ n) * (fun w => ψ w - c)) ζ = _
      rw [analyticOrderAt_mul (hpow_an n) hsub_an, ih, hsub_ord]
      push_cast; rfl
  have hQR' : Q = (X - C c) ^ k * R := hQR
  have heq_fn : (fun w => Q.eval (ψ w)) = (fun w => (ψ w - c) ^ k * R.eval (ψ w)) := by
    ext w; rw [hQR']; simp
  rw [hk_eq, heq_fn]
  change analyticOrderAt ((fun w => (ψ w - c) ^ k) * (fun w => R.eval (ψ w))) ζ = _
  rw [analyticOrderAt_mul (hpow_an k) hR_an, hpow_ord k, hR_ord, add_zero]

/-- **Shared Component Blaschke + Critical-Multiplicity + Schwarz–Pick Engine:**
    Used by both Part 2a (`V_δ`) and Part 2b (`V_half ⊆ C_h`) to produce the critical-copy list,
    Blaschke radii, product bound `∏ u_j ≤ √σ`, and Schwarz–Pick height inequality. -/
private lemma component_blaschke_critical_bound {d : ℕ} (hd : 2 ≤ d) {P : ℂ[X]} (hP : IsNormalized d P)
    {D : Set ℂ} (hD_open : IsOpen D) (hD_bdd : Bornology.IsBounded D)
    {c₁ zstar : ℂ} (hc₁_D : P.eval c₁ ∈ D) (hc₁_crit : P.derivative.eval c₁ = 0)
    (hV_noHoles : HasNoHoles (connectedComponentIn (P.eval ⁻¹' D) c₁))
    (hV_ne_univ : connectedComponentIn (P.eval ⁻¹' D) c₁ ≠ univ)
    (hzstar_V : zstar ∈ connectedComponentIn (P.eval ⁻¹' D) c₁)
    {μ μ_inv : ℂ → ℂ}
    (hμ_diff : DifferentiableOn ℂ μ D)
    (hμ_bij : BijOn μ D (Metric.ball 0 1))
    (hμ_inv_cont : ContinuousOn μ_inv (Metric.ball 0 1))
    (hμ_inv_mem : ∀ w ∈ Metric.ball (0 : ℂ) 1, μ_inv w ∈ D)
    (hμ_left : ∀ z ∈ D, μ_inv (μ z) = z)
    (hμ_zstar : μ (P.eval zstar) = 0)
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    {γ₀ : ℝ → ℂ}
    (hγ₀_cont : ContinuousOn γ₀ (Ico 0 1))
    (hγ₀_V : ∀ τ ∈ Ico (0 : ℝ) 1, γ₀ τ ∈ connectedComponentIn (P.eval ⁻¹' D) c₁)
    (hγ₀_0 : γ₀ 0 = zstar)
    (hγ₀_val : ∀ τ ∈ Ico (0 : ℝ) 1, μ (P.eval (γ₀ τ)) = (τ : ℂ) * (σ : ℂ))
    (hγ₀_lim : Tendsto γ₀ (𝓝[<] 1) (𝓝 c₁))
    {ξ : ℂ → ℂ}
    (hξ_diff : DifferentiableOn ℂ ξ (connectedComponentIn (P.eval ⁻¹' D) c₁))
    (hξ_rhp : ∀ z ∈ connectedComponentIn (P.eval ⁻¹' D) c₁, 0 < (ξ z).re) :
    let V := connectedComponentIn (P.eval ⁻¹' D) c₁
    ∃ (m : ℕ) (pts : Fin m → ℂ) (u : Fin m → ℝ),
      ((List.ofFn pts : List ℂ) : Multiset ℂ) = (criticalCopies P).filter (fun c => c ∈ V) ∧
      (∀ j, 0 ≤ u j) ∧
      (∀ j, |(ξ zstar).re - (ξ (pts j)).re| / ((ξ zstar).re + (ξ (pts j)).re) ≤ u j) ∧
      (∏ j : Fin m, u j) ≤ Real.sqrt σ := by
  intro V
  have hV_open : IsOpen V := hV_noHoles.1
  have hc₁_V : c₁ ∈ V := mem_connectedComponentIn hc₁_D
  -- Step 1: Riemann map `φ_V : V ≃ 𝔻` with `φ_V zstar = 0` (`ψ_V 0 = zstar`)
  obtain ⟨φ_V, ψ_V, hφ_diff, hψ_diff, hφ_bij, hψ_bij, hψφ, hφψ, hφ0, _, _⟩ :=
    riemann_mapping_of_hasSqrt (isAnalyticallySimplyConnected_of_hasNoHoles hV_noHoles) hV_ne_univ hzstar_V
  have hψ0 : ψ_V 0 = zstar := by calc ψ_V 0 = ψ_V (φ_V zstar) := by rw [hφ0]
    _ = zstar := hψφ zstar hzstar_V
  -- Step 2: `B := μ ∘ P ∘ ψ_V : 𝔻 → 𝔻` is a proper holomorphic self-map of `𝔻`, hence a finite Blaschke product!
  let B : ℂ → ℂ := fun ζ => μ (P.eval (ψ_V ζ))
  have hB_diff : DifferentiableOn ℂ B (Metric.ball 0 1) := by
    intro ζ hζ
    have hψ_at : DifferentiableAt ℂ ψ_V ζ := hψ_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hζ)
    have hP_at : DifferentiableAt ℂ (fun z => P.eval z) (ψ_V ζ) := P.differentiableAt
    have hPz_D : P.eval (ψ_V ζ) ∈ D := connectedComponentIn_subset (P.eval ⁻¹' D) c₁ (hψ_bij.mapsTo hζ)
    have hμ_at : DifferentiableAt ℂ μ (P.eval (ψ_V ζ)) := hμ_diff.differentiableAt (hD_open.mem_nhds hPz_D)
    exact ((hμ_at.comp (ψ_V ζ) hP_at).comp ζ hψ_at).differentiableWithinAt
  have hB_maps : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, ‖B ζ‖ < 1 := fun ζ hζ =>
    mem_ball_zero_iff.mp (hμ_bij.mapsTo (connectedComponentIn_subset (P.eval ⁻¹' D) c₁ (hψ_bij.mapsTo hζ)))
  have hB_prop := proper_of_component_riemann_map hd hP hD_open hD_bdd hc₁_D
    hφ_diff hψ_bij hφψ hμ_bij hμ_inv_cont hμ_inv_mem hμ_left
  obtain ⟨k, lam, a, hlam, ha_lt, hB_blaschke⟩ :=
    proper_holomorphic_disk_is_blaschke hB_diff hB_maps hB_prop
  have hB0 : B 0 = 0 := by dsimp [B]; rw [hψ0, hμ_zstar]
  have hk_pos : 0 < k := by
    by_contra hk0
    have hkeq : k = 0 := Nat.eq_zero_of_not_pos hk0
    subst hkeq
    have h1 := hB_blaschke 0 (Metric.mem_ball_self zero_lt_one)
    rw [hB0] at h1
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at h1
    have h2 := congrArg norm h1
    rw [norm_zero, hlam] at h2
    norm_num at h2
  have hS_ne : (Finset.univ : Finset (Fin k)).Nonempty :=
    ⟨⟨0, hk_pos⟩, Finset.mem_univ _⟩
  let B_bl : ℂ → ℂ := fun ζ => lam * ∏ j : Fin k, (ζ - a j) / (1 - star (a j) * ζ)
  have hB_eq_bl : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, B ζ = B_bl ζ := fun ζ hζ => by
    simpa [B_bl, mobiusDisk] using hB_blaschke ζ hζ
  -- Step 3: Apply `lemma_2_3_blaschke_critical_product` along `γ := φ_V ∘ γ₀` to `φ_V c₁`!
  let γ : ℝ → ℂ := fun τ => φ_V (γ₀ τ)
  have hγ_cont : ContinuousOn γ (Ico 0 1) := hφ_diff.continuousOn.comp hγ₀_cont hγ₀_V
  have hγ_ball : ∀ τ ∈ Ico (0 : ℝ) 1, γ τ ∈ Metric.ball (0 : ℂ) 1 := fun τ hτ =>
    hφ_bij.mapsTo (hγ₀_V τ hτ)
  have hγ0 : γ 0 = 0 := by dsimp [γ]; rw [hγ₀_0, hφ0]
  have hγ_val : ∀ τ ∈ Ico (0 : ℝ) 1, B_bl (γ τ) = (τ : ℂ) * (σ : ℂ) := by
    intro τ hτ
    rw [← hB_eq_bl (γ τ) (hγ_ball τ hτ)]
    dsimp [B, γ]
    rw [hψφ _ (hγ₀_V τ hτ), hγ₀_val τ hτ]
  have hc₁_ball : φ_V c₁ ∈ Metric.ball (0 : ℂ) 1 := hφ_bij.mapsTo hc₁_V
  have hγ_lim : Tendsto γ (𝓝[<] 1) (𝓝 (φ_V c₁)) :=
    (hφ_diff.differentiableAt (hV_open.mem_nhds hc₁_V)).continuousAt.tendsto.comp hγ₀_lim
  have hB_deriv_eq : ∀ ζ ∈ Metric.ball (0 : ℂ) 1,
      deriv B_bl ζ = deriv μ (P.eval (ψ_V ζ)) * P.derivative.eval (ψ_V ζ) * deriv ψ_V ζ := by
    intro ζ hζ
    have hev : B_bl =ᶠ[𝓝 ζ] B :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hζ) (fun w hw => (hB_eq_bl w hw).symm)
    rw [hev.deriv_eq]
    have hψ_at : HasDerivAt ψ_V (deriv ψ_V ζ) ζ :=
      (hψ_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hζ)).hasDerivAt
    have hP_at : HasDerivAt (fun z => P.eval z) (P.derivative.eval (ψ_V ζ)) (ψ_V ζ) :=
      P.hasDerivAt (ψ_V ζ)
    have hPz_D : P.eval (ψ_V ζ) ∈ D := connectedComponentIn_subset (P.eval ⁻¹' D) c₁ (hψ_bij.mapsTo hζ)
    have hμ_at : HasDerivAt μ (deriv μ (P.eval (ψ_V ζ))) (P.eval (ψ_V ζ)) :=
      (hμ_diff.differentiableAt (hD_open.mem_nhds hPz_D)).hasDerivAt
    have hcomp := (hμ_at.comp (ψ_V ζ) hP_at).comp ζ hψ_at
    simpa [B, Function.comp_def, mul_assoc] using hcomp.deriv
  have hc₁_B_crit : deriv B_bl (φ_V c₁) = 0 := by
    rw [hB_deriv_eq (φ_V c₁) hc₁_ball, hψφ c₁ hc₁_V, hc₁_crit, mul_zero, zero_mul]
  obtain ⟨m, u_c, q, hu_lt, hq_diff, hq_ne, hfac, _, hprod_le, _⟩ :=
    lemma_2_3_blaschke_critical_product Finset.univ hS_ne lam hlam a (fun j _ => ha_lt j)
      (by change B_bl 0 = 0; rw [← hB_eq_bl 0 (Metric.mem_ball_self zero_lt_one), hB0])
      σ hσ0 hσ1 γ hγ_cont hγ_ball hγ0 hγ_val (φ_V c₁) hc₁_ball hγ_lim hc₁_B_crit
  -- Step 4: Map critical copies `pts j := ψ_V (u_c j)` and verify exact multiset equality!
  let pts : Fin m → ℂ := fun j => ψ_V (u_c j)
  let u_rad : Fin m → ℝ := fun j => ‖u_c j‖
  have hP'_ne : P.derivative ≠ 0 := by
    intro h0; have := congrArg (fun q : ℂ[X] => q.eval 0) h0; simp [hP.2.2] at this
  have hmultiset : ((List.ofFn pts : List ℂ) : Multiset ℂ) = (criticalCopies P).filter (fun c => c ∈ V) := by
    ext c
    by_cases hcV : c ∈ V
    · rw [Multiset.count_filter_of_pos hcV]
      set ζ : ℂ := φ_V c
      have hζ_ball : ζ ∈ Metric.ball (0 : ℂ) 1 := hφ_bij.mapsTo hcV
      have hψζ : ψ_V ζ = c := hψφ c hcV
      have hcnt_pts : ((List.ofFn pts : List ℂ) : Multiset ℂ).count c =
          ((List.ofFn u_c : List ℂ) : Multiset ℂ).count ζ := by
        have h1 : ∀ j : Fin m, pts j = c ↔ u_c j = ζ := fun j => by
          constructor
          · intro heq; exact hψ_bij.injOn (mem_ball_zero_iff.mpr (hu_lt j)) hζ_ball (heq.trans hψζ.symm)
          · intro heq; dsimp [pts]; rw [heq, hψζ]
        rw [multiset_count_ofFn, multiset_count_ofFn]
        congr 1; ext j; simp [h1 j]
      rw [hcnt_pts]
      -- Compare `analyticOrderAt (deriv B_bl) ζ` two ways!
      have hord1 : analyticOrderAt (deriv B_bl) ζ =
          ((((List.ofFn u_c : List ℂ) : Multiset ℂ).count ζ : ℕ) : ℕ∞) := by
        have hev : deriv B_bl =ᶠ[𝓝 ζ] fun z => (∏ j : Fin m, (z - u_c j) / (1 - star (u_c j) * z)) * q z :=
          Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hζ_ball) (fun w hw => hfac w hw)
        rw [analyticOrderAt_congr hev]
        exact analyticOrderAt_blaschke_crit_fac hu_lt hq_diff hq_ne hζ_ball
      have hord2 : analyticOrderAt (deriv B_bl) ζ = (((criticalCopies P).count c : ℕ) : ℕ∞) := by
        have hev : deriv B_bl =ᶠ[𝓝 ζ]
            fun w => (deriv μ (P.eval (ψ_V w)) * deriv ψ_V w) * P.derivative.eval (ψ_V w) := by
          filter_upwards [Metric.isOpen_ball.mem_nhds hζ_ball] with w hw
          rw [hB_deriv_eq w hw]; ring
        rw [analyticOrderAt_congr hev]
        have hψ_an : AnalyticAt ℂ ψ_V ζ := hψ_diff.analyticAt (Metric.isOpen_ball.mem_nhds hζ_ball)
        have hψ'_an : AnalyticAt ℂ (deriv ψ_V) ζ := hψ_an.deriv
        have hψ'_ne : deriv ψ_V ζ ≠ 0 := deriv_ne_zero_of_injOn Metric.isOpen_ball hψ_diff hψ_bij.injOn ζ hζ_ball
        have hPc_D : P.eval c ∈ D := connectedComponentIn_subset (P.eval ⁻¹' D) c₁ hcV
        have hμ'_an : AnalyticAt ℂ (fun w => deriv μ (P.eval (ψ_V w))) ζ := by
          have h1 : AnalyticAt ℂ (deriv μ) (P.eval c) :=
            (hμ_diff.analyticAt (hD_open.mem_nhds hPc_D)).deriv
          have h2 : AnalyticAt ℂ (fun w => P.eval (ψ_V w)) ζ :=
            AnalyticAt.comp (g := fun y => P.eval y) (f := ψ_V)
              (by rw [hψζ]; exact (P.differentiable.differentiableOn.analyticOnNhd isOpen_univ) c (Set.mem_univ c)) hψ_an
          exact AnalyticAt.comp (g := deriv μ) (f := fun w => P.eval (ψ_V w)) (by rw [hψζ]; exact h1) h2
        have hμ'_ne : deriv μ (P.eval (ψ_V ζ)) ≠ 0 := by
          rw [hψζ]; exact deriv_ne_zero_of_injOn hD_open hμ_diff hμ_bij.injOn (P.eval c) hPc_D
        have hfac_an : AnalyticAt ℂ (fun w => deriv μ (P.eval (ψ_V w)) * deriv ψ_V w) ζ :=
          hμ'_an.mul hψ'_an
        have hfac_ord : analyticOrderAt (fun w => deriv μ (P.eval (ψ_V w)) * deriv ψ_V w) ζ = 0 :=
          hfac_an.analyticOrderAt_eq_zero.mpr (mul_ne_zero hμ'_ne hψ'_ne)
        have hP'_an : AnalyticAt ℂ (fun w => P.derivative.eval (ψ_V w)) ζ :=
          AnalyticAt.comp (g := fun y => P.derivative.eval y) (f := ψ_V)
            (by rw [hψζ]; exact (P.derivative.differentiable.differentiableOn.analyticOnNhd isOpen_univ) c (Set.mem_univ c)) hψ_an
        change analyticOrderAt ((fun w => deriv μ (P.eval (ψ_V w)) * deriv ψ_V w) * (fun w => P.derivative.eval (ψ_V w))) ζ = _
        rw [analyticOrderAt_mul hfac_an hP'_an, hfac_ord, zero_add,
          analyticOrderAt_poly_comp_bihol hP'_ne hψ_an hψ'_ne, hψζ]
        rfl
      have hcast : ((((List.ofFn u_c : List ℂ) : Multiset ℂ).count ζ : ℕ) : ℕ∞) =
          (((criticalCopies P).count c : ℕ) : ℕ∞) := hord1.symm.trans hord2
      exact Nat.cast_injective hcast
    · rw [Multiset.count_filter_of_neg hcV]
      refine Multiset.count_eq_zero.mpr fun hmem => ?_
      rcases List.mem_ofFn.mp (Multiset.mem_coe.mp hmem) with ⟨j, rfl⟩
      exact hcV (hψ_bij.mapsTo (mem_ball_zero_iff.mpr (hu_lt j)))
  -- Step 5: Schwarz–Pick for `ξ ∘ ψ_V : 𝔻 → ℍ`
  have hsp : ∀ j : Fin m, |(ξ zstar).re - (ξ (pts j)).re| / ((ξ zstar).re + (ξ (pts j)).re) ≤ u_rad j := by
    intro j
    have hcomp_diff : DifferentiableOn ℂ (fun ζ => ξ (ψ_V ζ)) (Metric.ball 0 1) :=
      hξ_diff.comp hψ_diff hψ_bij.mapsTo
    have hcomp_rhp : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, 0 < (ξ (ψ_V ζ)).re :=
      fun ζ hζ => hξ_rhp (ψ_V ζ) (hψ_bij.mapsTo hζ)
    have h1 := schwarz_pick_disk_to_rhp hcomp_diff hcomp_rhp (mem_ball_zero_iff.mpr (hu_lt j))
    simpa [hψ0, pts, u_rad] using h1
  exact ⟨m, pts, u_rad, hmultiset, fun j => norm_nonneg (u_c j), hsp, hprod_le⟩

/-! ### Part 4: Part 2a — Localized Target Disc `V_δ` -/

private lemma section2_local_mass_heights {d : ℕ} (hd : 2 ≤ d) {P : ℂ[X]} (hP : IsNormalized d P)
    {f : ℂ → ℂ} {ρ : ℝ} {v c₁ : ℂ}
    (hinv : IsFirstInverseBranch P f ρ) (hsing : IsFirstSingularTarget P f ρ v c₁)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let s : ℝ := (1 + δ) / 2
    ∃ (m : ℕ) (pts : Fin m → ℂ) (X : ℝ) (u : Fin m → ℝ) (x : ℂ → ℝ),
      ((List.ofFn pts : List ℂ) : Multiset ℂ) =
        (criticalCopies P).filter (fun c => c ∈ localMassDomain P v c₁ δ) ∧
      0 < X ∧ s * δ / (4 - δ) ≤ X ∧
      (∀ c ∈ localMassDomain P v c₁ δ, 0 < x c) ∧ (∀ j, 0 ≤ u j) ∧
      (∀ j, |X - x (pts j)| / (X + x (pts j)) ≤ u j) ∧
      (∏ j, u j) ≤ Real.sqrt (1 / 4) ∧
      (∀ c ∈ criticalCopies P, c ∈ localMassDomain P v c₁ δ →
        (2 * x c / (d : ℝ)) * (‖P.eval c‖ / (s * ‖v‖)) ^ 2 ≤ ‖P.eval c / c‖ ^ 2) := by
  intro s
  have hρ : 0 < ρ := hinv.1
  have hv_norm : ‖v‖ = ρ := hsing.1
  have hv_pos : 0 < ‖v‖ := hv_norm.symm ▸ hρ
  have hv_ne : v ≠ 0 := norm_pos_iff.mp hv_pos
  have hs_gt : 1 / 2 < s := by dsimp [s]; linarith
  have hs_pos : 0 < s := by linarith
  set t : ℝ := s - 1 / 2
  have ht_eq : t = δ / 2 := by dsimp [t, s]; ring
  have ht_pos : 0 < t := by rw [ht_eq]; linarith
  -- Obtain tangent-disc uniformization `ξ : Us ≃ ℍ`
  obtain ⟨hUs_noHoles, _, hf_inter_Us, _, ξ, hξ_diff, hξ_bij, ⟨R₀, C₀, hR₀, hW_asymp⟩, hcor⟩ :=
    exists_tangentDisc_uniformization hd hP hinv hsing hs_gt
  set Us : Set ℂ := connectedComponentIn (P.eval ⁻¹' tangentDisc v s) c₁
  set D : Set ℂ := Metric.ball v (δ * ‖v‖)
  have hD_open : IsOpen D := Metric.isOpen_ball
  have hD_bdd : Bornology.IsBounded D := Metric.isBounded_ball
  have hD_sub_Δ : D ⊆ tangentDisc v s := by
    intro w hw
    change ‖w - (s : ℂ) * v‖ < s * ‖v‖
    have hw' : ‖w - v‖ < δ * ‖v‖ := by simpa [D, Metric.mem_ball, dist_eq_norm] using hw
    have htri : ‖w - (s : ℂ) * v‖ ≤ ‖w - v‖ + ‖((1 - s : ℝ) : ℂ) * v‖ := by
      have : w - (s : ℂ) * v = (w - v) + ((1 - s : ℝ) : ℂ) * v := by push_cast; ring
      rw [this]; exact norm_add_le _ _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by dsimp [s]; linarith)] at htri
    have hsum : δ * ‖v‖ + (1 - s) * ‖v‖ = s * ‖v‖ := by dsimp [s]; ring
    linarith
  have hc₁_D : P.eval c₁ ∈ D := by
    rw [hsing.2.2.1]; exact Metric.mem_ball_self (mul_pos hδ0 hv_pos)
  have hV_eq : localMassDomain P v c₁ δ = connectedComponentIn (P.eval ⁻¹' D) c₁ := by
    dsimp [localMassDomain, D]; congr 1; ext z; simp [Metric.mem_ball, dist_eq_norm]
  set V : Set ℂ := connectedComponentIn (P.eval ⁻¹' D) c₁
  have hV_noHoles : HasNoHoles V := by
    have heq : P.eval ⁻¹' D = {z : ℂ | ‖P.eval z - v‖ < δ * ‖v‖} := by
      ext z; simp [D, Metric.mem_ball, dist_eq_norm]
    rw [show V = connectedComponentIn {z : ℂ | ‖P.eval z - v‖ < δ * ‖v‖} c₁ from by dsimp [V]; rw [heq]]
    exact hasNoHoles_polySublevel_component P v (δ * ‖v‖) (by rw [hP.1]; omega) (by simpa [D, Metric.mem_ball, dist_eq_norm] using hc₁_D)
  have hV_ne_univ : V ≠ univ := fun huniv => by
    have h0 : P.eval 0 ∈ D := connectedComponentIn_subset (P.eval ⁻¹' D) c₁ (by change (0 : ℂ) ∈ V; rw [huniv]; trivial)
    rw [hP.2.1, Metric.mem_ball, dist_eq_norm, zero_sub, norm_neg] at h0
    nlinarith [hv_pos, hδ1]
  have hV_sub_Us : V ⊆ Us :=
    isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hc₁_D)
      ((connectedComponentIn_subset _ c₁).trans (preimage_mono hD_sub_Δ))
  -- Radial lift in `V` on `(1 - δ, 1)`
  have hrad_V : ∀ τ ∈ Ioo (1 - δ) 1, f ((τ : ℂ) * v) ∈ V := by
    have hball_m : ∀ τ ∈ Ioo (1 - δ) 1, (τ : ℂ) * v ∈ Metric.ball (0 : ℂ) ρ := fun τ hτ => by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [hτ.1]), hv_norm]; nlinarith [hτ.2, hρ]
    have hpre : ∀ τ ∈ Ioo (1 - δ) 1, f ((τ : ℂ) * v) ∈ P.eval ⁻¹' D := fun τ hτ => by
      change P.eval (f ((τ : ℂ) * v)) ∈ Metric.ball v (δ * ‖v‖)
      rw [hinv.2.2.2.1 _ (hball_m τ hτ), Metric.mem_ball, dist_eq_norm]
      have heq : (τ : ℂ) * v - v = ((τ - 1 : ℝ) : ℂ) * v := by push_cast; ring
      rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith [hτ.2])]
      nlinarith [hτ.1, hv_pos]
    have hcont : ContinuousOn (fun τ : ℝ => f ((τ : ℂ) * v)) (Ioo (1 - δ) 1) :=
      hinv.2.1.continuousOn.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn hball_m
    obtain ⟨τ₀, hτ₀_mem, hτ₀_V⟩ : ∃ τ₀ ∈ Ioo (1 - δ) 1, f ((τ₀ : ℂ) * v) ∈ V := by
      have hev := hsing.2.2.2.eventually (hV_noHoles.1.mem_nhds (mem_connectedComponentIn hc₁_D))
      obtain ⟨a, ha1, ha_ev⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hev
      let τ₀ : ℝ := (max a (1 - δ) + 1) / 2
      have hmax_lt : max a (1 - δ) < 1 := max_lt ha1 (by linarith)
      exact ⟨τ₀, ⟨by dsimp [τ₀]; linarith [le_max_right a (1 - δ)], by dsimp [τ₀]; linarith⟩,
        ha_ev ⟨by dsimp [τ₀]; linarith [le_max_left a (1 - δ)], by dsimp [τ₀]; linarith⟩⟩
    have hcomp_eq : connectedComponentIn (P.eval ⁻¹' D) (f ((τ₀ : ℂ) * v)) = V :=
      (connectedComponentIn_eq hτ₀_V).symm
    intro τ hτ
    rw [← hcomp_eq]
    exact (isPreconnected_Ioo.image _ hcont).subset_connectedComponentIn ⟨τ₀, hτ₀_mem, rfl⟩
      (by rintro _ ⟨u, hu, rfl⟩; exact hpre u hu) ⟨τ, hτ, rfl⟩
  -- Marked point `zstar = f ((1 - δ / 4) * v) ∈ V` and lower bound on `X = (ξ zstar).re` via `julia_lemma_shifted_rhp`!
  set zstar : ℂ := f (((1 - δ / 4 : ℝ) : ℂ) * v)
  have hzstar_V : zstar ∈ V := hrad_V (1 - δ / 4) ⟨by linarith, by linarith⟩
  let F : ℂ → ℂ := fun W => ξ (f ((s : ℂ) * v / (W + (1 / 2 : ℂ))))
  have hW_mem : ∀ W : ℂ, t < W.re →
      (s : ℂ) * v / (W + (1 / 2 : ℂ)) ∈ Metric.ball (0 : ℂ) ρ ∩ tangentDisc v s := by
    intro W hW
    have hW12_re : s < (W + (1 / 2 : ℂ)).re := by
      rw [Complex.add_re, show ((1 / 2 : ℂ)).re = 1 / 2 by norm_num]; linarith [show t = s - 1 / 2 from rfl]
    have hW12_norm : s < ‖W + (1 / 2 : ℂ)‖ := lt_of_lt_of_le hW12_re (Complex.re_le_norm _)
    have hW12_ne : W + (1 / 2 : ℂ) ≠ 0 := norm_pos_iff.mp (lt_trans hs_pos hW12_norm)
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, norm_div, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt hs_pos), hv_norm, div_lt_iff₀ (lt_trans hs_pos hW12_norm)]
      nlinarith
    · have hw_ne : (s : ℂ) * v / (W + (1 / 2 : ℂ)) ≠ 0 :=
        div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hs_pos)) hv_ne) hW12_ne
      rw [mem_tangentDisc_iff_re_pos hs_pos hw_ne]
      have h1 : (s : ℂ) * v / ((s : ℂ) * v / (W + (1 / 2 : ℂ))) - (1 / 2 : ℂ) = W := by
        have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs_pos)
        field_simp [hsc, hv_ne, hW12_ne]; ring
      rw [h1]; linarith
  have hF_diff : DifferentiableOn ℂ F {W : ℂ | t < W.re} := by
    intro W hW
    have hW12_ne : W + (1 / 2 : ℂ) ≠ 0 := by
      intro h0; have := congrArg Complex.re h0
      rw [Complex.add_re, show ((1 / 2 : ℂ)).re = 1 / 2 by norm_num, Complex.zero_re] at this
      linarith [show t < W.re from hW]
    have hdiv_at : DifferentiableAt ℂ (fun u => (s : ℂ) * v / (u + (1 / 2 : ℂ))) W :=
      (differentiableAt_const _).div (differentiableAt_id.add (differentiableAt_const _)) hW12_ne
    have hf_at : DifferentiableAt ℂ f ((s : ℂ) * v / (W + (1 / 2 : ℂ))) :=
      hinv.2.1.differentiableAt (Metric.isOpen_ball.mem_nhds (hW_mem W hW).1)
    have hξ_at : DifferentiableAt ℂ ξ (f ((s : ℂ) * v / (W + (1 / 2 : ℂ)))) :=
      hξ_diff.differentiableAt (hUs_noHoles.1.mem_nhds (hf_inter_Us _ (hW_mem W hW)))
    exact ((hξ_at.comp _ hf_at).comp W hdiv_at).differentiableWithinAt
  have hF_rhp : ∀ W : ℂ, t < W.re → 0 < (F W).re := fun W hW =>
    hξ_bij.mapsTo (hf_inter_Us _ (hW_mem W hW))
  have hF_asymp : ∃ C : ℝ, ∀ M : ℝ, max t 0 + 1 ≤ M → ‖F (M : ℂ) - (M : ℂ)‖ ≤ C := by
    let B : ℝ := max (max t 0 + 1) R₀
    have hcont : ContinuousOn (fun M : ℝ => ‖F (M : ℂ) - (M : ℂ)‖) (Icc (max t 0 + 1) B) := by
      refine continuous_norm.comp_continuousOn ?_
      exact (hF_diff.continuousOn.comp Complex.continuous_ofReal.continuousOn (fun M hM => by
        change t < ((M : ℂ)).re; simp; linarith [hM.1, le_max_left t 0])).sub Complex.continuous_ofReal.continuousOn
    obtain ⟨M₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨max t 0 + 1, left_mem_Icc.mpr (le_max_left _ _)⟩ hcont
    refine ⟨max C₀ ‖F (M₀ : ℂ) - (M₀ : ℂ)‖, fun M hM => ?_⟩
    by_cases hMB : M ≤ B
    · exact (hmax ⟨hM, hMB⟩).trans (le_max_right _ _)
    · push Not at hMB
      have hM_pos : 0 < M := by linarith [le_max_right t 0]
      have hM_gt_t : t < M := by linarith [le_max_left t 0]
      have hM_R₀ : R₀ ≤ ‖(M : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hM_pos)]
        exact le_trans (le_max_right _ _) (le_of_lt hMB)
      have hMs : s < ‖(M : ℂ) + (1 / 2 : ℂ)‖ := by
        have hre : s < ((M : ℂ) + (1 / 2 : ℂ)).re := by
          rw [Complex.add_re, Complex.ofReal_re, show ((1 / 2 : ℂ)).re = 1 / 2 by norm_num]
          linarith [show t = s - 1 / 2 from rfl]
        exact lt_of_lt_of_le hre (Complex.re_le_norm _)
      exact (hW_asymp (M : ℂ) (by simpa using hM_pos) hMs hM_R₀).trans (le_max_left _ _)
  set wstar : ℝ := s / (1 - δ / 4) - 1 / 2
  have hwstar_gt : t < wstar := by
    have h1 : 0 < 1 - δ / 4 := by linarith
    have h2 : s < s / (1 - δ / 4) := (lt_div_iff₀ h1).mpr (by nlinarith)
    dsimp [wstar, t]; linarith
  have hFwstar : F (wstar : ℂ) = ξ zstar := by
    dsimp [F, zstar]
    congr 2
    have hden_ne : ((1 - δ / 4 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs_pos)
    have h1 : (wstar : ℂ) + (1 / 2 : ℂ) = (s : ℂ) / ((1 - δ / 4 : ℝ) : ℂ) := by
      dsimp [wstar]; push_cast; ring
    rw [h1]; field_simp [hden_ne, hsc]
  have hX_low : s * δ / (4 - δ) ≤ (ξ zstar).re := by
    have hj := julia_lemma_shifted_rhp hF_diff hF_rhp hF_asymp (z := (wstar : ℂ)) (by simpa using hwstar_gt)
    rw [hFwstar, Complex.ofReal_re] at hj
    have halg : wstar - t = s * δ / (4 - δ) := by
      dsimp [wstar, t]; field_simp [show (1 - δ / 4 : ℝ) ≠ 0 by linarith, show (4 - δ : ℝ) ≠ 0 by linarith]; ring
    linarith
  -- Target biholomorphism `μ : D ≃ 𝔻` sending `P zstar = (1 - δ/4) v ↦ 0` and `v ↦ 1/4`!
  let μ : ℂ → ℂ := fun w => mobiusDisk (-((1 / 4 : ℝ) : ℂ)) ((w - v) / ((δ : ℂ) * v))
  let μ_inv : ℂ → ℂ := fun ζ => v + ((δ : ℂ) * v) * mobiusDisk ((1 / 4 : ℝ) : ℂ) ζ
  have ha14 : ‖(-((1 / 4 : ℝ) : ℂ))‖ < 1 := by simp; norm_num
  have ha14' : ‖((1 / 4 : ℝ) : ℂ)‖ < 1 := by simp; norm_num
  have hδv_ne : (δ : ℂ) * v ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hδ0)) hv_ne
  have hq_maps : ∀ w ∈ D, (w - v) / ((δ : ℂ) * v) ∈ Metric.ball (0 : ℂ) 1 := by
    intro w hw
    rw [Metric.mem_ball, dist_zero_right, norm_div, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt hδ0), div_lt_one (mul_pos hδ0 hv_pos)]
    simpa [D, Metric.mem_ball, dist_eq_norm] using hw
  have hμ_diff : DifferentiableOn ℂ μ D := by
    intro w hw
    have h1 : DifferentiableAt ℂ (fun u => (u - v) / ((δ : ℂ) * v)) w :=
      (differentiableAt_id.sub (differentiableAt_const v)).div_const _
    have h2 : DifferentiableAt ℂ (mobiusDisk (-((1 / 4 : ℝ) : ℂ))) ((w - v) / ((δ : ℂ) * v)) :=
      (differentiableOn_mobiusDisk ha14).differentiableAt (Metric.isOpen_ball.mem_nhds (hq_maps w hw))
    exact (h2.comp w h1).differentiableWithinAt
  have hμ_inv_cont : ContinuousOn μ_inv (Metric.ball 0 1) :=
    continuousOn_const.add (continuousOn_const.mul (differentiableOn_mobiusDisk ha14').continuousOn)
  have hμ_inv_mem : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, μ_inv ζ ∈ D := by
    intro ζ hζ
    dsimp [D, μ_inv]
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt hδ0)]
    have hlt := mobiusDisk_norm_lt_one ha14' (mem_ball_zero_iff.mp hζ)
    nlinarith [mul_pos hδ0 hv_pos]
  have hμ_left : ∀ w ∈ D, μ_inv (μ w) = w := by
    intro w hw
    dsimp [μ, μ_inv]
    have hinv_m : mobiusDisk ((1 / 4 : ℝ) : ℂ) (mobiusDisk (-((1 / 4 : ℝ) : ℂ)) ((w - v) / ((δ : ℂ) * v))) =
        (w - v) / ((δ : ℂ) * v) := by
      simpa using mobiusDisk_inv ha14 (mem_ball_zero_iff.mp (hq_maps w hw))
    rw [hinv_m, mul_div_cancel₀ _ hδv_ne, add_sub_cancel]
  have hμ_right : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, μ (μ_inv ζ) = ζ := by
    intro ζ hζ
    dsimp [μ, μ_inv]
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hδv_ne]
    exact mobiusDisk_inv ha14' (mem_ball_zero_iff.mp hζ)
  have hμ_bij : BijOn μ D (Metric.ball 0 1) :=
    ⟨fun w hw => mem_ball_zero_iff.mpr (mobiusDisk_norm_lt_one ha14 (mem_ball_zero_iff.mp (hq_maps w hw))),
     fun w₁ hw₁ w₂ hw₂ heq => by rw [← hμ_left w₁ hw₁, ← hμ_left w₂ hw₂, heq],
     fun ζ hζ => ⟨μ_inv ζ, hμ_inv_mem ζ hζ, hμ_right ζ hζ⟩⟩
  have hμ_zstar : μ (P.eval zstar) = 0 := by
    have hP_z : P.eval zstar = ((1 - δ / 4 : ℝ) : ℂ) * v := hinv.2.2.2.1 _ (by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by linarith), hv_norm]; nlinarith)
    dsimp [μ, mobiusDisk]
    rw [hP_z]
    have hq : (((1 - δ / 4 : ℝ) : ℂ) * v - v) / ((δ : ℂ) * v) = -((1 / 4 : ℝ) : ℂ) := by
      push_cast; field_simp [Complex.ofReal_ne_zero.mpr (ne_of_gt hδ0), hv_ne]; ring
    rw [hq, sub_self, zero_div]
  -- Radial lift `γ₀(τ) = f ((1 - (4 * (1 - τ) / (16 - τ)) * δ) * v)` for `τ ∈ [0, 1)`
  let lam_fn : ℝ → ℝ := fun τ => 1 - (4 * (1 - τ) / (16 - τ)) * δ
  let γ₀ : ℝ → ℂ := fun τ => f ((lam_fn τ : ℂ) * v)
  have hlam_fn_mem : ∀ τ ∈ Ico (0 : ℝ) 1, lam_fn τ ∈ Ioo (1 - δ) 1 := by
    intro τ hτ
    have hden : 0 < 16 - τ := by linarith [hτ.2]
    have hfrac_pos : 0 < 4 * (1 - τ) / (16 - τ) := div_pos (by linarith [hτ.2]) hden
    have hfrac_lt1 : 4 * (1 - τ) / (16 - τ) < 1 := (div_lt_one hden).mpr (by linarith [hτ.1])
    dsimp [lam_fn]; exact ⟨by nlinarith, by nlinarith⟩
  have hγ₀_V : ∀ τ ∈ Ico (0 : ℝ) 1, γ₀ τ ∈ V := fun τ hτ => hrad_V (lam_fn τ) (hlam_fn_mem τ hτ)
  have hlam_fn_cont : ContinuousOn lam_fn (Ico 0 1) :=
    continuousOn_const.sub (((continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).div
      (continuousOn_const.sub continuousOn_id) (fun τ hτ => by change (16 : ℝ) - τ ≠ 0; linarith [hτ.2])).mul continuousOn_const)
  have hγ₀_cont : ContinuousOn γ₀ (Ico 0 1) := by
    refine hinv.2.1.continuousOn.comp
      ((Complex.continuous_ofReal.continuousOn.comp hlam_fn_cont (mapsTo_univ _ _)).mul continuousOn_const) ?_
    intro τ hτ
    have h1 := hlam_fn_mem τ hτ
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [h1.1]), hv_norm]; nlinarith [h1.2, hρ]
  have hγ₀_0 : γ₀ 0 = zstar := by
    dsimp [γ₀, zstar, lam_fn]; congr 2; push_cast; ring
  have hγ₀_val : ∀ τ ∈ Ico (0 : ℝ) 1, μ (P.eval (γ₀ τ)) = (τ : ℂ) * ((1 / 4 : ℝ) : ℂ) := by
    intro τ hτ
    have h1 := hlam_fn_mem τ hτ
    have hPγ : P.eval (γ₀ τ) = (lam_fn τ : ℂ) * v := hinv.2.2.2.1 _ (by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [h1.1]), hv_norm]; nlinarith [h1.2, hρ])
    dsimp [μ, mobiusDisk]
    rw [hPγ]
    have hq : ((lam_fn τ : ℂ) * v - v) / ((δ : ℂ) * v) = -(((4 * (1 - τ) / (16 - τ) : ℝ) : ℂ)) := by
      dsimp [lam_fn]; push_cast
      field_simp [Complex.ofReal_ne_zero.mpr (ne_of_gt hδ0), hv_ne,
        show (16 - (τ : ℂ)) ≠ 0 from by
          have : (16 - τ : ℝ) ≠ 0 := by linarith [hτ.2]
          exact_mod_cast this]
      ring
    rw [hq]
    have h16_ne : (16 - (τ : ℂ)) ≠ 0 := by
      have : (16 - τ : ℝ) ≠ 0 := by linarith [hτ.2]
      exact_mod_cast this
    have hden_ne : 1 - star (-((1 / 4 : ℝ) : ℂ)) * -(((4 * (1 - τ) / (16 - τ) : ℝ) : ℂ)) ≠ 0 := by
      simp only [Complex.star_def, map_neg, Complex.conj_ofReal]
      have hreal : (1 : ℝ) - (1 / 4) * (4 * (1 - τ) / (16 - τ)) ≠ 0 := by
        have hden : 0 < 16 - τ := by linarith [hτ.2]
        have : (1 / 4) * (4 * (1 - τ) / (16 - τ)) < 1 := by
          rw [show (1 / 4 : ℝ) * (4 * (1 - τ) / (16 - τ)) = (1 - τ) / (16 - τ) by ring, div_lt_one hden]
          linarith [hτ.1]
        linarith
      intro h0; apply hreal
      have hre := congrArg Complex.re h0
      simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, neg_zero, Complex.zero_re] at hre
      linarith
    simp only [Complex.star_def, map_neg, Complex.conj_ofReal] at hden_ne ⊢
    push_cast at hden_ne ⊢
    field_simp [h16_ne, hden_ne]
    ring
  have hγ₀_lim : Tendsto γ₀ (𝓝[<] 1) (𝓝 c₁) := by
    have hlam_fn_lim : Tendsto lam_fn (𝓝[<] 1) (𝓝[<] 1) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc : ContinuousAt lam_fn 1 :=
          continuousAt_const.sub (((continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).div
            (continuousAt_const.sub continuousAt_id) (by norm_num)).mul continuousAt_const)
        simpa [lam_fn] using hc.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with τ hτ
        exact (hlam_fn_mem τ ⟨le_of_lt hτ.1, hτ.2⟩).2
    exact hsing.2.2.2.comp hlam_fn_lim
  -- Apply the shared component Blaschke engine!
  obtain ⟨m, pts, u, hpts, hu_nn, hsp, hprod⟩ :=
    component_blaschke_critical_bound hd hP hD_open hD_bdd hc₁_D hsing.2.1
      hV_noHoles hV_ne_univ hzstar_V hμ_diff hμ_bij hμ_inv_cont hμ_inv_mem hμ_left hμ_zstar
      (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)
      hγ₀_cont hγ₀_V hγ₀_0 hγ₀_val hγ₀_lim
      (hξ_diff.mono hV_sub_Us) (fun z hz => hξ_bij.mapsTo (hV_sub_Us hz))
  refine ⟨m, pts, (ξ zstar).re, u, fun z => (ξ z).re, ?_, hξ_bij.mapsTo (hV_sub_Us hzstar_V), hX_low,
    fun c hc => hξ_bij.mapsTo (hV_sub_Us (hV_eq ▸ hc)), hu_nn, hsp, hprod, ?_⟩
  · rwa [hV_eq]
  · intro c _ hcV
    exact (hcor c (hV_sub_Us (hV_eq ▸ hcV))).2

/-! ### Part 5: Part 2b — Half-Disc Layer Component `V_half ⊆ C_h` -/

private lemma section2_layer_mu_bij {v : ℂ} (hv_ne : v ≠ 0) {s T U₀ : ℝ}
    (hs_pos : 0 < s) (hT_pos : 0 < T) (hU₀_pos : 0 < U₀) :
    let W_targ : ℂ → ℂ := fun z => (s : ℂ) * v / z - (1 / 2 : ℂ)
    let D_half : Set ℂ := {z ∈ tangentDisc v s | ‖W_targ z‖ < T}
    let μ : ℂ → ℂ := fun z => (halfDiscU T (W_targ z) - (U₀ : ℂ)) / (halfDiscU T (W_targ z) + (U₀ : ℂ))
    let μ_inv : ℂ → ℂ := fun ζ => (s : ℂ) * v / (halfDiscUInv T ((U₀ : ℂ) * (1 + ζ) / (1 - ζ)) + (1 / 2 : ℂ))
    DifferentiableOn ℂ μ D_half ∧ BijOn μ D_half (Metric.ball 0 1) ∧
    ContinuousOn μ_inv (Metric.ball 0 1) ∧
    (∀ ζ ∈ Metric.ball (0 : ℂ) 1, μ_inv ζ ∈ D_half) ∧
    (∀ z ∈ D_half, μ_inv (μ z) = z) := by
  intro W_targ D_half μ μ_inv
  have hD_ne0 : ∀ z ∈ D_half, z ≠ 0 := by
    intro z hz h0
    have h1 : ‖z - (s : ℂ) * v‖ < s * ‖v‖ := hz.1
    rw [h0, zero_sub, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hs_pos)] at h1
    exact lt_irrefl _ h1
  obtain ⟨hU_diff, hUinv_diff, hU_bij, hU_left, hU_right⟩ := halfDiscU_bijOn_rhp hT_pos
  set H_T : Set ℂ := {W : ℂ | 0 < W.re ∧ ‖W‖ < T}
  let κ : ℂ → ℂ := fun u => (u - (U₀ : ℂ)) / (u + (U₀ : ℂ))
  let κ_inv : ℂ → ℂ := fun ζ => (U₀ : ℂ) * (1 + ζ) / (1 - ζ)
  have hκ_den : ∀ u ∈ rightHalfPlane, u + (U₀ : ℂ) ≠ 0 := by
    intro u hu h0; have := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at this; linarith [show 0 < u.re from hu]
  have hκ_maps : ∀ u ∈ rightHalfPlane, κ u ∈ Metric.ball (0 : ℂ) 1 := by
    intro u hu
    rw [Metric.mem_ball, dist_zero_right]
    dsimp [κ]
    rw [norm_div, div_lt_one (norm_pos_iff.mpr (hκ_den u hu))]
    have hdiff : ‖u + (U₀ : ℂ)‖ ^ 2 - ‖u - (U₀ : ℂ)‖ ^ 2 = 4 * u.re * U₀ := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im]; ring
    have hu_re : 0 < u.re := hu
    have hpos : 0 < 4 * u.re * U₀ := by positivity
    nlinarith [norm_nonneg (u + (U₀ : ℂ)), norm_nonneg (u - (U₀ : ℂ))]
  have hκ_inv_den : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, 1 - ζ ≠ 0 := by
    intro ζ hζ h0; have : ζ = 1 := (sub_eq_zero.mp h0).symm
    rw [this, Metric.mem_ball, dist_zero_right, norm_one] at hζ; exact lt_irrefl 1 hζ
  have hκ_inv_maps : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, κ_inv ζ ∈ rightHalfPlane := by
    intro ζ hζ
    have hζ1 : ‖ζ‖ < 1 := mem_ball_zero_iff.mp hζ
    have hne := hκ_inv_den ζ hζ
    have hre : ((1 + ζ) / (1 - ζ)).re = (1 - ‖ζ‖ ^ 2) / ‖1 - ζ‖ ^ 2 := by
      rw [Complex.div_re, Complex.normSq_eq_norm_sq]
      have hnum : (1 + ζ).re * (1 - ζ).re + (1 + ζ).im * (1 - ζ).im = 1 - ‖ζ‖ ^ 2 := by
        have hζ2 : ζ.re ^ 2 + ζ.im ^ 2 = ‖ζ‖ ^ 2 := by
          have := Complex.normSq_eq_norm_sq ζ; rw [Complex.normSq_apply] at this; linarith
        simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.one_re, Complex.one_im]; linarith
      rw [← add_div, hnum]
    change 0 < (κ_inv ζ).re
    dsimp [κ_inv]
    rw [mul_div_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hre]
    exact mul_pos hU₀_pos (div_pos (by nlinarith [norm_nonneg ζ]) (sq_pos_of_pos (norm_pos_iff.mpr hne)))
  have hκ_left : ∀ u ∈ rightHalfPlane, κ_inv (κ u) = u := by
    intro u hu
    have hd := hκ_den u hu
    have hU0c : (U₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hU₀_pos)
    dsimp [κ_inv, κ]
    have h1 : 1 + (u - (U₀ : ℂ)) / (u + (U₀ : ℂ)) = 2 * u / (u + (U₀ : ℂ)) := by field_simp [hd]; ring
    have h2 : 1 - (u - (U₀ : ℂ)) / (u + (U₀ : ℂ)) = 2 * (U₀ : ℂ) / (u + (U₀ : ℂ)) := by field_simp [hd]; ring
    rw [h1, h2]; field_simp [hd, hU0c]
  have hκ_right : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, κ (κ_inv ζ) = ζ := by
    intro ζ hζ
    have hd := hκ_inv_den ζ hζ
    have hU0c : (U₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hU₀_pos)
    dsimp [κ_inv, κ]
    have h1 : (U₀ : ℂ) * (1 + ζ) / (1 - ζ) - (U₀ : ℂ) = 2 * (U₀ : ℂ) * ζ / (1 - ζ) := by field_simp [hd]; ring
    have h2 : (U₀ : ℂ) * (1 + ζ) / (1 - ζ) + (U₀ : ℂ) = 2 * (U₀ : ℂ) / (1 - ζ) := by field_simp [hd]; ring
    rw [h1, h2]; field_simp [hd, hU0c]
  have hW_maps_HT : ∀ z ∈ D_half, W_targ z ∈ H_T := fun z hz =>
    ⟨(mem_tangentDisc_iff_re_pos hs_pos (hD_ne0 z hz)).mp hz.1, hz.2⟩
  have hμ_diff : DifferentiableOn ℂ μ D_half := by
    intro z hz
    have hW_at : DifferentiableAt ℂ W_targ z :=
      ((differentiableAt_const _).div differentiableAt_id (hD_ne0 z hz)).sub (differentiableAt_const _)
    have hHT_open : IsOpen H_T :=
      (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt continuous_norm continuous_const)
    have hU_at : DifferentiableAt ℂ (halfDiscU T) (W_targ z) :=
      hU_diff.differentiableAt (hHT_open.mem_nhds (hW_maps_HT z hz))
    have hu_rhp : halfDiscU T (W_targ z) ∈ rightHalfPlane := hU_bij.mapsTo (hW_maps_HT z hz)
    have hκ_at : DifferentiableAt ℂ κ (halfDiscU T (W_targ z)) :=
      (differentiableAt_id.sub (differentiableAt_const _)).div
        (differentiableAt_id.add (differentiableAt_const _)) (hκ_den _ hu_rhp)
    exact ((hκ_at.comp _ hU_at).comp z hW_at).differentiableWithinAt
  have hμ_inv_mem : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, μ_inv ζ ∈ D_half := by
    intro ζ hζ
    have hW_mem : halfDiscUInv T (κ_inv ζ) ∈ H_T := by
      obtain ⟨W, hW_HT, hUW⟩ := hU_bij.surjOn (hκ_inv_maps ζ hζ)
      rwa [← hUW, hU_left W hW_HT]
    have hW12_ne : halfDiscUInv T (κ_inv ζ) + (1 / 2 : ℂ) ≠ 0 := by
      intro h0; have := congrArg Complex.re h0
      rw [Complex.add_re, show ((1 / 2 : ℂ)).re = 1 / 2 by norm_num, Complex.zero_re] at this; linarith [hW_mem.1]
    have hz_ne : μ_inv ζ ≠ 0 := div_ne_zero
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hs_pos)) hv_ne) hW12_ne
    have hW_id : W_targ (μ_inv ζ) = halfDiscUInv T (κ_inv ζ) := by
      dsimp [W_targ, μ_inv]
      have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs_pos)
      field_simp [hsc, hv_ne, hW12_ne]; ring
    exact ⟨(mem_tangentDisc_iff_re_pos hs_pos hz_ne).mpr (by rw [← hW_id] at hW_mem; exact hW_mem.1),
      by rw [← hW_id] at hW_mem; exact hW_mem.2⟩
  have hμ_inv_cont : ContinuousOn μ_inv (Metric.ball 0 1) := by
    intro ζ hζ
    have hκi_c : ContinuousAt κ_inv ζ :=
      (continuousAt_const.mul (continuousAt_const.add continuousAt_id)).div
        (continuousAt_const.sub continuousAt_id) (hκ_inv_den ζ hζ)
    have hUi_c : ContinuousAt (halfDiscUInv T) (κ_inv ζ) :=
      (hUinv_diff.differentiableAt (isOpen_rightHalfPlane.mem_nhds (hκ_inv_maps ζ hζ))).continuousAt
    have hW_re : 0 < (halfDiscUInv T (κ_inv ζ)).re := by
      obtain ⟨W, hW_HT, hUW⟩ := hU_bij.surjOn (hκ_inv_maps ζ hζ)
      rw [← hUW, hU_left W hW_HT]; exact hW_HT.1
    have hden_ne : halfDiscUInv T (κ_inv ζ) + (1 / 2 : ℂ) ≠ 0 := by
      intro h0; have := congrArg Complex.re h0
      rw [Complex.add_re, show ((1 / 2 : ℂ)).re = 1 / 2 by norm_num, Complex.zero_re] at this; linarith
    exact (continuousAt_const.div ((hUi_c.comp hκi_c).add continuousAt_const) hden_ne).continuousWithinAt
  have hμ_left : ∀ z ∈ D_half, μ_inv (μ z) = z := by
    intro z hz
    change (s : ℂ) * v / (halfDiscUInv T (κ_inv (κ (halfDiscU T (W_targ z)))) + (1 / 2 : ℂ)) = z
    rw [hκ_left _ (hU_bij.mapsTo (hW_maps_HT z hz)), hU_left _ (hW_maps_HT z hz)]
    dsimp [W_targ]
    have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs_pos)
    have hz_ne := hD_ne0 z hz
    have h1 : (s : ℂ) * v / z - (1 / 2 : ℂ) + (1 / 2 : ℂ) = (s : ℂ) * v / z := by ring
    rw [h1]; field_simp [hsc, hv_ne, hz_ne]
  have hμ_right : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, μ (μ_inv ζ) = ζ := by
    intro ζ hζ
    have hW_mem : halfDiscUInv T (κ_inv ζ) ∈ H_T := by
      obtain ⟨W, hW_HT, hUW⟩ := hU_bij.surjOn (hκ_inv_maps ζ hζ)
      rwa [← hUW, hU_left W hW_HT]
    have hW12_ne : halfDiscUInv T (κ_inv ζ) + (1 / 2 : ℂ) ≠ 0 := by
      intro h0; have := congrArg Complex.re h0
      rw [Complex.add_re, show ((1 / 2 : ℂ)).re = 1 / 2 by norm_num, Complex.zero_re] at this; linarith [hW_mem.1]
    have hW_id : W_targ (μ_inv ζ) = halfDiscUInv T (κ_inv ζ) := by
      dsimp [W_targ, μ_inv]
      have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs_pos)
      field_simp [hsc, hv_ne, hW12_ne]; ring
    change κ (halfDiscU T (W_targ (μ_inv ζ))) = ζ
    rw [hW_id, hU_right _ (hκ_inv_maps ζ hζ), hκ_right ζ hζ]
  have hμ_bij : BijOn μ D_half (Metric.ball 0 1) :=
    ⟨fun z hz => hκ_maps _ (hU_bij.mapsTo (hW_maps_HT z hz)),
     fun z₁ hz₁ z₂ hz₂ heq => by rw [← hμ_left z₁ hz₁, ← hμ_left z₂ hz₂, heq],
     fun ζ hζ => ⟨μ_inv ζ, hμ_inv_mem ζ hζ, hμ_right ζ hζ⟩⟩
  exact ⟨hμ_diff, hμ_bij, hμ_inv_cont, hμ_inv_mem, hμ_left⟩

private lemma section2_layer_lift_gamma {P : ℂ[X]}
    {f : ℂ → ℂ} {ρ : ℝ} {v c₁ : ℂ}
    (hinv : IsFirstInverseBranch P f ρ) (hsing : IsFirstSingularTarget P f ρ v c₁)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hs_gt : 1 / 2 < ratPosS r) (hσ0 : 0 < ratPosSigma r) (hσ1 : ratPosSigma r < 1)
    (hU_sigma : (1 / ratPosLowerT r - ratPosLowerT r / ratPosUpperT r ^ 2 -
      (1 / ratPosW r - ratPosW r / ratPosUpperT r ^ 2)) /
      (1 / ratPosLowerT r - ratPosLowerT r / ratPosUpperT r ^ 2 +
      (1 / ratPosW r - ratPosW r / ratPosUpperT r ^ 2)) = ratPosSigma r)
    (hc₁_D : P.eval c₁ ∈ {z ∈ tangentDisc v (ratPosS r) | ‖(ratPosS r : ℂ) * v / z - (1 / 2 : ℂ)‖ < ratPosUpperT r})
    (hV_noHoles : HasNoHoles (connectedComponentIn (P.eval ⁻¹' {z ∈ tangentDisc v (ratPosS r) |
      ‖(ratPosS r : ℂ) * v / z - (1 / 2 : ℂ)‖ < ratPosUpperT r}) c₁)) :
    let s : ℝ := ratPosS r
    let T : ℝ := ratPosUpperT r
    let w : ℝ := ratPosW r
    let σ : ℝ := ratPosSigma r
    let U₀ : ℝ := 1 / w - w / T ^ 2
    let W_targ : ℂ → ℂ := fun z => (s : ℂ) * v / z - (1 / 2 : ℂ)
    let D_half : Set ℂ := {z ∈ tangentDisc v s | ‖W_targ z‖ < T}
    let V_half : Set ℂ := connectedComponentIn (P.eval ⁻¹' D_half) c₁
    let μ : ℂ → ℂ := fun z => (halfDiscU T (W_targ z) - (U₀ : ℂ)) / (halfDiscU T (W_targ z) + (U₀ : ℂ))
    let zstar : ℂ := f ((r : ℂ) * v)
    zstar ∈ V_half ∧ μ (P.eval zstar) = 0 ∧
    ∃ γ₀ : ℝ → ℂ,
      ContinuousOn γ₀ (Ico 0 1) ∧
      (∀ τ ∈ Ico (0 : ℝ) 1, γ₀ τ ∈ V_half) ∧
      γ₀ 0 = zstar ∧
      (∀ τ ∈ Ico (0 : ℝ) 1, μ (P.eval (γ₀ τ)) = (τ : ℂ) * (σ : ℂ)) ∧
      Tendsto γ₀ (𝓝[<] 1) (𝓝 c₁) := by
  intro s T w σ U₀ W_targ D_half V_half μ zstar
  let t : ℝ := ratPosLowerT r
  have hρ : 0 < ρ := hinv.1
  have hv_norm : ‖v‖ = ρ := hsing.1
  have hv_pos : 0 < ‖v‖ := hv_norm.symm ▸ hρ
  have hv_ne : v ≠ 0 := norm_pos_iff.mp hv_pos
  have hs_pos : 0 < s := by linarith
  have ht_pos : 0 < t := by dsimp [t, ratPosLowerT]; linarith
  have hw_gt_t : t < w := by
    dsimp [t, w, ratPosLowerT, ratPosW]
    have : s < s / r := (lt_div_iff₀ hr0).mpr (by nlinarith)
    linarith
  have hT_gt_w : w < T := by
    dsimp [w, T, ratPosW, ratPosUpperT]
    have hr_sq : r ^ 2 < r := by nlinarith [hr0, hr1]
    have : s / r < s / r ^ 2 := by rw [div_lt_div_iff₀ hr0 (sq_pos_of_pos hr0)]; exact mul_lt_mul_of_pos_left hr_sq hs_pos
    linarith
  have hT_pos : 0 < T := lt_trans (lt_trans ht_pos hw_gt_t) hT_gt_w
  have hw_pos : 0 < w := lt_trans ht_pos hw_gt_t
  set U₁ : ℝ := 1 / t - t / T ^ 2
  have hU₀_pos : 0 < U₀ := by dsimp [U₀]; rw [sub_pos, div_lt_div_iff₀ (sq_pos_of_pos hT_pos) hw_pos]; nlinarith
  have hU₁_pos : 0 < U₁ := by dsimp [U₁]; rw [sub_pos, div_lt_div_iff₀ (sq_pos_of_pos hT_pos) ht_pos]; nlinarith
  obtain ⟨hU_diff, hUinv_diff, hU_bij, hU_left, hU_right⟩ := halfDiscU_bijOn_rhp hT_pos
  set H_T : Set ℂ := {W : ℂ | 0 < W.re ∧ ‖W‖ < T}
  let κ : ℂ → ℂ := fun u => (u - (U₀ : ℂ)) / (u + (U₀ : ℂ))
  -- Step 4: Radial lift along `[r, 1)` inside `V_half`!
  have hrad_Vhalf : ∀ a ∈ Ico r 1, f ((a : ℂ) * v) ∈ V_half := by
    have hball_m : ∀ a ∈ Ico r 1, (a : ℂ) * v ∈ Metric.ball (0 : ℂ) ρ := fun a ha => by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [ha.1]), hv_norm]; nlinarith [ha.2, hρ]
    have hpre : ∀ a ∈ Ico r 1, f ((a : ℂ) * v) ∈ P.eval ⁻¹' D_half := fun a ha => by
      change P.eval (f ((a : ℂ) * v)) ∈ D_half
      rw [hinv.2.2.2.1 _ (hball_m a ha)]
      have ha_pos : 0 < a := lt_of_lt_of_le hr0 ha.1
      have hWa : W_targ ((a : ℂ) * v) = ((s / a - 1 / 2 : ℝ) : ℂ) := by
        dsimp [W_targ]; push_cast
        rw [show (s : ℂ) * v / ((a : ℂ) * v) = (s : ℂ) / (a : ℂ) by field_simp [hv_ne, Complex.ofReal_ne_zero.mpr (ne_of_gt ha_pos)]]
      have hWa_pos : 0 < s / a - 1 / 2 := by
        have : s < s / a := (lt_div_iff₀ ha_pos).mpr (by nlinarith [ha.2])
        linarith
      have hWa_lt_T : s / a - 1 / 2 < T := by
        dsimp [T, ratPosUpperT]
        have : s / a ≤ s / r := div_le_div_of_nonneg_left (le_of_lt hs_pos) hr0 ha.1
        have hr_sq : r ^ 2 < r := by nlinarith [hr0, hr1]
        have : s / r < s / r ^ 2 := by rw [div_lt_div_iff₀ hr0 (sq_pos_of_pos hr0)]; exact mul_lt_mul_of_pos_left hr_sq hs_pos
        linarith
      refine ⟨?_, ?_⟩
      · change ‖(a : ℂ) * v - (s : ℂ) * v‖ < s * ‖v‖
        have : (a : ℂ) * v - (s : ℂ) * v = ((a - s : ℝ) : ℂ) * v := by push_cast; ring
        rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_lt_mul_of_pos_right (abs_lt.mpr ⟨by linarith, by linarith [ha.2]⟩) hv_pos
      · rw [hWa, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hWa_pos)]
        exact hWa_lt_T
    have hcont : ContinuousOn (fun a : ℝ => f ((a : ℂ) * v)) (Ico r 1) :=
      hinv.2.1.continuousOn.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn hball_m
    obtain ⟨a₀, ha₀_mem, ha₀_V⟩ : ∃ a₀ ∈ Ico r 1, f ((a₀ : ℂ) * v) ∈ V_half := by
      have hev := hsing.2.2.2.eventually (hV_noHoles.1.mem_nhds (mem_connectedComponentIn hc₁_D))
      obtain ⟨a, ha1, ha_ev⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hev
      let a₀ : ℝ := (max a r + 1) / 2
      have hmax_lt : max a r < 1 := max_lt ha1 hr1
      exact ⟨a₀, ⟨by dsimp [a₀]; linarith [le_max_right a r], by dsimp [a₀]; linarith⟩,
        ha_ev ⟨by dsimp [a₀]; linarith [le_max_left a r], by dsimp [a₀]; linarith⟩⟩
    have hcomp_eq : connectedComponentIn (P.eval ⁻¹' D_half) (f ((a₀ : ℂ) * v)) = V_half :=
      (connectedComponentIn_eq ha₀_V).symm
    intro a ha
    rw [← hcomp_eq]
    exact ((convex_Ico r 1).isPreconnected.image _ hcont).subset_connectedComponentIn ⟨a₀, ha₀_mem, rfl⟩
      (by rintro _ ⟨u, hu, rfl⟩; exact hpre u hu) ⟨a, ha, rfl⟩
  have hzstar_V : zstar ∈ V_half := hrad_Vhalf r ⟨le_rfl, hr1⟩
  have hμ_zstar : μ (P.eval zstar) = 0 := by
    have hPz : P.eval zstar = (r : ℂ) * v := hinv.2.2.2.1 _ (by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt hr0), hv_norm]; nlinarith)
    have hWr : W_targ ((r : ℂ) * v) = (w : ℂ) := by
      dsimp [W_targ, w, ratPosW]; push_cast
      rw [show (s : ℂ) * v / ((r : ℂ) * v) = (s : ℂ) / (r : ℂ) by field_simp [hv_ne, Complex.ofReal_ne_zero.mpr (ne_of_gt hr0)]]
    have hUw : halfDiscU T (w : ℂ) = (U₀ : ℂ) := by dsimp [halfDiscU, U₀]; push_cast; ring
    dsimp [μ, κ]; rw [hPz, hWr, hUw, sub_self, zero_div]
  -- Explicit continuous lift `γ₀(τ) = f (λ(τ) * v)` with `μ(P(γ₀ τ)) = τ * σ` and `λ(τ) → 1⁻`!
  let y_fn : ℝ → ℝ := fun τ => U₀ * (1 + τ * σ) / (1 - τ * σ)
  let W_fnR : ℝ → ℝ := fun τ => (T ^ 2 / 2) * (Real.sqrt (y_fn τ ^ 2 + 4 / T ^ 2) - y_fn τ)
  let lam_fn : ℝ → ℝ := fun τ => s / (W_fnR τ + 1 / 2)
  let γ₀ : ℝ → ℂ := fun τ => f ((lam_fn τ : ℂ) * v)
  have hy_mem : ∀ τ ∈ Ico (0 : ℝ) 1, U₀ ≤ y_fn τ ∧ y_fn τ < U₁ := by
    intro τ hτ
    have hden_pos : 0 < 1 - τ * σ := by nlinarith [hτ.2, hσ0, hσ1]
    have h1mσ_pos : 0 < 1 - σ := by linarith
    have hU1_eq : U₀ * (1 + σ) / (1 - σ) = U₁ := by
      have hU_sigma' : (U₁ - U₀) / (U₁ + U₀) = σ := hU_sigma
      rw [← hU_sigma']
      have hden1 : U₁ + U₀ ≠ 0 := by linarith
      have hden2 : 1 - (U₁ - U₀) / (U₁ + U₀) = 2 * U₀ / (U₁ + U₀) := by field_simp [hden1]; ring
      have hnum : 1 + (U₁ - U₀) / (U₁ + U₀) = 2 * U₁ / (U₁ + U₀) := by field_simp [hden1]; ring
      rw [hnum, hden2]; field_simp [hden1, ne_of_gt hU₀_pos]
    refine ⟨?_, ?_⟩
    · dsimp [y_fn]; rw [le_div_iff₀ hden_pos]
      have h1 : 0 ≤ τ * σ := mul_nonneg hτ.1 (le_of_lt hσ0)
      nlinarith [hU₀_pos]
    · rw [← hU1_eq]; dsimp [y_fn]
      rw [div_lt_div_iff₀ hden_pos h1mσ_pos]
      have h1 : τ * σ < σ := mul_lt_of_lt_one_left hσ0 hτ.2
      nlinarith [hU₀_pos]
  have hW_inv_real : ∀ y : ℝ, 0 < y →
      halfDiscUInv T (y : ℂ) = (((T ^ 2 / 2) * (Real.sqrt (y ^ 2 + 4 / T ^ 2) - y) : ℝ) : ℂ) := by
    intro y hy
    have hD_pos : 0 < y ^ 2 + 4 / T ^ 2 := by positivity
    have hroot : Complex.exp (Complex.log ((y : ℂ) ^ 2 + ((4 / T ^ 2 : ℝ) : ℂ)) / 2) =
        (Real.sqrt (y ^ 2 + 4 / T ^ 2) : ℂ) := by
      have h1 : (y : ℂ) ^ 2 + ((4 / T ^ 2 : ℝ) : ℂ) = (((y ^ 2 + 4 / T ^ 2 : ℝ) : ℂ)) := by push_cast; ring
      rw [h1, ← Complex.ofReal_log (le_of_lt hD_pos)]
      have h2 : (Real.log (y ^ 2 + 4 / T ^ 2) : ℂ) / 2 = ((Real.log (y ^ 2 + 4 / T ^ 2) / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [h2, ← Complex.ofReal_exp]; congr 1
      rw [show Real.log (y ^ 2 + 4 / T ^ 2) / 2 = Real.log (y ^ 2 + 4 / T ^ 2) * (1 / 2) by ring,
        ← Real.rpow_def_of_pos hD_pos, ← Real.sqrt_eq_rpow]
    dsimp [halfDiscUInv]; rw [hroot]; push_cast; ring
  have hW_fnR_bounds : ∀ τ ∈ Ico (0 : ℝ) 1, t < W_fnR τ ∧ W_fnR τ ≤ w := by
    intro τ hτ
    have hy := hy_mem τ hτ
    have hy_pos : 0 < y_fn τ := lt_of_lt_of_le hU₀_pos hy.1
    have hW_pos : 0 < W_fnR τ := by
      dsimp [W_fnR]
      have hsq_gt : y_fn τ < Real.sqrt (y_fn τ ^ 2 + 4 / T ^ 2) := by
        calc y_fn τ = Real.sqrt (y_fn τ ^ 2) := (Real.sqrt_sq (le_of_lt hy_pos)).symm
          _ < Real.sqrt (y_fn τ ^ 2 + 4 / T ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg _) (lt_add_of_pos_right _ (by positivity))
      exact mul_pos (by positivity) (sub_pos.mpr hsq_gt)
    have hU_eq : 1 / W_fnR τ - W_fnR τ / T ^ 2 = y_fn τ := by
      have hC := hU_right (y_fn τ : ℂ) (by change 0 < ((y_fn τ : ℂ)).re; simpa using hy_pos)
      rw [hW_inv_real (y_fn τ) hy_pos] at hC
      have hreal : halfDiscU T (W_fnR τ : ℂ) = (((1 / W_fnR τ - W_fnR τ / T ^ 2 : ℝ) : ℂ)) := by
        dsimp [halfDiscU]; push_cast; ring
      change halfDiscU T (W_fnR τ : ℂ) = (y_fn τ : ℂ) at hC
      rw [hreal] at hC
      exact Complex.ofReal_injective hC
    have hstrict_dec : ∀ a b : ℝ, 0 < a → 0 < b → 1 / a - a / T ^ 2 < 1 / b - b / T ^ 2 → b < a := by
      intro a b ha hb hlt
      by_contra hle; push Not at hle
      have h1 : 1 / b ≤ 1 / a := one_div_le_one_div_of_le ha hle
      have h2 : a / T ^ 2 ≤ b / T ^ 2 := div_le_div_of_nonneg_right hle (sq_nonneg T)
      linarith
    refine ⟨hstrict_dec (W_fnR τ) t hW_pos ht_pos (by rw [hU_eq]; exact hy.2), ?_⟩
    by_contra hgt; push Not at hgt
    have h1 : 1 / W_fnR τ < 1 / w := one_div_lt_one_div_of_lt hw_pos hgt
    have h2 : w / T ^ 2 < W_fnR τ / T ^ 2 := div_lt_div_of_pos_right hgt (sq_pos_of_pos hT_pos)
    have : y_fn τ < U₀ := by dsimp [U₀]; linarith
    linarith [hy.1]
  have hlam_fn_mem : ∀ τ ∈ Ico (0 : ℝ) 1, lam_fn τ ∈ Ico r 1 := by
    intro τ hτ
    have hWb := hW_fnR_bounds τ hτ
    have hW12_pos : 0 < W_fnR τ + 1 / 2 := by linarith
    refine ⟨?_, ?_⟩
    · dsimp [lam_fn]
      have h1 : s / (w + 1 / 2) ≤ s / (W_fnR τ + 1 / 2) :=
        div_le_div_of_nonneg_left (le_of_lt hs_pos) hW12_pos (by linarith [hWb.2])
      have h2 : s / (w + 1 / 2) = r := by
        dsimp [w, ratPosW]; field_simp [ne_of_gt hr0, ne_of_gt hs_pos]; ring
      linarith
    · dsimp [lam_fn]
      rw [div_lt_one hW12_pos]
      have : t + 1 / 2 = s := by dsimp [t, ratPosLowerT]; ring
      linarith [hWb.1]
  have hγ₀_V : ∀ τ ∈ Ico (0 : ℝ) 1, γ₀ τ ∈ V_half := fun τ hτ => hrad_Vhalf (lam_fn τ) (hlam_fn_mem τ hτ)
  have hy_cont : ContinuousOn y_fn (Ico 0 1) :=
    (continuousOn_const.mul (continuousOn_const.add (continuousOn_id.mul continuousOn_const))).div
      (continuousOn_const.sub (continuousOn_id.mul continuousOn_const))
      (fun τ hτ => by nlinarith [hτ.2, hσ0, hσ1])
  have hW_cont : ContinuousOn W_fnR (Ico 0 1) :=
    continuousOn_const.mul (((hy_cont.pow 2).add continuousOn_const).sqrt.sub hy_cont)
  have hlam_fn_cont : ContinuousOn lam_fn (Ico 0 1) :=
    continuousOn_const.div (hW_cont.add continuousOn_const)
      (fun τ hτ => by linarith [(hW_fnR_bounds τ hτ).1])
  have hγ₀_cont : ContinuousOn γ₀ (Ico 0 1) := by
    refine hinv.2.1.continuousOn.comp
      ((Complex.continuous_ofReal.continuousOn.comp hlam_fn_cont (mapsTo_univ _ _)).mul continuousOn_const) ?_
    intro τ hτ
    have h1 := hlam_fn_mem τ hτ
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [h1.1]), hv_norm]; nlinarith [h1.2, hρ]
  have hγ₀_0 : γ₀ 0 = zstar := by
    have hy0 : y_fn 0 = U₀ := by dsimp [y_fn]; ring
    have hW0 : W_fnR 0 = w := by
      have hC := hW_inv_real U₀ hU₀_pos
      have hUw : halfDiscU T (w : ℂ) = (U₀ : ℂ) := by dsimp [halfDiscU, U₀]; push_cast; ring
      have hw_HT : (w : ℂ) ∈ H_T := ⟨by simpa using hw_pos, by rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hw_pos)]; exact hT_gt_w⟩
      have hleft := hU_left (w : ℂ) hw_HT
      rw [hUw, hC] at hleft
      have hEq := Complex.ofReal_injective hleft
      simpa [W_fnR, hy0] using hEq
    have hlam0 : lam_fn 0 = r := by
      dsimp [lam_fn]; rw [hW0]; dsimp [w, ratPosW]; field_simp [ne_of_gt hr0, ne_of_gt hs_pos]; ring
    dsimp [γ₀, zstar]; rw [hlam0]
  have hγ₀_val : ∀ τ ∈ Ico (0 : ℝ) 1, μ (P.eval (γ₀ τ)) = (τ : ℂ) * (σ : ℂ) := by
    intro τ hτ
    have h1 := hlam_fn_mem τ hτ
    have hPγ : P.eval (γ₀ τ) = (lam_fn τ : ℂ) * v := hinv.2.2.2.1 _ (by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [h1.1]), hv_norm]; nlinarith [h1.2, hρ])
    have hWlam : W_targ ((lam_fn τ : ℂ) * v) = (W_fnR τ : ℂ) := by
      have hlam_fn_pos : 0 < lam_fn τ := lt_of_lt_of_le hr0 h1.1
      have hW12_ne : (W_fnR τ : ℂ) + (1 / 2 : ℂ) ≠ 0 := by
        intro h0; have hre := congrArg Complex.re h0
        simp only [Complex.add_re, Complex.ofReal_re, show ((1 / 2 : ℂ)).re = 1 / 2 by norm_num, Complex.zero_re] at hre
        linarith [(hW_fnR_bounds τ hτ).1]
      dsimp [W_targ, lam_fn]
      push_cast
      field_simp [hv_ne, Complex.ofReal_ne_zero.mpr (ne_of_gt hs_pos), hW12_ne]
      ring
    have hy_pos : 0 < y_fn τ := lt_of_lt_of_le hU₀_pos (hy_mem τ hτ).1
    have hU_W : halfDiscU T (W_fnR τ : ℂ) = (y_fn τ : ℂ) := by
      rw [← hW_inv_real (y_fn τ) hy_pos]
      exact hU_right (y_fn τ : ℂ) (by change 0 < ((y_fn τ : ℂ)).re; simpa using hy_pos)
    dsimp [μ, κ]
    rw [hPγ, hWlam, hU_W]
    dsimp [y_fn]
    have hden_ne : (1 - (τ : ℂ) * (σ : ℂ)) ≠ 0 := by
      have : (1 - τ * σ : ℝ) ≠ 0 := by nlinarith [hτ.2, hσ0, hσ1]
      exact_mod_cast this
    have hU0c : (U₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hU₀_pos)
    push_cast
    field_simp [hden_ne, hU0c]
    ring
  have hγ₀_lim : Tendsto γ₀ (𝓝[<] 1) (𝓝 c₁) := by
    have hU1_eq : U₀ * (1 + σ) / (1 - σ) = U₁ := by
      have hU_sigma' : (U₁ - U₀) / (U₁ + U₀) = σ := hU_sigma
      rw [← hU_sigma']
      have hden1 : U₁ + U₀ ≠ 0 := by linarith
      have hden2 : 1 - (U₁ - U₀) / (U₁ + U₀) = 2 * U₀ / (U₁ + U₀) := by field_simp [hden1]; ring
      have hnum : 1 + (U₁ - U₀) / (U₁ + U₀) = 2 * U₁ / (U₁ + U₀) := by field_simp [hden1]; ring
      rw [hnum, hden2]; field_simp [hden1, ne_of_gt hU₀_pos]
    have hy_lim : Tendsto y_fn (𝓝[<] 1) (𝓝 U₁) := by
      have hc : ContinuousAt y_fn 1 :=
        (continuousAt_const.mul (continuousAt_const.add (continuousAt_id.mul continuousAt_const))).div
          (continuousAt_const.sub (continuousAt_id.mul continuousAt_const)) (by linarith)
      have hval : y_fn 1 = U₁ := by dsimp [y_fn]; simpa [one_mul] using hU1_eq
      exact (hval ▸ hc.tendsto).mono_left nhdsWithin_le_nhds
    have hW_lim : Tendsto W_fnR (𝓝[<] 1) (𝓝 t) := by
      have ht_HT : (t : ℂ) ∈ H_T := ⟨by simpa using ht_pos,
        by rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht_pos)]; exact lt_trans hw_gt_t hT_gt_w⟩
      have hUt : halfDiscU T (t : ℂ) = (U₁ : ℂ) := by dsimp [halfDiscU, U₁]; push_cast; ring
      have hW_U1 : (T ^ 2 / 2) * (Real.sqrt (U₁ ^ 2 + 4 / T ^ 2) - U₁) = t := by
        have hleft := hU_left (t : ℂ) ht_HT
        rw [hUt, hW_inv_real U₁ hU₁_pos] at hleft
        exact Complex.ofReal_injective hleft
      have hc : ContinuousAt (fun y : ℝ => (T ^ 2 / 2) * (Real.sqrt (y ^ 2 + 4 / T ^ 2) - y)) U₁ :=
        continuousAt_const.mul (((continuousAt_id.pow 2).add continuousAt_const).sqrt.sub continuousAt_id)
      exact (hW_U1 ▸ hc.tendsto).comp hy_lim
    have hlam_fn_lim : Tendsto lam_fn (𝓝[<] 1) (𝓝[<] 1) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc : ContinuousAt (fun W : ℝ => s / (W + 1 / 2)) t :=
          continuousAt_const.div (continuousAt_id.add continuousAt_const) (by linarith)
        have hval : s / (t + 1 / 2) = 1 := by
          dsimp [t, ratPosLowerT]; field_simp [ne_of_gt hs_pos]; ring
        exact (hval ▸ hc.tendsto).comp hW_lim
      · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with τ hτ
        exact (hlam_fn_mem τ ⟨le_of_lt hτ.1, hτ.2⟩).2
    exact hsing.2.2.2.comp hlam_fn_lim
  exact ⟨hzstar_V, hμ_zstar, γ₀, hγ₀_cont, hγ₀_V, hγ₀_0, hγ₀_val, hγ₀_lim⟩

private lemma section2_layer_heights {d : ℕ} (hd : 2 ≤ d) {P : ℂ[X]} (hP : IsNormalized d P)
    {f : ℂ → ℂ} {ρ : ℝ} {v c₁ : ℂ}
    (hinv : IsFirstInverseBranch P f ρ) (hsing : IsFirstSingularTarget P f ρ v c₁)
    {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) :
    let r : ℝ := Real.sqrt h
    let s : ℝ := ratPosS r
    let t : ℝ := ratPosLowerT r
    let w : ℝ := ratPosW r
    let σ : ℝ := ratPosSigma r
    ∃ (m : ℕ) (pts : Fin m → ℂ) (X : ℝ) (u : Fin m → ℝ) (x : ℂ → ℝ),
      ((List.ofFn pts : List ℂ) : Multiset ℂ) ≤
        (criticalCopies P).filter (fun c => c ∈ layerDomain P v c₁ h) ∧
      0 < X ∧ comparisonJReal t w ≤ X ∧
      (∀ j, 0 < x (pts j)) ∧ (∀ j, 0 ≤ u j) ∧
      (∀ j, |X - x (pts j)| / (X + x (pts j)) ≤ u j) ∧
      (∏ j, u j) ≤ Real.sqrt σ ∧
      (∀ j, 2 * x (pts j) / ((d : ℝ) * s ^ 2) ≤ ‖v‖ ^ 2 / ‖pts j‖ ^ 2) := by
  intro r s t w σ
  have hρ : 0 < ρ := hinv.1
  have hv_norm : ‖v‖ = ρ := hsing.1
  have hv_pos : 0 < ‖v‖ := hv_norm.symm ▸ hρ
  have hv_ne : v ≠ 0 := norm_pos_iff.mp hv_pos
  have hr0 : 0 < r := Real.sqrt_pos.mpr hh0
  have hr1 : r < 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (le_of_lt hh0) hh1
  have hr2 : r ^ 2 = h := Real.sq_sqrt (le_of_lt hh0)
  have hs_eq : s = 1 - 3 * h / 8 := by dsimp [s, ratPosS, ratPosA]; rw [hr2]; ring
  have hs_gt : 1 / 2 < s := by rw [hs_eq]; linarith
  have hs_pos : 0 < s := by linarith
  have ht_pos : 0 < t := by dsimp [t, ratPosLowerT]; linarith
  set T : ℝ := ratPosUpperT r
  have hw_gt_t : t < w := by
    dsimp [t, w, ratPosLowerT, ratPosW]
    have : s < s / r := (lt_div_iff₀ hr0).mpr (by nlinarith)
    linarith
  have hT_gt_w : w < T := by
    dsimp [w, T, ratPosW, ratPosUpperT]
    have hr_sq : r ^ 2 < r := by nlinarith [hr0, hr1]
    have : s / r < s / r ^ 2 := by
      rw [div_lt_div_iff₀ hr0 (sq_pos_of_pos hr0)]
      nlinarith [hs_pos]
    linarith
  have hT_pos : 0 < T := lt_trans (lt_trans ht_pos hw_gt_t) hT_gt_w
  have hw_pos : 0 < w := lt_trans ht_pos hw_gt_t
  obtain ⟨hσ0, hσ1, hH1, _⟩ := lemma_2_5_rat_pos r hr0 hr1
  obtain ⟨_, _, hJH⟩ := thm_1_3_comparisonJ_identities r hr0 hr1
  obtain ⟨hG_diff, _, hG_maps, ⟨C_G, hG_asymp⟩, hG_w⟩ := comparisonG_properties hr0 hr1
  -- Obtain tangent-disc uniformization `ξ : Us ≃ ℍ`
  obtain ⟨hUs_noHoles, hc₁_Us, hf_inter_Us, _, ξ, hξ_diff, hξ_bij, ⟨R₀, C₀, hR₀, hW_asymp⟩, hcor⟩ :=
    exists_tangentDisc_uniformization hd hP hinv hsing hs_gt
  set Us : Set ℂ := connectedComponentIn (P.eval ⁻¹' tangentDisc v s) c₁
  -- Step 1: Lower bound `comparisonJReal t w ≤ X := (ξ (f (r * v))).re` via `julia_lemma_rhp` on `F ∘ comparisonG t`!
  set zstar : ℂ := f ((r : ℂ) * v)
  let F : ℂ → ℂ := fun W => ξ (f ((s : ℂ) * v / (W + (1 / 2 : ℂ))))
  have hΩ_mem : ∀ W : ℂ, 0 < W.re → s < ‖W + (1 / 2 : ℂ)‖ →
      (s : ℂ) * v / (W + (1 / 2 : ℂ)) ∈ Metric.ball (0 : ℂ) ρ ∩ tangentDisc v s := by
    intro W hWre hWs
    have hW12_ne : W + (1 / 2 : ℂ) ≠ 0 := norm_pos_iff.mp (lt_trans hs_pos hWs)
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, norm_div, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt hs_pos), hv_norm, div_lt_iff₀ (lt_trans hs_pos hWs)]
      nlinarith
    · have hw_ne : (s : ℂ) * v / (W + (1 / 2 : ℂ)) ≠ 0 :=
        div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hs_pos)) hv_ne) hW12_ne
      rw [mem_tangentDisc_iff_re_pos hs_pos hw_ne]
      have h1 : (s : ℂ) * v / ((s : ℂ) * v / (W + (1 / 2 : ℂ))) - (1 / 2 : ℂ) = W := by
        have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs_pos)
        field_simp [hsc, hv_ne, hW12_ne]; ring
      rwa [h1]
  let FG : ℂ → ℂ := fun u => F (comparisonG t u)
  have hFG_diff : DifferentiableOn ℂ FG rightHalfPlane := by
    intro u hu
    have hGm := hG_maps u hu
    have hG_at : DifferentiableAt ℂ (comparisonG t) u :=
      hG_diff.differentiableAt (isOpen_rightHalfPlane.mem_nhds hu)
    have hW12_ne : comparisonG t u + (1 / 2 : ℂ) ≠ 0 := norm_pos_iff.mp (lt_trans hs_pos hGm.2)
    have hdiv_at : DifferentiableAt ℂ (fun W => (s : ℂ) * v / (W + (1 / 2 : ℂ))) (comparisonG t u) :=
      (differentiableAt_const _).div (differentiableAt_id.add (differentiableAt_const _)) hW12_ne
    have hf_at : DifferentiableAt ℂ f ((s : ℂ) * v / (comparisonG t u + (1 / 2 : ℂ))) :=
      hinv.2.1.differentiableAt (Metric.isOpen_ball.mem_nhds (hΩ_mem _ hGm.1 hGm.2).1)
    have hξ_at : DifferentiableAt ℂ ξ (f ((s : ℂ) * v / (comparisonG t u + (1 / 2 : ℂ)))) :=
      hξ_diff.differentiableAt (hUs_noHoles.1.mem_nhds (hf_inter_Us _ (hΩ_mem _ hGm.1 hGm.2)))
    have h1 : DifferentiableAt ℂ (fun W => f ((s : ℂ) * v / (W + (1 / 2 : ℂ)))) (comparisonG t u) :=
      DifferentiableAt.comp (g := f) (f := fun W => (s : ℂ) * v / (W + (1 / 2 : ℂ))) (comparisonG t u) hf_at hdiv_at
    have h2 : DifferentiableAt ℂ F (comparisonG t u) :=
      DifferentiableAt.comp (g := ξ) (f := fun W => f ((s : ℂ) * v / (W + (1 / 2 : ℂ)))) (comparisonG t u) hξ_at h1
    exact (DifferentiableAt.comp (g := F) (f := comparisonG t) u h2 hG_at).differentiableWithinAt
  have hFG_rhp : ∀ u ∈ rightHalfPlane, 0 < (FG u).re := fun u hu =>
    hξ_bij.mapsTo (hf_inter_Us _ (hΩ_mem _ (hG_maps u hu).1 (hG_maps u hu).2))
  have hFG_asymp : ∃ C : ℝ, ∀ M : ℝ, 1 ≤ M → ‖FG (M : ℂ) - (M : ℂ)‖ ≤ C := by
    let B : ℝ := max 1 (R₀ + max C_G 0 + 1)
    have hcont : ContinuousOn (fun M : ℝ => ‖FG (M : ℂ) - (M : ℂ)‖) (Icc 1 B) :=
      continuous_norm.comp_continuousOn
        ((hFG_diff.continuousOn.comp Complex.continuous_ofReal.continuousOn
          (fun M hM => by change 0 < ((M : ℂ)).re; simp; linarith [hM.1])).sub Complex.continuous_ofReal.continuousOn)
    obtain ⟨M₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨1, left_mem_Icc.mpr (le_max_left _ _)⟩ hcont
    refine ⟨max (C₀ + C_G) ‖FG (M₀ : ℂ) - (M₀ : ℂ)‖, fun M hM => ?_⟩
    by_cases hMB : M ≤ B
    · exact (hmax ⟨hM, hMB⟩).trans (le_max_right _ _)
    · push Not at hMB
      have hM_rhp : (M : ℂ) ∈ rightHalfPlane := by change 0 < ((M : ℂ)).re; simp; linarith
      have hGm := hG_maps (M : ℂ) hM_rhp
      have hG_diff_le := hG_asymp M hM
      have hG_norm : R₀ ≤ ‖comparisonG t (M : ℂ)‖ := by
        have htri := norm_sub_norm_le (M : ℂ) (comparisonG t (M : ℂ))
        rw [norm_sub_rev, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at htri
        have : R₀ + max C_G 0 + 1 < M := lt_of_le_of_lt (le_max_right _ _) hMB
        linarith [le_max_left C_G 0]
      have hF_bd := hW_asymp (comparisonG t (M : ℂ)) hGm.1 hGm.2 hG_norm
      have htri2 : ‖FG (M : ℂ) - (M : ℂ)‖ ≤
          ‖F (comparisonG t (M : ℂ)) - comparisonG t (M : ℂ)‖ + ‖comparisonG t (M : ℂ) - (M : ℂ)‖ := by
        have heq : FG (M : ℂ) - (M : ℂ) =
            (F (comparisonG t (M : ℂ)) - comparisonG t (M : ℂ)) + (comparisonG t (M : ℂ) - (M : ℂ)) := by
          dsimp [FG]; ring
        rw [heq]; exact norm_add_le _ _
      exact (by linarith : ‖FG (M : ℂ) - (M : ℂ)‖ ≤ C₀ + C_G).trans (le_max_left _ _)
  have hJ_pos : 0 < comparisonJReal t w := by
    have h1 : 0 < s ^ 2 * (1 - r ^ 2) := mul_pos (sq_pos_of_pos hs_pos) (by rw [hr2]; linarith)
    have h2 : 0 < 2 * comparisonJReal t w / (s ^ 2 * (1 - r ^ 2)) := by rw [hJH]; linarith
    have h3 := (div_pos_iff_of_pos_right h1).mp h2
    linarith
  have hFG_J : FG (comparisonJReal t w : ℂ) = ξ zstar := by
    dsimp [FG, F, zstar]
    rw [hG_w]
    congr 2
    have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr0)
    have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs_pos)
    have hw12 : (w : ℂ) + (1 / 2 : ℂ) = (s : ℂ) / (r : ℂ) := by dsimp [w, ratPosW]; push_cast; ring
    rw [hw12]; field_simp [hrc, hsc]
  have hX_low : comparisonJReal t w ≤ (ξ zstar).re := by
    have hj := julia_lemma_rhp hFG_diff hFG_rhp hFG_asymp (z := (comparisonJReal t w : ℂ)) (by simpa using hJ_pos)
    rwa [hFG_J, Complex.ofReal_re] at hj
  -- Step 2: Half-disc domain `D_half` and preimage component `V_half ⊆ layerDomain P v c₁ h`
  let W_fn : ℂ → ℂ := fun z => (s : ℂ) * v / P.eval z - (1 / 2 : ℂ)
  let W_targ : ℂ → ℂ := fun z => (s : ℂ) * v / z - (1 / 2 : ℂ)
  set D_half : Set ℂ := {z ∈ tangentDisc v s | ‖W_targ z‖ < T}
  have hD_sub_Δ : D_half ⊆ tangentDisc v s := fun _ h => h.1
  have hD_ne0 : ∀ z ∈ D_half, z ≠ 0 := by
    intro z hz h0
    have h1 : ‖z - (s : ℂ) * v‖ < s * ‖v‖ := hz.1
    rw [h0, zero_sub, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hs_pos)] at h1
    exact lt_irrefl _ h1
  have hD_open : IsOpen D_half := by
    have hΔ_open : IsOpen (tangentDisc v s) :=
      isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨hzΔ, hzT⟩
    have hz_ne : z ≠ 0 := hD_ne0 z ⟨hzΔ, hzT⟩
    have hcont : ContinuousAt W_targ z :=
      (continuousAt_const.div continuousAt_id hz_ne).sub continuousAt_const
    exact Filter.inter_mem (hΔ_open.mem_nhds hzΔ)
      (hcont.norm.preimage_mem_nhds (Iio_mem_nhds hzT))
  have hD_bdd : Bornology.IsBounded D_half := by
    refine (Metric.isBounded_ball (x := (s : ℂ) * v) (r := s * ‖v‖)).subset (hD_sub_Δ.trans ?_)
    intro z hz; simpa [tangentDisc, Metric.mem_ball, dist_eq_norm] using hz
  have hc₁_D : P.eval c₁ ∈ D_half := by
    have hv_Δ : v ∈ tangentDisc v s := by
      change ‖v - (s : ℂ) * v‖ < s * ‖v‖
      have : v - (s : ℂ) * v = ((1 - s : ℝ) : ℂ) * v := by push_cast; ring
      rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_lt_mul_of_pos_right (abs_lt.mpr ⟨by linarith, by linarith⟩) hv_pos
    refine ⟨hsing.2.2.1.symm ▸ hv_Δ, ?_⟩
    rw [hsing.2.2.1]
    have hWv : W_targ v = (t : ℂ) := by
      dsimp [W_targ, t, ratPosLowerT]; rw [mul_div_cancel_right₀ _ hv_ne]; push_cast; ring
    rw [hWv, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht_pos)]
    exact lt_trans hw_gt_t hT_gt_w
  set V_half : Set ℂ := connectedComponentIn (P.eval ⁻¹' D_half) c₁
  have hV_sub_Us : V_half ⊆ Us :=
    isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hc₁_D)
      ((connectedComponentIn_subset _ c₁).trans (preimage_mono hD_sub_Δ))
  -- Identify `V_half` with `connectedComponentIn {z ∈ Us | 0 < (W_fn z).re ∧ ‖W_fn z‖ < T} c₁` for `hasNoHoles_halfDisc_preimage_component`!
  have hV_eq_Us : V_half = connectedComponentIn {z ∈ Us | 0 < (W_fn z).re ∧ ‖W_fn z‖ < T} c₁ := by
    have hsub1 : V_half ⊆ {z ∈ Us | 0 < (W_fn z).re ∧ ‖W_fn z‖ < T} := by
      intro z hz
      have hzD : P.eval z ∈ D_half := connectedComponentIn_subset (P.eval ⁻¹' D_half) c₁ hz
      exact ⟨hV_sub_Us hz, (mem_tangentDisc_iff_re_pos hs_pos (hD_ne0 _ hzD)).mp hzD.1, hzD.2⟩
    have hsub2 : {z ∈ Us | 0 < (W_fn z).re ∧ ‖W_fn z‖ < T} ⊆ P.eval ⁻¹' D_half := by
      rintro z ⟨hzUs, _, hzT⟩
      exact ⟨connectedComponentIn_subset (P.eval ⁻¹' tangentDisc v s) c₁ hzUs, hzT⟩
    exact subset_antisymm
      (isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hc₁_D) hsub1)
      (isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn ⟨hc₁_Us, (mem_tangentDisc_iff_re_pos hs_pos (hD_ne0 _ hc₁_D)).mp hc₁_D.1, hc₁_D.2⟩)
        ((connectedComponentIn_subset _ c₁).trans hsub2))
  have hW_fn_diff : DifferentiableOn ℂ W_fn Us := by
    intro z hz
    have hPz_ne : P.eval z ≠ 0 := by
      intro h0
      have h1 : ‖P.eval z - (s : ℂ) * v‖ < s * ‖v‖ := connectedComponentIn_subset _ c₁ hz
      rw [h0, zero_sub, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hs_pos)] at h1
      exact lt_irrefl _ h1
    exact ((differentiableAt_const _).div P.differentiableAt hPz_ne |>.sub (differentiableAt_const _)).differentiableWithinAt
  have hV_noHoles : HasNoHoles V_half := by
    rw [hV_eq_Us]
    exact hasNoHoles_halfDisc_preimage_component hUs_noHoles hW_fn_diff hT_pos hc₁_Us
      ((mem_tangentDisc_iff_re_pos hs_pos (hD_ne0 _ hc₁_D)).mp hc₁_D.1) hc₁_D.2
  have hV_ne_univ : V_half ≠ univ := fun huniv => by
    have h0 : P.eval 0 ∈ D_half := connectedComponentIn_subset (P.eval ⁻¹' D_half) c₁ (by change (0 : ℂ) ∈ V_half; rw [huniv]; trivial)
    exact hD_ne0 _ h0 hP.2.1
  -- Show `V_half ⊆ layerDomain P v c₁ h`!
  have hV_sub_Ch : V_half ⊆ layerDomain P v c₁ h := by
    refine isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hc₁_D) ?_
    intro z hz
    have hzD : P.eval z ∈ D_half := connectedComponentIn_subset (P.eval ⁻¹' D_half) c₁ hz
    have hPz_ne : P.eval z ≠ 0 := hD_ne0 _ hzD
    refine ⟨by simpa [tangentDisc, hs_eq] using hzD.1, ?_⟩
    have htri : ‖(s : ℂ) * v / P.eval z‖ ≤ ‖W_targ (P.eval z)‖ + 1 / 2 := by
      have heq : (s : ℂ) * v / P.eval z = W_targ (P.eval z) + (1 / 2 : ℂ) := by dsimp [W_targ]; ring
      rw [heq]
      calc ‖W_targ (P.eval z) + (1 / 2 : ℂ)‖ ≤ ‖W_targ (P.eval z)‖ + ‖(1 / 2 : ℂ)‖ := norm_add_le _ _
        _ = ‖W_targ (P.eval z)‖ + 1 / 2 := by norm_num
    have hlt_T : ‖(s : ℂ) * v / P.eval z‖ < s / h := by
      have hT12 : T + 1 / 2 = s / h := by dsimp [T, ratPosUpperT]; rw [hr2]; ring
      linarith [hzD.2]
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hs_pos)] at hlt_T
    have hPz_pos : 0 < ‖P.eval z‖ := norm_pos_iff.mpr hPz_ne
    rw [div_lt_div_iff₀ hPz_pos hh0] at hlt_T
    nlinarith [hs_pos]
  -- Step 3: Biholomorphism `μ : D_half ≃ 𝔻` via `W_targ ↦ halfDiscU T ↦ (U - U₀) / (U + U₀)`!
  set U₀ : ℝ := 1 / w - w / T ^ 2
  set U₁ : ℝ := 1 / t - t / T ^ 2
  have hU₀_pos : 0 < U₀ := by
    dsimp [U₀]; rw [sub_pos, div_lt_div_iff₀ (sq_pos_of_pos hT_pos) hw_pos]; nlinarith
  have hU₁_pos : 0 < U₁ := by
    dsimp [U₁]; rw [sub_pos, div_lt_div_iff₀ (sq_pos_of_pos hT_pos) ht_pos]; nlinarith
  have hU_sigma : (U₁ - U₀) / (U₁ + U₀) = σ := by
    have hU1_sub : U₁ - U₀ = (w - t) * (T ^ 2 + t * w) / (t * w * T ^ 2) := by
      dsimp [U₁, U₀]; field_simp [ne_of_gt ht_pos, ne_of_gt hw_pos, ne_of_gt hT_pos]; ring
    have hU1_add : U₁ + U₀ = (w + t) * (T ^ 2 - t * w) / (t * w * T ^ 2) := by
      dsimp [U₁, U₀]; field_simp [ne_of_gt ht_pos, ne_of_gt hw_pos, ne_of_gt hT_pos]; ring
    rw [hU1_sub, hU1_add, div_div_div_cancel_right₀ (by positivity : t * w * T ^ 2 ≠ 0)]
    dsimp [σ, ratPosSigma, w, t, T]
    have hwt : ratPosW r + ratPosLowerT r ≠ 0 := by linarith [show w = ratPosW r from rfl, show t = ratPosLowerT r from rfl]
    have hTw : ratPosUpperT r ^ 2 - ratPosLowerT r * ratPosW r ≠ 0 := by
      nlinarith [show T = ratPosUpperT r from rfl, show w = ratPosW r from rfl, show t = ratPosLowerT r from rfl]
    field_simp [hwt, hTw]
  obtain ⟨hU_diff, hUinv_diff, hU_bij, hU_left, hU_right⟩ := halfDiscU_bijOn_rhp hT_pos
  set H_T : Set ℂ := {W : ℂ | 0 < W.re ∧ ‖W‖ < T}
  let κ : ℂ → ℂ := fun u => (u - (U₀ : ℂ)) / (u + (U₀ : ℂ))
  let κ_inv : ℂ → ℂ := fun ζ => (U₀ : ℂ) * (1 + ζ) / (1 - ζ)
  let μ : ℂ → ℂ := fun z => κ (halfDiscU T (W_targ z))
  let μ_inv : ℂ → ℂ := fun ζ => (s : ℂ) * v / (halfDiscUInv T (κ_inv ζ) + (1 / 2 : ℂ))
  obtain ⟨hμ_diff, hμ_bij, hμ_inv_cont, hμ_inv_mem, hμ_left⟩ :=
    section2_layer_mu_bij hv_ne hs_pos hT_pos hU₀_pos
  obtain ⟨hzstar_V, hμ_zstar, γ₀, hγ₀_cont, hγ₀_V, hγ₀_0, hγ₀_val, hγ₀_lim⟩ :=
    section2_layer_lift_gamma hinv hsing hr0 hr1 hs_gt hσ0 hσ1 hU_sigma hc₁_D hV_noHoles
  -- Step 5: Apply shared component Blaschke engine and assemble!
  obtain ⟨m, pts, u, hpts, hu_nn, hsp, hprod⟩ :=
    component_blaschke_critical_bound hd hP hD_open hD_bdd hc₁_D hsing.2.1
      hV_noHoles hV_ne_univ hzstar_V hμ_diff hμ_bij hμ_inv_cont hμ_inv_mem hμ_left hμ_zstar
      hσ0 hσ1 hγ₀_cont hγ₀_V hγ₀_0 hγ₀_val hγ₀_lim
      (hξ_diff.mono hV_sub_Us) (fun z hz => hξ_bij.mapsTo (hV_sub_Us hz))
  have hpts_in_V : ∀ j : Fin m, pts j ∈ V_half := fun j => by
    have hmem : pts j ∈ ((List.ofFn pts : List ℂ) : Multiset ℂ) := by simp [List.mem_ofFn]
    rw [hpts] at hmem
    exact (Multiset.mem_filter.mp hmem).2
  have hpts_le_Ch : ((List.ofFn pts : List ℂ) : Multiset ℂ) ≤
      (criticalCopies P).filter (fun c => c ∈ layerDomain P v c₁ h) := by
    rw [hpts]
    rw [Multiset.le_iff_count]
    intro c
    by_cases hcV : c ∈ V_half
    · rw [Multiset.count_filter_of_pos hcV, Multiset.count_filter_of_pos (hV_sub_Ch hcV)]
    · rw [Multiset.count_filter_of_neg hcV]; exact Nat.zero_le _
  refine ⟨m, pts, (ξ zstar).re, u, fun z => (ξ z).re, hpts_le_Ch,
    hξ_bij.mapsTo (hV_sub_Us hzstar_V), hX_low,
    fun j => hξ_bij.mapsTo (hV_sub_Us (hpts_in_V j)), hu_nn, hsp, hprod, ?_⟩
  intro j
  exact (hcor (pts j) (hV_sub_Us (hpts_in_V j))).1

/-! ### Part 6: Full Discharge of `Section2ConformalHeightFact` & Unconditional Corollaries -/

/-- **Full unconditional proof of `Section2ConformalHeightFact`**, discharging the sole Section 2
    named background hypothesis via `FirstInverseBranch`, `BlaschkeSharp`, `MixedGrunsky`,
    `RiemannMappingFull`, `HomologicalCauchy`, `RightHalfPlaneTools`, and `ProperBlaschke`. -/
theorem section2_conformal_height_fact : DualSmale.Background.Section2ConformalHeightFact := by
  refine ⟨exists_first_inverse_branch_and_singular_target, ?_⟩
  intro d hd P hP f ρ v c₁ hinv hsing
  refine ⟨fun δ hδ0 hδ1 => section2_local_mass_heights hd hP hinv hsing hδ0 hδ1,
          fun h hh0 hh1 => section2_layer_heights hd hP hinv hsing hh0 hh1⟩

/-- **Unconditional Proposition 2.4 (`prop:local-mass`)** (zero background hypotheses). -/
theorem prop_2_4_local_mass_unconditional
    (d : ℕ) (hd : 2 ≤ d) (P : ℂ[X]) (hP : IsNormalized d P)
    (f : ℂ → ℂ) (ρ : ℝ) (v c₁ : ℂ)
    (hinv : IsFirstInverseBranch P f ρ)
    (hsing : IsFirstSingularTarget P f ρ v c₁) :
    (∀ δ : ℝ, 0 < δ → δ < 1 →
      4 * δ * (1 - δ) ^ 2 / (3 * (1 + δ) * (4 - δ) * (d : ℝ)) < localMassSum P v c₁ δ) ∧
    1 / (25 * (d : ℝ)) < localMassSum P v c₁ (1 / 4) :=
  prop_2_4_local_mass_given_conformal section2_conformal_height_fact d hd P hP f ρ v c₁ hinv hsing

/-- **Unconditional Theorem 1.3 (`thm:linear`)**: `D(P, a) > 2 / (5 d)` for every complex
    polynomial `P` of degree `d ≥ 2` and every noncritical basepoint `a` (zero background
    hypotheses). -/
theorem thm_1_3_linear_bound_unconditional
    (d : ℕ) (hd : 2 ≤ d) (P : ℂ[X]) (hdeg : P.natDegree = d)
    (a : ℂ) (ha : P.derivative.eval a ≠ 0) :
    2 / (5 * (d : ℝ)) < dualSmaleD P a :=
  thm_1_3_linear_bound_given_conformal section2_conformal_height_fact d hd P hdeg a ha

end DualSmale.Proofs
end
end
