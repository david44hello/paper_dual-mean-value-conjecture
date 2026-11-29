/-
DualSmale — unconditional existence of the maximal local inverse branch and a first singular target.
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import DualSmale.Defs.Basic
public import DualSmale.Proofs.AffineAndEquality
public import DualSmale.Proofs.LemniscateConnected
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.OpenMapping

@[expose] public section

noncomputable section

namespace DualSmale.Proofs

open DualSmale Polynomial Filter Set
open scoped Topology BigOperators Classical

/-! ### Part 1: Derivative Nonvanishing and Uniqueness of Holomorphic Right Inverses -/

private lemma deriv_eval_ne_zero_of_right_inverse {P : ℂ[X]} {U : Set ℂ} {g : ℂ → ℂ}
    (hU : IsOpen U) (hg : DifferentiableOn ℂ g U)
    (hinv : ∀ w ∈ U, P.eval (g w) = w) {w : ℂ} (hw : w ∈ U) :
    P.derivative.eval (g w) ≠ 0 ∧ deriv g w ≠ 0 := by
  have hg_at : HasDerivAt g (deriv g w) w := (hg.differentiableAt (hU.mem_nhds hw)).hasDerivAt
  have hP_at : HasDerivAt (fun z : ℂ => P.eval z) (P.derivative.eval (g w)) (g w) :=
    P.hasDerivAt (g w)
  have hcomp : HasDerivAt (fun u : ℂ => P.eval (g u)) (P.derivative.eval (g w) * deriv g w) w :=
    hP_at.comp w hg_at
  have hid : HasDerivAt (fun u : ℂ => P.eval (g u)) 1 w := by
    refine (hasDerivAt_id w).congr_of_eventuallyEq ?_
    exact Filter.eventually_of_mem (hU.mem_nhds hw) (fun u hu => hinv u hu)
  have hmul : P.derivative.eval (g w) * deriv g w = 1 := hcomp.unique hid
  exact ⟨left_ne_zero_of_mul_eq_one hmul, right_ne_zero_of_mul_eq_one hmul⟩

private lemma eqOn_right_inverse_of_mem {P : ℂ[X]} {U : Set ℂ} {g₁ g₂ : ℂ → ℂ}
    (hU : IsOpen U) (hU_conn : IsPreconnected U)
    (hg₁ : DifferentiableOn ℂ g₁ U) (hg₂ : DifferentiableOn ℂ g₂ U)
    (hinv₁ : ∀ w ∈ U, P.eval (g₁ w) = w) (hinv₂ : ∀ w ∈ U, P.eval (g₂ w) = w)
    {w₀ : ℂ} (hw₀ : w₀ ∈ U) (heq : g₁ w₀ = g₂ w₀) :
    Set.EqOn g₁ g₂ U := by
  set z₀ : ℂ := g₁ w₀
  have hP'_ne : P.derivative.eval z₀ ≠ 0 :=
    (deriv_eval_ne_zero_of_right_inverse hU hg₁ hinv₁ hw₀).1
  have hP_an : AnalyticAt ℂ (fun z : ℂ => P.eval z) z₀ :=
    (AnalyticOnNhd.eval_polynomial P) z₀ (Set.mem_univ z₀)
  have hderiv_eq : deriv (fun z : ℂ => P.eval z) z₀ = P.derivative.eval z₀ :=
    (P.hasDerivAt z₀).deriv
  have hderiv_ne : deriv (fun z : ℂ => P.eval z) z₀ ≠ 0 := by rwa [hderiv_eq]
  set loc : ℂ → ℂ := hP_an.hasStrictDerivAt.localInverse _ _ _ hderiv_ne
  have hleft : ∀ᶠ z in 𝓝 z₀, loc (P.eval z) = z :=
    HasStrictDerivAt.eventually_left_inverse ..
  have hc₁ : ContinuousAt g₁ w₀ := (hg₁.differentiableAt (hU.mem_nhds hw₀)).continuousAt
  have hc₂ : ContinuousAt g₂ w₀ := (hg₂.differentiableAt (hU.mem_nhds hw₀)).continuousAt
  have h1 : ∀ᶠ w in 𝓝 w₀, loc (P.eval (g₁ w)) = g₁ w := hc₁.eventually hleft
  have h2 : ∀ᶠ w in 𝓝 w₀, loc (P.eval (g₂ w)) = g₂ w := by
    have hleft₂ : ∀ᶠ z in 𝓝 (g₂ w₀), loc (P.eval z) = z := by rwa [← heq]
    exact hc₂.eventually hleft₂
  have hev : g₁ =ᶠ[𝓝 w₀] g₂ := by
    filter_upwards [h1, h2, hU.mem_nhds hw₀] with w hw1 hw2 hwU
    rw [← hw1, ← hw2, hinv₁ w hwU, hinv₂ w hwU]
  exact (hg₁.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq
    (hg₂.analyticOnNhd hU) hU_conn hw₀ hev

/-! ### Part 2: Local Inverse Near `0` and Upper Bound by `maxCritValue` -/

private lemma exists_local_inverse_zero {d : ℕ} {P : ℂ[X]} (hP : IsNormalized d P) :
    ∃ (r₀ : ℝ) (g : ℂ → ℂ), 0 < r₀ ∧
      DifferentiableOn ℂ g (Metric.ball 0 r₀) ∧
      g 0 = 0 ∧
      ∀ w ∈ Metric.ball 0 r₀, P.eval (g w) = w := by
  have hP0 : P.eval 0 = 0 := hP.2.1
  have hP'0 : P.derivative.eval 0 = 1 := hP.2.2
  have hP_an : AnalyticAt ℂ (fun z : ℂ => P.eval z) 0 :=
    (AnalyticOnNhd.eval_polynomial P) 0 (Set.mem_univ 0)
  have hderiv_ne : deriv (fun z : ℂ => P.eval z) 0 ≠ 0 := by
    rw [(P.hasDerivAt 0).deriv, hP'0]
    exact one_ne_zero
  set loc : ℂ → ℂ := hP_an.hasStrictDerivAt.localInverse _ _ _ hderiv_ne
  have hloc_an : AnalyticAt ℂ loc (P.eval 0) := hP_an.analyticAt_localInverse hderiv_ne
  rw [hP0] at hloc_an
  have hloc0 : loc 0 = 0 := by
    have h := HasStrictFDerivAt.localInverse_apply_image
      (hP_an.hasStrictDerivAt.hasStrictFDerivAt_equiv hderiv_ne)
    simpa [loc, hP0] using h
  have hright : ∀ᶠ w in 𝓝 (0 : ℂ), P.eval (loc w) = w := by
    have h := HasStrictDerivAt.eventually_right_inverse (hf := hP_an.hasStrictDerivAt)
      (hf' := hderiv_ne)
    simpa [loc, hP0] using h
  have hdiff_ev : ∀ᶠ w in 𝓝 (0 : ℂ), DifferentiableAt ℂ loc w :=
    hloc_an.eventually_analyticAt.mono (fun w hw => hw.differentiableAt)
  obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hdiff_ev.and hright)
  refine ⟨r₀, loc, hr₀, ?_, hloc0, ?_⟩
  · exact fun w hw => (hball w hw).1.differentiableWithinAt
  · exact fun w hw => (hball w hw).2

private lemma radius_le_maxCritValue {d : ℕ} (hd : 2 ≤ d) {P : ℂ[X]} (hP : IsNormalized d P)
    {r : ℝ} (hr : 0 < r) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 r)) (hg0 : g 0 = 0)
    (hinv : ∀ w ∈ Metric.ball 0 r, P.eval (g w) = w) :
    r ≤ maxCritValue P := by
  have hcrit_fin : (criticalPoints P).Finite := by
    rw [criticalPoints_eq_coe_finset hd hP.1]
    exact Finset.finite_toSet _
  have hcrit_ne : (criticalPoints P).Nonempty := by
    rw [criticalPoints_eq_coe_finset hd hP.1]
    exact Finset.coe_nonempty.mpr (criticalPointFinset_nonempty hd hP.1)
  have hvals_bdd : BddAbove ((fun c : ℂ => ‖P.eval c‖) '' criticalPoints P) :=
    (hcrit_fin.image _).bddAbove
  have hM_nonneg : 0 ≤ maxCritValue P := by
    rcases hcrit_ne with ⟨c₀, hc₀⟩
    exact le_trans (norm_nonneg _) (le_csSup hvals_bdd ⟨c₀, hc₀, rfl⟩)
  by_contra hlt
  push Not at hlt
  set T : ℝ := (maxCritValue P + r) / 2
  have hT_gt : maxCritValue P < T := by dsimp [T]; linarith
  have hT_lt : T < r := by dsimp [T]; linarith
  have hT_pos : 0 < T := by linarith
  set U : Set ℂ := {z : ℂ | ‖P.eval z‖ < T}
  have hU_conn : IsConnected U := lemniscate_connected d hd P hP.1 T hT_gt
  have hU_open : IsOpen U := isOpen_lt (continuous_norm.comp P.continuous) continuous_const
  set S : Set ℂ := g '' Metric.ball 0 T
  have hSU : S ⊆ U := by
    rintro _ ⟨w, hw, rfl⟩
    have hw_r : w ∈ Metric.ball (0 : ℂ) r := Metric.ball_subset_ball (le_of_lt hT_lt) hw
    change ‖P.eval (g w)‖ < T
    rw [hinv w hw_r]
    simpa [Metric.mem_ball, dist_zero_right] using hw
  have h0S : (0 : ℂ) ∈ S := ⟨0, Metric.mem_ball_self hT_pos, hg0⟩
  have hS_open : IsOpen S := by
    have hgan : AnalyticOnNhd ℂ g (Metric.ball 0 r) := hg.analyticOnNhd Metric.isOpen_ball
    have hnot_const : ¬ ∃ c : ℂ, ∀ w ∈ Metric.ball (0 : ℂ) r, g w = c := by
      rintro ⟨c, hc⟩
      have hdg0 : deriv g 0 = 0 := by
        have hev : g =ᶠ[𝓝 (0 : ℂ)] fun _ => c :=
          Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hr) hc
        rw [hev.deriv_eq, deriv_const]
      exact (deriv_eval_ne_zero_of_right_inverse Metric.isOpen_ball hg hinv
        (Metric.mem_ball_self hr)).2 hdg0
    have hopen := (hgan.is_constant_or_isOpen (convex_ball (0 : ℂ) r).isPreconnected).resolve_left
      hnot_const
    exact hopen (Metric.ball 0 T) (Metric.ball_subset_ball (le_of_lt hT_lt)) Metric.isOpen_ball
  have hS_closed_in_U : closure S ∩ U ⊆ S := by
    rintro z ⟨hz_cl, hzU⟩
    have hseq : ∀ n : ℕ, ∃ y ∈ S, dist z y < 1 / ((n : ℝ) + 1) := by
      intro n
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      exact Metric.mem_closure_iff.mp hz_cl _ hpos
    choose y hyS hydist using hseq
    have hpre : ∀ n : ℕ, ∃ w ∈ Metric.ball (0 : ℂ) T, g w = y n := fun n => hyS n
    choose w hwT hgw using hpre
    have hy_lim : Tendsto y atTop (𝓝 z) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      refine ⟨N, fun n hn => ?_⟩
      rw [dist_comm]
      calc
        dist z (y n) < 1 / ((n : ℝ) + 1) := hydist n
        _ < ε := by
          have hn1 : 1 / ε < (n : ℝ) + 1 := by
            have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            linarith
          have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          rw [div_lt_iff₀ hpos]
          have h1 := (div_lt_iff₀ hε).mp hn1
          linarith
    have hw_eq : ∀ n : ℕ, w n = P.eval (y n) := fun n => by
      rw [← hgw n, hinv (w n) (Metric.ball_subset_ball (le_of_lt hT_lt) (hwT n))]
    have hw_lim : Tendsto w atTop (𝓝 (P.eval z)) := by
      have h1 : Tendsto (fun n => P.eval (y n)) atTop (𝓝 (P.eval z)) :=
        (P.continuous.tendsto z).comp hy_lim
      simpa only [← hw_eq] using h1
    have hPz_T : P.eval z ∈ Metric.ball (0 : ℂ) T := by
      rw [Metric.mem_ball, dist_zero_right]; exact hzU
    have hPz_r : P.eval z ∈ Metric.ball (0 : ℂ) r :=
      Metric.ball_subset_ball (le_of_lt hT_lt) hPz_T
    have hg_cont : ContinuousAt g (P.eval z) :=
      (hg.differentiableAt (Metric.isOpen_ball.mem_nhds hPz_r)).continuousAt
    have hgw_lim : Tendsto y atTop (𝓝 (g (P.eval z))) :=
      (hg_cont.tendsto.comp hw_lim).congr hgw
    have hz_eq : z = g (P.eval z) := tendsto_nhds_unique hy_lim hgw_lim
    exact ⟨P.eval z, hPz_T, hz_eq.symm⟩
  have hUS_open : IsOpen (U \ S) := by
    have heq : U \ S = U ∩ (closure S)ᶜ := by
      ext z
      constructor
      · rintro ⟨hzU, hzS⟩
        exact ⟨hzU, fun hcl => hzS (hS_closed_in_U ⟨hcl, hzU⟩)⟩
      · rintro ⟨hzU, hncl⟩
        exact ⟨hzU, fun hzS => hncl (subset_closure hzS)⟩
    rw [heq]
    exact hU_open.inter isClosed_closure.isOpen_compl
  have hU_sub_S : U ⊆ S := by
    by_contra hnot
    obtain ⟨z₁, hz₁U, hz₁S⟩ := Set.not_subset.mp hnot
    have hcov : U ⊆ S ∪ (U \ S) := fun z hz => by
      by_cases h : z ∈ S
      · exact Or.inl h
      · exact Or.inr ⟨hz, h⟩
    have hne1 : (U ∩ S).Nonempty := ⟨0, hSU h0S, h0S⟩
    have hne2 : (U ∩ (U \ S)).Nonempty := ⟨z₁, hz₁U, hz₁U, hz₁S⟩
    have hmeet := hU_conn.isPreconnected S (U \ S) hS_open hUS_open hcov hne1 hne2
    rcases hmeet with ⟨z, _, hzS, _, hznotS⟩
    exact hznotS hzS
  rcases hcrit_ne with ⟨c, hc⟩
  have hc_U : c ∈ U := by
    change ‖P.eval c‖ < T
    exact lt_of_le_of_lt (le_csSup hvals_bdd ⟨c, hc, rfl⟩) hT_gt
  obtain ⟨w, hwT, hgw⟩ := hU_sub_S hc_U
  have hw_r : w ∈ Metric.ball (0 : ℂ) r := Metric.ball_subset_ball (le_of_lt hT_lt) hwT
  have hne := (deriv_eval_ne_zero_of_right_inverse Metric.isOpen_ball hg hinv hw_r).1
  rw [hgw] at hne
  exact hne hc

/-! ### Part 3: Gluing the Maximal First Inverse Branch -/

private lemma exists_first_inverse_branch {d : ℕ} (hd : 2 ≤ d) {P : ℂ[X]} (hP : IsNormalized d P) :
    ∃ (f : ℂ → ℂ) (ρ : ℝ), IsFirstInverseBranch P f ρ := by
  set Srad : Set ℝ :=
    {r : ℝ | 0 < r ∧ ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (Metric.ball 0 r) ∧
      g 0 = 0 ∧ ∀ w ∈ Metric.ball 0 r, P.eval (g w) = w}
  obtain ⟨r₀, g₀, hr₀, hg₀_diff, hg₀_0, hg₀_inv⟩ := exists_local_inverse_zero hP
  have hS_ne : Srad.Nonempty := ⟨r₀, hr₀, g₀, hg₀_diff, hg₀_0, hg₀_inv⟩
  have hS_bdd : BddAbove Srad := by
    refine ⟨maxCritValue P, ?_⟩
    rintro r ⟨hr, g, hg_diff, hg_0, hg_inv⟩
    exact radius_le_maxCritValue hd hP hr hg_diff hg_0 hg_inv
  set ρ : ℝ := sSup Srad
  have hρ_pos : 0 < ρ := lt_of_lt_of_le hr₀ (le_csSup hS_bdd ⟨hr₀, g₀, hg₀_diff, hg₀_0, hg₀_inv⟩)
  have hchoose_g : ∀ r : ℝ, r ∈ Srad →
      ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (Metric.ball 0 r) ∧
        g 0 = 0 ∧ ∀ w ∈ Metric.ball 0 r, P.eval (g w) = w :=
    fun _ hr => hr.2
  let f : ℂ → ℂ := fun w =>
    if hw : w ∈ Metric.ball (0 : ℂ) ρ then
      have hlt : ‖w‖ < sSup Srad := by simpa [ρ, Metric.mem_ball, dist_zero_right] using hw
      let hrad := exists_lt_of_lt_csSup hS_ne hlt
      let r := Classical.choose hrad
      let hr : r ∈ Srad := (Classical.choose_spec hrad).1
      (Classical.choose (hchoose_g r hr)) w
    else 0
  have hf_eqOn : ∀ {r : ℝ} {g : ℂ → ℂ}, 0 < r →
      DifferentiableOn ℂ g (Metric.ball 0 r) → g 0 = 0 →
      (∀ w ∈ Metric.ball 0 r, P.eval (g w) = w) →
      Set.EqOn f g (Metric.ball 0 r) := by
    intro r g hr hg_diff hg_0 hg_inv w hw
    have hr_le : r ≤ ρ := le_csSup hS_bdd ⟨hr, g, hg_diff, hg_0, hg_inv⟩
    have hw_ρ : w ∈ Metric.ball (0 : ℂ) ρ := Metric.ball_subset_ball hr_le hw
    dsimp [f]
    rw [dif_pos hw_ρ]
    set hlt : ‖w‖ < sSup Srad := by simpa [ρ, Metric.mem_ball, dist_zero_right] using hw_ρ
    set r' : ℝ := Classical.choose (exists_lt_of_lt_csSup hS_ne hlt)
    have hr'_spec := Classical.choose_spec (exists_lt_of_lt_csSup hS_ne hlt)
    have hr'_mem : r' ∈ Srad := hr'_spec.1
    have hw_r' : w ∈ Metric.ball (0 : ℂ) r' := by
      simpa [Metric.mem_ball, dist_zero_right] using hr'_spec.2
    set g' : ℂ → ℂ := Classical.choose (hchoose_g r' hr'_mem)
    have hg'_spec := Classical.choose_spec (hchoose_g r' hr'_mem)
    set m : ℝ := min r r'
    have hm_pos : 0 < m := lt_min hr hr'_mem.1
    have hw_m : w ∈ Metric.ball (0 : ℂ) m := by
      rw [Metric.mem_ball, dist_zero_right] at hw hw_r' ⊢
      exact lt_min hw hw_r'
    have heq := eqOn_right_inverse_of_mem
      (U := Metric.ball 0 m) Metric.isOpen_ball (convex_ball (0 : ℂ) m).isPreconnected
      (hg'_spec.1.mono (Metric.ball_subset_ball (min_le_right _ _)))
      (hg_diff.mono (Metric.ball_subset_ball (min_le_left _ _)))
      (fun u hu => hg'_spec.2.2 u (Metric.ball_subset_ball (min_le_right _ _) hu))
      (fun u hu => hg_inv u (Metric.ball_subset_ball (min_le_left _ _) hu))
      (Metric.mem_ball_self hm_pos) (by rw [hg'_spec.2.1, hg_0])
    exact heq hw_m
  refine ⟨f, ρ, hρ_pos, ?_, ?_, ?_, ?_⟩
  · intro w hw
    have hlt : ‖w‖ < sSup Srad := by simpa [ρ, Metric.mem_ball, dist_zero_right] using hw
    obtain ⟨r, ⟨hr, g, hg_diff, hg_0, hg_inv⟩, hwr⟩ := exists_lt_of_lt_csSup hS_ne hlt
    have hw_r : w ∈ Metric.ball (0 : ℂ) r := by simpa [Metric.mem_ball, dist_zero_right] using hwr
    have heq := hf_eqOn hr hg_diff hg_0 hg_inv
    have hdiff_g : DifferentiableAt ℂ g w := hg_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hw_r)
    have hev : f =ᶠ[𝓝 w] g := Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hw_r) heq
    exact (hdiff_g.congr_of_eventuallyEq hev).differentiableWithinAt
  · exact (hf_eqOn hr₀ hg₀_diff hg₀_0 hg₀_inv (Metric.mem_ball_self hr₀)).trans hg₀_0
  · intro w hw
    have hlt : ‖w‖ < sSup Srad := by simpa [ρ, Metric.mem_ball, dist_zero_right] using hw
    obtain ⟨r, ⟨hr, g, hg_diff, hg_0, hg_inv⟩, hwr⟩ := exists_lt_of_lt_csSup hS_ne hlt
    have hw_r : w ∈ Metric.ball (0 : ℂ) r := by simpa [Metric.mem_ball, dist_zero_right] using hwr
    rw [hf_eqOn hr hg_diff hg_0 hg_inv hw_r]
    exact hg_inv w hw_r
  · intro r g hρ_lt hg_diff hg_0 hg_inv
    have hr_pos : 0 < r := lt_trans hρ_pos hρ_lt
    have hr_le : r ≤ ρ := le_csSup hS_bdd ⟨hr_pos, g, hg_diff, hg_0, hg_inv⟩
    linarith

/-! ### Part 4: Existence of a Singular Boundary Point on `{|w| = ρ}` -/

private lemma ball_sphere_inter_ball_zero_nonempty {ρ : ℝ} (hρ : 0 < ρ)
    {v₁ v₂ : ℂ} (hv₁ : ‖v₁‖ = ρ) (hv₂ : ‖v₂‖ = ρ)
    {ε₁ ε₂ : ℝ} {w : ℂ}
    (hw₁ : w ∈ Metric.ball v₁ ε₁) (hw₂ : w ∈ Metric.ball v₂ ε₂) :
    (Metric.ball (0 : ℂ) ρ ∩ (Metric.ball v₁ ε₁ ∩ Metric.ball v₂ ε₂)).Nonempty := by
  by_cases hlt : ‖w‖ < ρ
  · exact ⟨w, by simpa [Metric.mem_ball, dist_zero_right] using hlt, hw₁, hw₂⟩
  · push Not at hlt
    have hw_pos : 0 < ‖w‖ := lt_of_lt_of_le hρ hlt
    set w' : ℂ := ((ρ / ‖w‖ : ℝ) : ℂ) * w
    have hnorm_w' : ‖w'‖ = ρ := by
      dsimp [w']
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (le_of_lt hρ) (le_of_lt hw_pos))]
      field_simp [ne_of_gt hw_pos]
    have hcloser : ∀ v : ℂ, ‖v‖ = ρ → ‖w' - v‖ ≤ ‖w - v‖ := by
      intro v hv
      set c : ℝ := ρ / ‖w‖
      have hc0 : 0 < c := div_pos hρ hw_pos
      have hc1 : c ≤ 1 := (div_le_one hw_pos).mpr hlt
      have hw'_eq : w' = (c : ℂ) * w := rfl
      have hsq_diff : ‖w - v‖ ^ 2 - ‖w' - v‖ ^ 2 =
          (1 - c) * ((1 + c) * ‖w‖ ^ 2 - 2 * (w.re * v.re + w.im * v.im)) := by
        rw [hw'_eq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
          ← Complex.normSq_eq_norm_sq]
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
        ring
      have hcs : w.re * v.re + w.im * v.im ≤ ‖w‖ * ρ := by
        have h1 : (w.re * v.re + w.im * v.im) ^ 2 ≤ (w.re ^ 2 + w.im ^ 2) * (v.re ^ 2 + v.im ^ 2) := by
          nlinarith [sq_nonneg (w.re * v.im - w.im * v.re)]
        have h2 : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        have h3 : v.re ^ 2 + v.im ^ 2 = ρ ^ 2 := by
          rw [← hv, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        rw [h2, h3] at h1
        have h1' : (w.re * v.re + w.im * v.im) ^ 2 ≤ (‖w‖ * ρ) ^ 2 := by nlinarith
        nlinarith [mul_nonneg (norm_nonneg w) hρ.le]
      have hcw : c * ‖w‖ = ρ := by
        dsimp [c]; field_simp [ne_of_gt hw_pos]
      have hinner : 0 ≤ (1 + c) * ‖w‖ ^ 2 - 2 * (w.re * v.re + w.im * v.im) := by
        have h1 : (1 + c) * ‖w‖ ^ 2 = ‖w‖ ^ 2 + ρ * ‖w‖ := by
          calc
            (1 + c) * ‖w‖ ^ 2 = ‖w‖ ^ 2 + (c * ‖w‖) * ‖w‖ := by ring
            _ = ‖w‖ ^ 2 + ρ * ‖w‖ := by rw [hcw]
        nlinarith [h1, hcs, hlt, hw_pos]
      have hnonneg : 0 ≤ ‖w - v‖ ^ 2 - ‖w' - v‖ ^ 2 := by
        rw [hsq_diff]
        exact mul_nonneg (by linarith) hinner
      nlinarith [norm_nonneg (w - v), norm_nonneg (w' - v)]
    have hw'₁ : w' ∈ Metric.ball v₁ ε₁ := by
      rw [Metric.mem_ball, dist_eq_norm] at hw₁ ⊢
      exact lt_of_le_of_lt (hcloser v₁ hv₁) hw₁
    have hw'₂ : w' ∈ Metric.ball v₂ ε₂ := by
      rw [Metric.mem_ball, dist_eq_norm] at hw₂ ⊢
      exact lt_of_le_of_lt (hcloser v₂ hv₂) hw₂
    have hopen : IsOpen (Metric.ball v₁ ε₁ ∩ Metric.ball v₂ ε₂) :=
      Metric.isOpen_ball.inter Metric.isOpen_ball
    have htend : Tendsto (fun t : ℝ => (t : ℂ) * w') (𝓝[<] 1) (𝓝 w') := by
      have hc : Continuous (fun t : ℝ => (t : ℂ) * w') :=
        Complex.continuous_ofReal.mul continuous_const
      have h1 : Tendsto (fun t : ℝ => (t : ℂ) * w') (𝓝 1) (𝓝 ((1 : ℂ) * w')) := hc.tendsto 1
      simpa [one_mul] using h1.mono_left nhdsWithin_le_nhds
    have hev1 : ∀ᶠ t : ℝ in 𝓝[<] 1, (t : ℂ) * w' ∈ Metric.ball v₁ ε₁ ∩ Metric.ball v₂ ε₂ :=
      htend.eventually (hopen.mem_nhds ⟨hw'₁, hw'₂⟩)
    have hev2 : ∀ᶠ t : ℝ in 𝓝[<] 1, t ∈ Set.Ioo (0 : ℝ) 1 :=
      Ioo_mem_nhdsLT zero_lt_one
    obtain ⟨t, ht_in, ht_Ioo⟩ := (hev1.and hev2).exists
    refine ⟨(t : ℂ) * w', ?_, ht_in⟩
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt ht_Ioo.1), hnorm_w']
    nlinarith [ht_Ioo.2, hρ]

private lemma exists_singular_boundary_point {P : ℂ[X]} {f : ℂ → ℂ} {ρ : ℝ}
    (hbr : IsFirstInverseBranch P f ρ) :
    ∃ v ∈ Metric.sphere (0 : ℂ) ρ,
      ¬ ∃ (ε : ℝ) (h : ℂ → ℂ), 0 < ε ∧
        DifferentiableOn ℂ h (Metric.ball v ε) ∧
        Set.EqOn h f (Metric.ball 0 ρ ∩ Metric.ball v ε) := by
  rcases hbr with ⟨hρ, hf_diff, hf0, hf_inv, hmax⟩
  by_contra hall
  push Not at hall
  have hchoose : ∀ v ∈ Metric.sphere (0 : ℂ) ρ,
      ∃ (ε : ℝ) (h : ℂ → ℂ), 0 < ε ∧
        DifferentiableOn ℂ h (Metric.ball v ε) ∧
        Set.EqOn h f (Metric.ball 0 ρ ∩ Metric.ball v ε) := hall
  let εf : ℂ → ℝ := fun v =>
    if hv : v ∈ Metric.sphere (0 : ℂ) ρ then Classical.choose (hchoose v hv) else 1
  let hf_ext : ℂ → ℂ → ℂ := fun v =>
    if hv : v ∈ Metric.sphere (0 : ℂ) ρ then
      Classical.choose (Classical.choose_spec (hchoose v hv))
    else fun _ => 0
  have hε_pos : ∀ v ∈ Metric.sphere (0 : ℂ) ρ, 0 < εf v := fun v hv => by
    dsimp [εf]; rw [dif_pos hv]
    exact (Classical.choose_spec (Classical.choose_spec (hchoose v hv))).1
  have h_diff : ∀ v ∈ Metric.sphere (0 : ℂ) ρ,
      DifferentiableOn ℂ (hf_ext v) (Metric.ball v (εf v)) := fun v hv => by
    dsimp [εf, hf_ext]; rw [dif_pos hv, dif_pos hv]
    exact (Classical.choose_spec (Classical.choose_spec (hchoose v hv))).2.1
  have h_eqf : ∀ v ∈ Metric.sphere (0 : ℂ) ρ,
      Set.EqOn (hf_ext v) f (Metric.ball 0 ρ ∩ Metric.ball v (εf v)) := fun v hv => by
    dsimp [εf, hf_ext]; rw [dif_pos hv, dif_pos hv]
    exact (Classical.choose_spec (Classical.choose_spec (hchoose v hv))).2.2
  have h_inv_ext : ∀ v ∈ Metric.sphere (0 : ℂ) ρ,
      ∀ w ∈ Metric.ball v (εf v), P.eval (hf_ext v w) = w := by
    intro v hv
    have hv_norm : ‖v‖ = ρ := by simpa [Metric.mem_sphere, dist_zero_right] using hv
    obtain ⟨w₀, hw₀_ρ, hw₀_v, _⟩ := ball_sphere_inter_ball_zero_nonempty hρ hv_norm hv_norm
      (Metric.mem_ball_self (hε_pos v hv)) (Metric.mem_ball_self (hε_pos v hv))
    have hopen_inter : IsOpen (Metric.ball (0 : ℂ) ρ ∩ Metric.ball v (εf v)) :=
      Metric.isOpen_ball.inter Metric.isOpen_ball
    have hev : (fun w => P.eval (hf_ext v w)) =ᶠ[𝓝 w₀] id := by
      refine Filter.eventually_of_mem (hopen_inter.mem_nhds ⟨hw₀_ρ, hw₀_v⟩) ?_
      rintro w ⟨hwρ, hwv⟩
      change P.eval (hf_ext v w) = w
      rw [h_eqf v hv ⟨hwρ, hwv⟩, hf_inv w hwρ]
    have hcomp_an : AnalyticOnNhd ℂ (fun w => P.eval (hf_ext v w)) (Metric.ball v (εf v)) :=
      ((AnalyticOnNhd.eval_polynomial P).comp ((h_diff v hv).analyticOnNhd Metric.isOpen_ball)
        (fun _ _ => Set.mem_univ _))
    exact hcomp_an.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_id
      (convex_ball v (εf v)).isPreconnected hw₀_v hev
  have h_pair : ∀ v₁ ∈ Metric.sphere (0 : ℂ) ρ, ∀ v₂ ∈ Metric.sphere (0 : ℂ) ρ,
      Set.EqOn (hf_ext v₁) (hf_ext v₂) (Metric.ball v₁ (εf v₁) ∩ Metric.ball v₂ (εf v₂)) := by
    intro v₁ hv₁ v₂ hv₂ w hw
    have hv₁_norm : ‖v₁‖ = ρ := by simpa [Metric.mem_sphere, dist_zero_right] using hv₁
    have hv₂_norm : ‖v₂‖ = ρ := by simpa [Metric.mem_sphere, dist_zero_right] using hv₂
    obtain ⟨w₀, hw₀_ρ, hw₀_12⟩ := ball_sphere_inter_ball_zero_nonempty hρ hv₁_norm hv₂_norm hw.1 hw.2
    have hopen : IsOpen (Metric.ball v₁ (εf v₁) ∩ Metric.ball v₂ (εf v₂)) :=
      Metric.isOpen_ball.inter Metric.isOpen_ball
    have hconn : IsPreconnected (Metric.ball v₁ (εf v₁) ∩ Metric.ball v₂ (εf v₂)) :=
      ((convex_ball v₁ (εf v₁)).inter (convex_ball v₂ (εf v₂))).isPreconnected
    have heq0 : hf_ext v₁ w₀ = hf_ext v₂ w₀ := by
      rw [h_eqf v₁ hv₁ ⟨hw₀_ρ, hw₀_12.1⟩, h_eqf v₂ hv₂ ⟨hw₀_ρ, hw₀_12.2⟩]
    exact eqOn_right_inverse_of_mem hopen hconn
      ((h_diff v₁ hv₁).mono inter_subset_left) ((h_diff v₂ hv₂).mono inter_subset_right)
      (fun u hu => h_inv_ext v₁ hv₁ u hu.1) (fun u hu => h_inv_ext v₂ hv₂ u hu.2)
      hw₀_12 heq0 hw
  have hcov_sphere : Metric.sphere (0 : ℂ) ρ ⊆ ⋃ v ∈ Metric.sphere (0 : ℂ) ρ, Metric.ball v (εf v) :=
    fun v hv => Set.mem_biUnion hv (Metric.mem_ball_self (hε_pos v hv))
  obtain ⟨F, hF_sub, hF_fin, hF_cov⟩ := (isCompact_sphere (0 : ℂ) ρ).elim_finite_subcover_image
    (fun v _ => Metric.isOpen_ball) hcov_sphere
  set W : Set ℂ := Metric.ball 0 ρ ∪ ⋃ v ∈ F, Metric.ball v (εf v)
  have hW_open : IsOpen W :=
    Metric.isOpen_ball.union (isOpen_biUnion (fun _ _ => Metric.isOpen_ball))
  have hclosed_sub_W : Metric.closedBall (0 : ℂ) ρ ⊆ W := by
    intro w hw
    rcases lt_or_eq_of_le (by simpa [Metric.mem_closedBall, dist_zero_right] using hw : ‖w‖ ≤ ρ) with
      hlt | heq
    · exact Or.inl (by simpa [Metric.mem_ball, dist_zero_right] using hlt)
    · exact Or.inr (hF_cov (by simpa [Metric.mem_sphere, dist_zero_right] using heq))
  have hex_δ : ∃ δ : ℝ, 0 < δ ∧ Metric.ball (0 : ℂ) (ρ + δ) ⊆ W := by
    by_contra hno
    push Not at hno
    have hseq : ∀ n : ℕ, ∃ w ∈ Metric.ball (0 : ℂ) (ρ + 1 / ((n : ℝ) + 1)), w ∉ W := by
      intro n
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      exact Set.not_subset.mp (hno _ hpos)
    choose w hw_ball hw_notW using hseq
    have hw_cb : ∀ n : ℕ, w n ∈ Metric.closedBall (0 : ℂ) (ρ + 1) := fun n => by
      rw [Metric.mem_closedBall, dist_zero_right]
      have h1 : ‖w n‖ < ρ + 1 / ((n : ℝ) + 1) := by
        simpa [Metric.mem_ball, dist_zero_right] using hw_ball n
      have h2 : 1 / ((n : ℝ) + 1) ≤ 1 :=
        div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
      linarith
    obtain ⟨wstar, _, φ, hφ_mono, hφ_lim⟩ :=
      (isCompact_closedBall (0 : ℂ) (ρ + 1)).tendsto_subseq hw_cb
    have hnorm_le : ‖wstar‖ ≤ ρ := by
      have h1 : Tendsto (fun k => ‖w (φ k)‖) atTop (𝓝 ‖wstar‖) :=
        (continuous_norm.tendsto wstar).comp hφ_lim
      have h2 : Tendsto (fun k => ρ + 1 / ((φ k : ℝ) + 1)) atTop (𝓝 ρ) := by
        have ht : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have hcomp := ht.comp hφ_mono.tendsto_atTop
        simpa [add_zero] using tendsto_const_nhds.add hcomp
      exact le_of_tendsto_of_tendsto h1 h2 (Filter.Eventually.of_forall fun k =>
        le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hw_ball (φ k)))
    have hwstar_W : wstar ∈ W := hclosed_sub_W (by simpa [Metric.mem_closedBall, dist_zero_right] using hnorm_le)
    obtain ⟨k, hk⟩ := (hφ_lim.eventually (hW_open.mem_nhds hwstar_W)).exists
    exact hw_notW (φ k) hk
  obtain ⟨δ, hδ_pos, hball_sub_W⟩ := hex_δ
  let g : ℂ → ℂ := fun w =>
    if w ∈ Metric.ball (0 : ℂ) ρ then f w
    else if hw : ∃ v ∈ F, w ∈ Metric.ball v (εf v) then hf_ext (Classical.choose hw) w
    else 0
  have hg_on_ball : Set.EqOn g f (Metric.ball 0 ρ) := fun w hw => by
    dsimp [g]; rw [if_pos hw]
  have hg_on_ext : ∀ v ∈ F, Set.EqOn g (hf_ext v) (Metric.ball v (εf v)) := by
    intro v hv w hw
    have hv_sph : v ∈ Metric.sphere (0 : ℂ) ρ := hF_sub hv
    dsimp [g]
    split_ifs with hρw hex
    · exact (h_eqf v hv_sph ⟨hρw, hw⟩).symm
    · set v' := Classical.choose hex
      have hv'_spec := Classical.choose_spec hex
      exact h_pair v' (hF_sub hv'_spec.1) v hv_sph ⟨hv'_spec.2, hw⟩
    · exact absurd ⟨v, hv, hw⟩ hex
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 (ρ + δ)) := by
    intro w hw
    rcases hball_sub_W hw with hwρ | hwU
    · have hf_at : DifferentiableAt ℂ f w := hf_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hwρ)
      have hev : g =ᶠ[𝓝 w] f := Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hwρ) hg_on_ball
      exact (hf_at.congr_of_eventuallyEq hev).differentiableWithinAt
    · rcases Set.mem_iUnion₂.mp hwU with ⟨v, hvF, hwv⟩
      have hv_at : DifferentiableAt ℂ (hf_ext v) w :=
        (h_diff v (hF_sub hvF)).differentiableAt (Metric.isOpen_ball.mem_nhds hwv)
      have hev : g =ᶠ[𝓝 w] hf_ext v :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hwv) (hg_on_ext v hvF)
      exact (hv_at.congr_of_eventuallyEq hev).differentiableWithinAt
  have hg0 : g 0 = 0 := (hg_on_ball (Metric.mem_ball_self hρ)).trans hf0
  have hg_inv : ∀ w ∈ Metric.ball 0 (ρ + δ), P.eval (g w) = w := by
    intro w hw
    rcases hball_sub_W hw with hwρ | hwU
    · rw [hg_on_ball hwρ]; exact hf_inv w hwρ
    · rcases Set.mem_iUnion₂.mp hwU with ⟨v, hvF, hwv⟩
      rw [hg_on_ext v hvF hwv]; exact h_inv_ext v (hF_sub hvF) w hwv
  exact hmax (ρ + δ) g (by linarith) hg_diff hg0 hg_inv

/-! ### Part 5: Radial Convergence to a Critical Point Over `v` -/

private lemma poly_bounded_preimage {d : ℕ} (hd : 2 ≤ d) {P : ℂ[X]} (hdeg : P.natDegree = d)
    (R : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ z : ℂ, ‖P.eval z‖ ≤ R → ‖z‖ ≤ M := by
  have hlead_ne : P.leadingCoeff ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr (by intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg; omega)
  have hlead_pos : 0 < ‖P.leadingCoeff‖ := norm_pos_iff.mpr hlead_ne
  set B : ℝ := ∑ j ∈ Finset.range d, ‖P.coeff j‖
  have hB_nn : 0 ≤ B := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  set M : ℝ := max 1 (max ((2 * B) / ‖P.leadingCoeff‖) ((2 * max R 0) / ‖P.leadingCoeff‖ + 1))
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨M, hM_pos, ?_⟩
  intro z hz
  by_contra hgt
  push Not at hgt
  have hz1 : 1 ≤ ‖z‖ := le_trans (le_max_left _ _) (le_of_lt hgt)
  have hsum : P.eval z = ∑ j ∈ Finset.range (d + 1), P.coeff j * z ^ j :=
    Polynomial.eval_eq_sum_range' (p := P) (by omega) z
  have htail : ‖P.eval z - P.leadingCoeff * z ^ d‖ ≤ B * ‖z‖ ^ (d - 1) := by
    rw [hsum, Finset.sum_range_succ, ← hdeg, ← Polynomial.leadingCoeff, hdeg, add_sub_cancel_right]
    calc
      ‖∑ j ∈ Finset.range d, P.coeff j * z ^ j‖
          ≤ ∑ j ∈ Finset.range d, ‖P.coeff j * z ^ j‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range d, ‖P.coeff j‖ * ‖z‖ ^ (d - 1) := by
            apply Finset.sum_le_sum
            intro j hj
            rw [norm_mul, norm_pow]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ hz1 (by have := Finset.mem_range.mp hj; omega)) (norm_nonneg _)
      _ = B * ‖z‖ ^ (d - 1) := by rw [← Finset.sum_mul]
  have htri : ‖P.leadingCoeff‖ * ‖z‖ ^ d - B * ‖z‖ ^ (d - 1) ≤ ‖P.eval z‖ := by
    have h1 := norm_sub_norm_le (P.leadingCoeff * z ^ d) (P.leadingCoeff * z ^ d - P.eval z)
    rw [sub_sub_cancel, norm_mul, norm_pow, norm_sub_rev] at h1
    linarith
  have hpow : ‖z‖ ^ d = ‖z‖ ^ (d - 1) * ‖z‖ := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
  have hz_ge_B : 2 * B ≤ ‖P.leadingCoeff‖ * ‖z‖ := by
    have h1 : (2 * B) / ‖P.leadingCoeff‖ < ‖z‖ :=
      lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hgt
    have := (div_lt_iff₀ hlead_pos).mp h1
    linarith
  have hpow_ge1 : 1 ≤ ‖z‖ ^ (d - 1) := one_le_pow₀ hz1
  have hhalf : (‖P.leadingCoeff‖ / 2) * ‖z‖ ≤ ‖P.eval z‖ := by
    have h1 : (‖P.leadingCoeff‖ / 2) * ‖z‖ * ‖z‖ ^ (d - 1) ≤
        ‖P.leadingCoeff‖ * ‖z‖ ^ d - B * ‖z‖ ^ (d - 1) := by
      rw [hpow]
      nlinarith [pow_nonneg (norm_nonneg z) (d - 1)]
    have h2 : (‖P.leadingCoeff‖ / 2) * ‖z‖ ≤ (‖P.leadingCoeff‖ / 2) * ‖z‖ * ‖z‖ ^ (d - 1) := by
      nlinarith [mul_pos (half_pos hlead_pos) (lt_of_lt_of_le zero_lt_one hz1)]
    linarith
  have hz_ge_R : (2 * max R 0) / ‖P.leadingCoeff‖ + 1 < ‖z‖ :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hgt
  have hgt_R : max R 0 < (‖P.leadingCoeff‖ / 2) * ‖z‖ := by
    have h1 : (2 * max R 0) / ‖P.leadingCoeff‖ < ‖z‖ := by linarith
    have h2 := (div_lt_iff₀ hlead_pos).mp h1
    linarith
  linarith [le_max_left R 0]

/-- Unconditional existence of a maximal first inverse branch `(f, ρ)` and a first singular
    target `(v, c₁)` for every normalized complex polynomial `P` of degree `d ≥ 2`. -/
theorem exists_first_inverse_branch_and_singular_target
    (d : ℕ) (hd : 2 ≤ d) (P : ℂ[X]) (hP : IsNormalized d P) :
    ∃ (f : ℂ → ℂ) (ρ : ℝ) (v c₁ : ℂ),
      IsFirstInverseBranch P f ρ ∧ IsFirstSingularTarget P f ρ v c₁ := by
  obtain ⟨f, ρ, hbr⟩ := exists_first_inverse_branch hd hP
  obtain ⟨v, hv_sph, hno_ext⟩ := exists_singular_boundary_point hbr
  rcases hbr with ⟨hρ, hf_diff, hf0, hf_inv, hmax⟩
  have hv_norm : ‖v‖ = ρ := by simpa [Metric.mem_sphere, dist_zero_right] using hv_sph
  set γ : ℝ → ℂ := fun t => f ((t : ℂ) * v)
  have hγ_mem : ∀ t ∈ Set.Ico (0 : ℝ) 1, (t : ℂ) * v ∈ Metric.ball (0 : ℂ) ρ := by
    intro t ht
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg ht.1, hv_norm]
    nlinarith [ht.2, hρ]
  have hPγ : ∀ t ∈ Set.Ico (0 : ℝ) 1, P.eval (γ t) = (t : ℂ) * v :=
    fun t ht => hf_inv _ (hγ_mem t ht)
  obtain ⟨M, hM_pos, hM_bdd⟩ := poly_bounded_preimage hd hP.1 ρ
  have hγ_bdd : ∀ t ∈ Set.Ico (0 : ℝ) 1, γ t ∈ Metric.closedBall (0 : ℂ) M := by
    intro t ht
    rw [Metric.mem_closedBall, dist_zero_right]
    refine hM_bdd (γ t) ?_
    rw [hPγ t ht, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1, hv_norm]
    nlinarith [ht.2, hρ]
  have hPv_ne : P - C v ≠ 0 := by
    intro h0
    have hdeg : (P - C v).natDegree = d := by
      have h1 : (C v : ℂ[X]).natDegree < P.natDegree := by
        rw [Polynomial.natDegree_C, hP.1]; omega
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt h1, hP.1]
    rw [h0, Polynomial.natDegree_zero] at hdeg
    omega
  set Fv : Finset ℂ := (P - C v).roots.toFinset
  have hmem_Fv : ∀ z : ℂ, z ∈ Fv ↔ P.eval z = v := fun z => by
    simp [Fv, Multiset.mem_toFinset, Polynomial.mem_roots hPv_ne, sub_eq_zero]
  have hsep : ∃ δ : ℝ, 0 < δ ∧
      ∀ c ∈ Fv, ∀ c' ∈ Fv, c ≠ c' → 2 * δ < ‖c - c'‖ := by
    set pairs : Finset (ℂ × ℂ) := (Fv ×ˢ Fv).filter (fun p => p.1 ≠ p.2)
    by_cases hp : pairs.Nonempty
    · obtain ⟨p₀, hp₀, hp₀_min⟩ := pairs.exists_min_image (fun p => ‖p.1 - p.2‖) hp
      have hp₀_ne : p₀.1 ≠ p₀.2 := (Finset.mem_filter.mp hp₀).2
      have hmin_pos : 0 < ‖p₀.1 - p₀.2‖ := norm_sub_pos_iff.mpr hp₀_ne
      refine ⟨‖p₀.1 - p₀.2‖ / 3, by linarith, ?_⟩
      intro c hc c' hc' hne
      have hmem_p : (c, c') ∈ pairs :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hc, hc'⟩, hne⟩
      have hle := hp₀_min (c, c') hmem_p
      linarith
    · refine ⟨1, zero_lt_one, ?_⟩
      intro c hc c' hc' hne
      exfalso
      exact hp ⟨(c, c'), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hc, hc'⟩, hne⟩⟩
  obtain ⟨δ, hδ_pos, hδ_sep⟩ := hsep
  have hdisj : ∀ c ∈ Fv, ∀ c' ∈ Fv, c ≠ c' →
      Disjoint (Metric.ball c δ) (Metric.ball c' δ) := by
    intro c hc c' hc' hne
    rw [Set.disjoint_left]
    intro z hzc hzc'
    rw [Metric.mem_ball, dist_eq_norm] at hzc hzc'
    have htri : ‖c - c'‖ ≤ ‖z - c‖ + ‖z - c'‖ := by
      calc
        ‖c - c'‖ = ‖(z - c') - (z - c)‖ := by ring_nf
        _ ≤ ‖z - c'‖ + ‖z - c‖ := norm_sub_le _ _
        _ = ‖z - c‖ + ‖z - c'‖ := add_comm _ _
    linarith [hδ_sep c hc c' hc' hne]
  have hnbhd : ∀ ε : ℝ, 0 < ε → ∃ t₀ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ t ∈ Set.Ico t₀ 1, ∃ c ∈ Fv, γ t ∈ Metric.ball c ε := by
    intro ε hε
    by_contra hno
    push Not at hno
    have hseq : ∀ n : ℕ, ∃ t ∈ Set.Ico (1 - 1 / ((n : ℝ) + 2)) 1,
        ∀ c ∈ Fv, γ t ∉ Metric.ball c ε := by
      intro n
      have hmem_Ioo : 1 - 1 / ((n : ℝ) + 2) ∈ Set.Ioo (0 : ℝ) 1 := by
        have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        constructor
        · have : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one hpos).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
          linarith
        · have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
          linarith
      exact hno _ hmem_Ioo
    choose t ht_Ico ht_out using hseq
    have ht_01 : ∀ n : ℕ, t n ∈ Set.Ico (0 : ℝ) 1 := fun n => by
      have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hlt1 : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one hpos).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
      exact ⟨by linarith [(ht_Ico n).1], (ht_Ico n).2⟩
    obtain ⟨zstar, _, φ, hφ_mono, hφ_lim⟩ :=
      (isCompact_closedBall (0 : ℂ) M).tendsto_subseq (fun n => hγ_bdd (t n) (ht_01 n))
    have ht_lim : Tendsto (fun k => t (φ k)) atTop (𝓝 1) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
        (fun k => (ht_Ico (φ k)).1) (fun k => le_of_lt (ht_Ico (φ k)).2)
      have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
        refine h1.congr (fun n => ?_)
        push_cast; ring_nf
      simpa [sub_zero] using tendsto_const_nhds.sub (h0.comp hφ_mono.tendsto_atTop)
    have hPz : P.eval zstar = v := by
      have h1 : Tendsto (fun k => P.eval (γ (t (φ k)))) atTop (𝓝 (P.eval zstar)) :=
        (P.continuous.tendsto zstar).comp hφ_lim
      have h2 : Tendsto (fun k => P.eval (γ (t (φ k)))) atTop (𝓝 v) := by
        have heq : (fun k => P.eval (γ (t (φ k)))) = fun k => ((t (φ k) : ℝ) : ℂ) * v := by
          ext k; exact hPγ (t (φ k)) (ht_01 (φ k))
        rw [heq]
        simpa [one_mul] using
          ((Complex.continuous_ofReal.tendsto 1).comp ht_lim).mul tendsto_const_nhds
      exact tendsto_nhds_unique h1 h2
    have hzstar_Fv : zstar ∈ Fv := (hmem_Fv zstar).mpr hPz
    obtain ⟨k, hk⟩ := (hφ_lim.eventually (Metric.ball_mem_nhds zstar hε)).exists
    exact ht_out (φ k) zstar hzstar_Fv hk
  obtain ⟨t₀, ht₀_Ioo, ht₀_cov⟩ := hnbhd δ hδ_pos
  obtain ⟨c₁, hc₁_Fv, hγt₀⟩ := ht₀_cov t₀ ⟨le_rfl, ht₀_Ioo.2⟩
  have hγ_stay : ∀ t ∈ Set.Ico t₀ 1, γ t ∈ Metric.ball c₁ δ := by
    have hγ_cont : ContinuousOn γ (Set.Ico t₀ 1) := by
      have h1 : ContinuousOn (fun t : ℝ => (t : ℂ) * v) (Set.Ico t₀ 1) :=
        (Complex.continuous_ofReal.mul continuous_const).continuousOn
      refine hf_diff.continuousOn.comp h1 (fun t ht => hγ_mem t ⟨by linarith [ht₀_Ioo.1, ht.1], ht.2⟩)
    have hconn : IsConnected (γ '' Set.Ico t₀ 1) :=
      (isConnected_Ico ht₀_Ioo.2).image γ hγ_cont
    set U₁ : Set ℂ := Metric.ball c₁ δ
    set U₂ : Set ℂ := ⋃ c ∈ Fv.erase c₁, Metric.ball c δ
    have hU₁_open : IsOpen U₁ := Metric.isOpen_ball
    have hU₂_open : IsOpen U₂ := isOpen_biUnion (fun _ _ => Metric.isOpen_ball)
    have hU_disj : Disjoint U₁ U₂ := by
      rw [Set.disjoint_left]
      intro z hz1 hz2
      rcases Set.mem_iUnion₂.mp hz2 with ⟨c, hc, hzc⟩
      have hc' := Finset.mem_erase.mp hc
      exact Set.disjoint_left.mp (hdisj c₁ hc₁_Fv c hc'.2 hc'.1.symm) hz1 hzc
    have hcov : γ '' Set.Ico t₀ 1 ⊆ U₁ ∪ U₂ := by
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨c, hcFv, hzc⟩ := ht₀_cov t ht
      by_cases hcc : c = c₁
      · exact Or.inl (by dsimp [U₁]; rwa [← hcc])
      · exact Or.inr (Set.mem_biUnion (Finset.mem_erase.mpr ⟨hcc, hcFv⟩) hzc)
    have hsub : γ '' Set.Ico t₀ 1 ⊆ U₁ := by
      by_contra hnot
      obtain ⟨z₂, hz₂_im, hz₂_n1⟩ := Set.not_subset.mp hnot
      have hz₂_2 : z₂ ∈ U₂ := (hcov hz₂_im).resolve_left hz₂_n1
      have hne1 : ((γ '' Set.Ico t₀ 1) ∩ U₁).Nonempty := ⟨γ t₀, ⟨t₀, ⟨le_rfl, ht₀_Ioo.2⟩, rfl⟩, hγt₀⟩
      have hne2 : ((γ '' Set.Ico t₀ 1) ∩ U₂).Nonempty := ⟨z₂, hz₂_im, hz₂_2⟩
      rcases hconn.isPreconnected U₁ U₂ hU₁_open hU₂_open hcov hne1 hne2 with ⟨z, _, hz1, hz2⟩
      exact Set.disjoint_left.mp hU_disj hz1 hz2
    intro t ht
    exact hsub ⟨t, ht, rfl⟩
  have hγ_lim : Tendsto γ (𝓝[<] 1) (𝓝 c₁) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set ε' : ℝ := min ε δ
    have hε'_pos : 0 < ε' := lt_min hε hδ_pos
    obtain ⟨t₁, ht₁_Ioo, ht₁_cov⟩ := hnbhd ε' hε'_pos
    set t₂ : ℝ := max t₀ t₁
    have ht₂_lt : t₂ < 1 := max_lt ht₀_Ioo.2 ht₁_Ioo.2
    refine Filter.eventually_of_mem (Ioo_mem_nhdsLT ht₂_lt) ?_
    intro t ht
    have ht_t₀ : t ∈ Set.Ico t₀ 1 := ⟨le_trans (le_max_left _ _) (le_of_lt ht.1), ht.2⟩
    have ht_t₁ : t ∈ Set.Ico t₁ 1 := ⟨le_trans (le_max_right _ _) (le_of_lt ht.1), ht.2⟩
    obtain ⟨c, hcFv, hγc⟩ := ht₁_cov t ht_t₁
    have hγc₁ : γ t ∈ Metric.ball c₁ δ := hγ_stay t ht_t₀
    have hc_eq : c = c₁ := by
      by_contra hne
      have hγc_δ : γ t ∈ Metric.ball c δ := Metric.ball_subset_ball (min_le_right _ _) hγc
      exact Set.disjoint_left.mp (hdisj c hcFv c₁ hc₁_Fv hne) hγc_δ hγc₁
    rw [hc_eq] at hγc
    exact Metric.mem_ball.mp (Metric.ball_subset_ball (min_le_left _ _) hγc)
  have hPc₁ : P.eval c₁ = v := (hmem_Fv c₁).mp hc₁_Fv
  have hP'c₁ : P.derivative.eval c₁ = 0 := by
    by_contra hP'_ne
    have hP_an : AnalyticAt ℂ (fun z : ℂ => P.eval z) c₁ :=
      (AnalyticOnNhd.eval_polynomial P) c₁ (Set.mem_univ c₁)
    have hderiv_ne : deriv (fun z : ℂ => P.eval z) c₁ ≠ 0 := by
      rwa [(P.hasDerivAt c₁).deriv]
    set h : ℂ → ℂ := hP_an.hasStrictDerivAt.localInverse _ _ _ hderiv_ne
    have hh_an : AnalyticAt ℂ h v := by
      simpa [h, hPc₁] using hP_an.analyticAt_localInverse hderiv_ne
    have hright : ∀ᶠ w in 𝓝 v, P.eval (h w) = w := by
      simpa [h, hPc₁] using HasStrictDerivAt.eventually_right_inverse (hf := hP_an.hasStrictDerivAt)
        (hf' := hderiv_ne)
    have hleft : ∀ᶠ z in 𝓝 c₁, h (P.eval z) = z :=
      HasStrictDerivAt.eventually_left_inverse ..
    have hdiff_ev : ∀ᶠ w in 𝓝 v, DifferentiableAt ℂ h w :=
      hh_an.eventually_analyticAt.mono (fun w hw => hw.differentiableAt)
    obtain ⟨ε, hε, hball_v⟩ := Metric.eventually_nhds_iff_ball.mp (hdiff_ev.and hright)
    have ht_v : Tendsto (fun t : ℝ => (t : ℂ) * v) (𝓝[<] 1) (𝓝 v) := by
      have hc : Continuous (fun t : ℝ => (t : ℂ) * v) :=
        Complex.continuous_ofReal.mul continuous_const
      simpa [one_mul] using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    have hev_left : ∀ᶠ t : ℝ in 𝓝[<] 1, h (P.eval (γ t)) = γ t := hγ_lim.eventually hleft
    have hev_ball : ∀ᶠ t : ℝ in 𝓝[<] 1, (t : ℂ) * v ∈ Metric.ball v ε :=
      ht_v.eventually (Metric.ball_mem_nhds v hε)
    have hev_Ioo : ∀ᶠ t : ℝ in 𝓝[<] 1, t ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
    obtain ⟨tstar, ht_left, ht_ball, ht_Ioo⟩ := (hev_left.and (hev_ball.and hev_Ioo)).exists
    set wstar : ℂ := (tstar : ℂ) * v
    have hwstar_ρ : wstar ∈ Metric.ball (0 : ℂ) ρ :=
      hγ_mem tstar ⟨le_of_lt ht_Ioo.1, ht_Ioo.2⟩
    have hwstar_eq : h wstar = f wstar := by
      have h1 : P.eval (γ tstar) = wstar := hPγ tstar ⟨le_of_lt ht_Ioo.1, ht_Ioo.2⟩
      simpa [wstar, γ, h1] using ht_left
    have hh_diff : DifferentiableOn ℂ h (Metric.ball v ε) :=
      fun w hw => (hball_v w hw).1.differentiableWithinAt
    have heqOn : Set.EqOn h f (Metric.ball 0 ρ ∩ Metric.ball v ε) :=
      eqOn_right_inverse_of_mem
        (Metric.isOpen_ball.inter Metric.isOpen_ball)
        ((convex_ball (0 : ℂ) ρ).inter (convex_ball v ε)).isPreconnected
        (hh_diff.mono inter_subset_right) (hf_diff.mono inter_subset_left)
        (fun w hw => (hball_v w hw.2).2) (fun w hw => hf_inv w hw.1)
        ⟨hwstar_ρ, ht_ball⟩ hwstar_eq
    exact hno_ext ⟨ε, h, hε, hh_diff, heqOn⟩
  exact ⟨f, ρ, v, c₁, ⟨hρ, hf_diff, hf0, hf_inv, hmax⟩, hv_norm, hP'c₁, hPc₁, hγ_lim⟩

end DualSmale.Proofs
end
end
