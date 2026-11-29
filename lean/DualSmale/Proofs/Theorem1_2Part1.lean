/-
DualSmale — Theorem 1.2 Part 1: sharp asymptotic constant `lim_{d → ∞} d * D_min(d) = 1`,
plus the reusable sharp lower bound `liminf ∂_in u_d(b_d) ≥ 1` and target-concentration
inequality `1 ≤ ∫_{v=A} |u|⁻² dμ` used in Theorem 1.2 Part 2.
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import DualSmale.Defs.Basic
public import DualSmale.Proofs.AffineAndEquality
public import DualSmale.Proofs.MacroAndFinalCore
public import DualSmale.Proofs.Section2Discharge
public import DualSmale.Proofs.MixedGrunsky
public import DualSmale.Proofs.BlaschkeSharp
public import DualSmale.Proofs.ProperBlaschke
public import DualSmale.Proofs.RiemannMappingFull
public import DualSmale.Proofs.HomologicalCauchy
public import DualSmale.Proofs.RightHalfPlaneTools
public import DualSmale.Proofs.SchlichtAndKoebe
public import DualSmale.Proofs.Section2And3Deep
public import DualSmale.Proofs.CoalescenceAndTract
public import DualSmale.Proofs.Theorem1_2Cores
public import DualSmale.Proofs.WeakMeasureCompactness

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

@[expose] public section

noncomputable section

namespace DualSmale.Proofs

open DualSmale Polynomial Complex Filter Metric Set Topology
open scoped Topology BigOperators Classical

/-! ### Part 1: General Tangent-Disc Uniformization (`s = 1`) & Right-Half-Plane Green Function -/

/-- **General Tangent-Disc Uniformization at a Regular Boundary Point (`s = 1`):**
    For a normalized polynomial `Q` of degree `d ≥ 2`, `v ≠ 0`, open component
    `U := connectedComponentIn (Q⁻¹(tangentDisc v 1)) p₀` (`Q p₀ ∈ tangentDisc v 1`), and
    local inverse `loc : ball 0 δ₀ → ℂ` of `Q` (`loc 0 = 0`, `Q(loc w) = w`,
    `loc(t v) ∈ U` for small `t > 0`), there exists a biholomorphism `ξ : U ≃ rightHalfPlane`
    satisfying `((v / Q w - 1/2) / ξ w) → 1` as `w → 0` within `U`, and for EVERY `z ∈ U`:
    `2 * (ξ z).re / d ≤ ‖v‖² / ‖z‖²`! -/
theorem exists_tangentDisc_unit_uniformization
    {d : ℕ} (hd : 2 ≤ d) {Q : ℂ[X]} (hQ : IsNormalized d Q)
    {v p₀ : ℂ} (hv : 0 < ‖v‖) (hp₀ : Q.eval p₀ ∈ tangentDisc v 1)
    {loc : ℂ → ℂ} {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hloc_diff : DifferentiableOn ℂ loc (Metric.ball 0 δ₀))
    (hloc0 : loc 0 = 0)
    (hloc_inv : ∀ w ∈ Metric.ball (0 : ℂ) δ₀, Q.eval (loc w) = w)
    (hloc_in : ∀ t : ℝ, 0 < t → t * ‖v‖ < δ₀ → t < 2 → loc ((t : ℂ) * v) ∈ connectedComponentIn (Q.eval ⁻¹' tangentDisc v 1) p₀) :
    let U := connectedComponentIn (Q.eval ⁻¹' tangentDisc v 1) p₀
    HasNoHoles U ∧
    ∃ ξ : ℂ → ℂ,
      DifferentiableOn ℂ ξ U ∧
      BijOn ξ U rightHalfPlane ∧
      Tendsto (fun w => (v / Q.eval w - (1 / 2 : ℂ)) / ξ w) (𝓝[U] 0) (𝓝 1) ∧
      ∀ z ∈ U, 2 * (ξ z).re / (d : ℝ) ≤ ‖v‖ ^ 2 / ‖z‖ ^ 2 := by
  intro U
  have hv_ne : v ≠ 0 := norm_pos_iff.mp hv
  have hΔ_eq : tangentDisc v 1 = Metric.ball v ‖v‖ := by
    ext w; simp [tangentDisc, mem_ball, dist_eq_norm]
  have hU_noHoles : HasNoHoles U := by
    have hset : (Q.eval ⁻¹' tangentDisc v 1) = {z : ℂ | ‖Q.eval z - v‖ < ‖v‖} := by
      ext z; simp [tangentDisc]
    dsimp [U]; rw [hset]
    exact hasNoHoles_polySublevel_component Q v ‖v‖ (by rw [hQ.1]; omega) (by simpa [tangentDisc] using hp₀)
  have hU_open : IsOpen U := hU_noHoles.1
  have hU_ne_univ : U ≠ Set.univ := fun h => by
    have h0U : (0 : ℂ) ∈ U := h.symm ▸ Set.mem_univ 0
    have h0Δ : Q.eval 0 ∈ tangentDisc v 1 := connectedComponentIn_subset (Q.eval ⁻¹' tangentDisc v 1) p₀ h0U
    simp [tangentDisc, hQ.2.1] at h0Δ
  -- Shrink `δ₁ ≤ min δ₀ ‖v‖` so `loc '' (ball 0 δ₁ ∩ tangentDisc v 1) ⊆ U`!
  set δ₁ : ℝ := min (δ₀ / 2) (‖v‖ / 2)
  have hδ₁_pos : 0 < δ₁ := lt_min (half_pos hδ₀) (half_pos hv)
  have hloc_inter_U : ∀ w ∈ Metric.ball (0 : ℂ) δ₁ ∩ tangentDisc v 1, loc w ∈ U := by
    have hconv : IsPreconnected (Metric.ball (0 : ℂ) δ₁ ∩ tangentDisc v 1) := by
      rw [hΔ_eq]; exact ((convex_ball (0 : ℂ) δ₁).inter (convex_ball v ‖v‖)).isPreconnected
    have himg_conn : IsPreconnected (loc '' (Metric.ball (0 : ℂ) δ₁ ∩ tangentDisc v 1)) :=
      hconv.image loc (hloc_diff.continuousOn.mono (Set.inter_subset_left.trans (Metric.ball_subset_ball (by dsimp [δ₁]; linarith [min_le_left (δ₀ / 2) (‖v‖ / 2)]))))
    set t₀ : ℝ := δ₁ / (2 * ‖v‖)
    have ht₀_pos : 0 < t₀ := by dsimp [t₀]; positivity
    have ht₀_lt2 : t₀ < 2 := by dsimp [t₀, δ₁]; rw [div_lt_iff₀ (by positivity)]; linarith [min_le_right (δ₀ / 2) (‖v‖ / 2)]
    have ht₀_mem : (t₀ : ℂ) * v ∈ Metric.ball (0 : ℂ) δ₁ ∩ tangentDisc v 1 := by
      refine ⟨?_, ?_⟩
      · rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht₀_pos.le]
        dsimp [t₀]; field_simp [hv.ne']; linarith
      · rw [hΔ_eq, mem_ball, dist_eq_norm]
        have heq : (t₀ : ℂ) * v - v = -(((1 - t₀ : ℝ) : ℂ) * v) := by push_cast; ring
        have ht₀_lt1 : t₀ < 1 := by dsimp [t₀, δ₁]; rw [div_lt_iff₀ (by positivity)]; linarith [min_le_right (δ₀ / 2) (‖v‖ / 2)]
        rw [heq, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; nlinarith
    have ht₀_U : loc ((t₀ : ℂ) * v) ∈ U := hloc_in t₀ ht₀_pos
      (by dsimp [t₀]; field_simp [hv.ne']; linarith [min_le_left (δ₀ / 2) (‖v‖ / 2)]) ht₀_lt2
    have hsub_pre : loc '' (Metric.ball (0 : ℂ) δ₁ ∩ tangentDisc v 1) ⊆ Q.eval ⁻¹' tangentDisc v 1 := by
      rintro z ⟨w, hw, rfl⟩
      change Q.eval (loc w) ∈ tangentDisc v 1
      rw [hloc_inv w (Metric.ball_subset_ball (by dsimp [δ₁]; linarith [min_le_left (δ₀ / 2) (‖v‖ / 2)]) hw.1)]
      exact hw.2
    have hsub_U : loc '' (Metric.ball (0 : ℂ) δ₁ ∩ tangentDisc v 1) ⊆ U := by
      have heq_cc : U = connectedComponentIn (Q.eval ⁻¹' tangentDisc v 1) (loc ((t₀ : ℂ) * v)) :=
        connectedComponentIn_eq ht₀_U
      rw [heq_cc]
      exact himg_conn.subset_connectedComponentIn ⟨(t₀ : ℂ) * v, ht₀_mem, rfl⟩ hsub_pre
    exact fun w hw => hsub_U ⟨w, hw, rfl⟩
  -- Riemann map `φ : U ≃ 𝔻` (`ψ : 𝔻 ≃ U`, `φ p₀ = 0`)!
  have hp₀_U : p₀ ∈ U := mem_connectedComponentIn hp₀
  obtain ⟨φ, ψ, hφ_diff, hψ_diff, hφ_bij, hψ_bij, hψφ, hφψ, hφ0, _, _⟩ :=
    riemann_mapping_of_hasSqrt (isAnalyticallySimplyConnected_of_hasNoHoles hU_noHoles) hU_ne_univ hp₀_U
  -- Map right half-disc `closedBall 0 η₀ ∩ {Re u > 0}` into `ball 0 δ₁ ∩ tangentDisc v 1` via
  -- `wMap u := 2 v u / (1 + u)` (wait: `w = 2 v u / (1 + u)` ↔ `v / w - 1/2 = 1 / (2 u)`!).
  let wMap : ℂ → ℂ := fun u => 2 * v * u / (1 + u)
  set η₀ : ℝ := min (1 / 4) (δ₁ / (8 * ‖v‖))
  have hη₀_pos : 0 < η₀ := lt_min (by norm_num) (by positivity)
  have hwMap_den : ∀ u : ℂ, ‖u‖ ≤ η₀ → 1 + u ≠ 0 := fun u hu h0 => by
    have h1 : ‖u‖ = 1 := by have : u = -1 := eq_neg_of_add_eq_zero_right h0; simp [this]
    have h2 : η₀ ≤ 1 / 4 := min_le_left _ _
    linarith
  have hwMap_ball : ∀ u : ℂ, ‖u‖ ≤ η₀ → wMap u ∈ Metric.ball (0 : ℂ) δ₁ := fun u hu => by
    rw [mem_ball_zero_iff]; dsimp [wMap]
    rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat]
    have hden_ge : 1 / 2 ≤ ‖1 + u‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) (-u); rw [sub_neg_eq_add, norm_one, norm_neg] at htri
      linarith [min_le_left (1 / 4 : ℝ) (δ₁ / (8 * ‖v‖))]
    have hnum_le : 2 * ‖v‖ * ‖u‖ ≤ δ₁ / 4 := by
      have h1 : ‖u‖ ≤ δ₁ / (8 * ‖v‖) := hu.trans (min_le_right _ _)
      have h2 := (le_div_iff₀ (by positivity : 0 < 8 * ‖v‖)).mp h1
      linarith
    rw [div_lt_iff₀ (by linarith)]
    have hden_mul : δ₁ / 2 ≤ δ₁ * ‖1 + u‖ := by nlinarith
    linarith
  have hwMap_in_Δ : ∀ u : ℂ, ‖u‖ ≤ η₀ → 0 < u.re → wMap u ∈ tangentDisc v 1 := fun u hu hre => by
    rw [hΔ_eq, mem_ball, dist_eq_norm]
    have hden := hwMap_den u hu
    have hden' : u + 1 ≠ 0 := by rwa [add_comm]
    have hsub : wMap u - v = v * ((u - 1) / (u + 1)) := by dsimp [wMap]; field_simp [hden, hden']; ring
    rw [hsub, norm_mul, norm_div]
    have hlt : ‖u - 1‖ < ‖u + 1‖ := by
      have hsq : ‖u + 1‖ ^ 2 - ‖u - 1‖ ^ 2 = 4 * u.re := by
        simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
          Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, add_zero, sub_zero]; ring
      nlinarith [norm_nonneg (u + 1), norm_nonneg (u - 1)]
    have hdiv_lt : ‖u - 1‖ / ‖u + 1‖ < 1 := (div_lt_one (by rw [add_comm]; exact norm_pos_iff.mpr hden)).mpr hlt
    nlinarith
  have hwMap_not_Δ_im : ∀ y : ℝ, |y| ≤ η₀ → wMap ((y : ℂ) * Complex.I) ∉ tangentDisc v 1 := fun y hy hmem => by
    rw [hΔ_eq, mem_ball, dist_eq_norm] at hmem
    have hnorm_y : ‖(y : ℂ) * Complex.I‖ ≤ η₀ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]; exact hy
    have hden := hwMap_den _ hnorm_y
    have hden' : (y : ℂ) * Complex.I + 1 ≠ 0 := by rwa [add_comm]
    have hsub : wMap ((y : ℂ) * Complex.I) - v = v * (((y : ℂ) * Complex.I - 1) / ((y : ℂ) * Complex.I + 1)) := by
      dsimp [wMap]; field_simp [hden, hden']; ring
    rw [hsub, norm_mul, norm_div] at hmem
    have heq_norm : ‖(y : ℂ) * Complex.I - 1‖ = ‖(y : ℂ) * Complex.I + 1‖ := by
      have hsq : ‖(y : ℂ) * Complex.I + 1‖ ^ 2 - ‖(y : ℂ) * Complex.I - 1‖ ^ 2 = 0 := by
        simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
          Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im]; ring
      nlinarith [norm_nonneg ((y : ℂ) * Complex.I + 1), norm_nonneg ((y : ℂ) * Complex.I - 1)]
    rw [heq_norm, div_self (by rw [add_comm]; exact norm_ne_zero_iff.mpr hden), mul_one] at hmem
    exact lt_irrefl ‖v‖ hmem
  -- Pull back `φ` to `g(u) := φ(loc(wMap u))` on `closedBall 0 η₀ ∩ {Re u > 0}`: `‖g u‖ → 1` along `iℝ`!
  let g : ℂ → ℂ := fun u => φ (loc (wMap u))
  have hg_lt1 : ∀ u : ℂ, ‖u‖ ≤ η₀ → 0 < u.re → ‖g u‖ < 1 := fun u hu hre =>
    mem_ball_zero_iff.mp (hφ_bij.mapsTo (hloc_inter_U _ ⟨hwMap_ball u hu, hwMap_in_Δ u hu hre⟩))
  have hg_bdry : ∀ y : ℝ, |y| ≤ η₀ →
      Tendsto (fun u => ‖g u‖) (𝓝[Metric.closedBall (0 : ℂ) η₀ ∩ {u : ℂ | 0 < u.re}] ((y : ℂ) * Complex.I)) (𝓝 1) := by
    intro y hy
    rw [Metric.tendsto_nhds]
    intro ε hε; by_contra hnot; rw [Filter.not_eventually] at hnot
    have hex : ∀ n : ℕ, ∃ u ∈ Metric.closedBall (0 : ℂ) η₀ ∩ {u : ℂ | 0 < u.re},
        dist u ((y : ℂ) * Complex.I) < 1 / ((n : ℝ) + 1) ∧ ε ≤ |‖g u‖ - 1| := by
      intro n
      have hfreq := Filter.frequently_iff.mp hnot
        (inter_mem_nhdsWithin _ (Metric.ball_mem_nhds ((y : ℂ) * Complex.I) (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))))
      rcases hfreq with ⟨u, ⟨hu_dom, hu_ball⟩, hu_bad⟩
      push_neg at hu_bad
      exact ⟨u, hu_dom, by simpa [mem_ball] using hu_ball, by simpa [Real.dist_eq] using hu_bad⟩
    choose u hu_dom hu_dist hu_bad using hex
    have hu_lim : Tendsto u atTop (𝓝 ((y : ℂ) * Complex.I)) := by
      rw [Metric.tendsto_atTop]; intro r hr
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr
      exact ⟨N, fun n hn => (hu_dist n).trans (lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)) hN)⟩
    have hgu_cb : ∀ n, g (u n) ∈ Metric.closedBall (0 : ℂ) (1 - min ε (1 / 2)) := fun n => by
      have hlt := hg_lt1 (u n) (mem_closedBall_zero_iff.mp (hu_dom n).1) (hu_dom n).2
      have hge := hu_bad n
      rw [abs_of_neg (by linarith)] at hge
      rw [mem_closedBall_zero_iff]; linarith [min_le_left ε (1 / 2)]
    obtain ⟨ζ₀, hζ₀_cb, τ, hτ_mono, hζ_lim⟩ := (isCompact_closedBall (0 : ℂ) (1 - min ε (1 / 2))).tendsto_subseq hgu_cb
    have hζ₀_B : ζ₀ ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff]; have := mem_closedBall_zero_iff.mp hζ₀_cb; linarith [lt_min hε (by norm_num : (0 : ℝ) < 1 / 2)]
    have hlim1 : Tendsto (fun k => loc (wMap (u (τ k)))) atTop (𝓝 (ψ ζ₀)) :=
      ((hψ_diff.continuousOn.continuousAt (isOpen_ball.mem_nhds hζ₀_B)).tendsto.comp hζ_lim).congr fun k =>
        hψφ _ (hloc_inter_U _ ⟨hwMap_ball _ (mem_closedBall_zero_iff.mp (hu_dom (τ k)).1), hwMap_in_Δ _ (mem_closedBall_zero_iff.mp (hu_dom (τ k)).1) (hu_dom (τ k)).2⟩)
    have hy_norm : ‖(y : ℂ) * Complex.I‖ ≤ η₀ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]; exact hy
    have hlim2 : Tendsto (fun k => loc (wMap (u (τ k)))) atTop (𝓝 (loc (wMap ((y : ℂ) * Complex.I)))) := by
      have hw_c : ContinuousAt wMap ((y : ℂ) * Complex.I) :=
        (continuousAt_const.mul continuousAt_id).div (continuousAt_const.add continuousAt_id) (hwMap_den _ hy_norm)
      have hloc_c : ContinuousAt loc (wMap ((y : ℂ) * Complex.I)) :=
        hloc_diff.continuousOn.continuousAt (isOpen_ball.mem_nhds (Metric.ball_subset_ball (by dsimp [δ₁]; linarith [min_le_left (δ₀ / 2) (‖v‖ / 2)]) (hwMap_ball _ hy_norm)))
      exact (hloc_c.comp hw_c).tendsto.comp (hu_lim.comp hτ_mono.tendsto_atTop)
    have hmemU : loc (wMap ((y : ℂ) * Complex.I)) ∈ U := (tendsto_nhds_unique hlim1 hlim2) ▸ hψ_bij.mapsTo hζ₀_B
    have hP_in : Q.eval (loc (wMap ((y : ℂ) * Complex.I))) ∈ tangentDisc v 1 := connectedComponentIn_subset (Q.eval ⁻¹' tangentDisc v 1) p₀ hmemU
    rw [hloc_inv _ (Metric.ball_subset_ball (by dsimp [δ₁]; linarith [min_le_left (δ₀ / 2) (‖v‖ / 2)]) (hwMap_ball _ hy_norm))] at hP_in
    exact hwMap_not_Δ_im y hy hP_in
  -- Apply `odd_reflection_holomorphic_extension` to `h(u) = -log ‖g u‖` on `ball 0 η ∩ {Re u > 0}`!
  obtain ⟨η₁, hη₁_pos, hη₁_half⟩ : ∃ η₁ > 0, ∀ u ∈ Metric.closedBall (0 : ℂ) η₀ ∩ {u : ℂ | 0 < u.re},
      ‖u‖ < η₁ → 1 / 2 < ‖g u‖ := by
    have h0 := Metric.tendsto_nhds.mp (hg_bdry 0 (by simp [hη₀_pos.le])) (1 / 2) (by norm_num)
    obtain ⟨η₁, hη₁, hball⟩ := Metric.mem_nhdsWithin_iff.mp (Filter.eventually_iff.mp (by simpa using h0))
    refine ⟨η₁, hη₁, fun u hu hnorm => ?_⟩
    have hdist : |‖g u‖ - 1| < 1 / 2 := by simpa [Real.dist_eq] using hball ⟨by simpa [mem_ball_zero_iff] using hnorm, hu⟩
    linarith [(abs_lt.mp hdist).1]
  set η : ℝ := min (η₀ / 2) (η₁ / 2)
  have hη_pos : 0 < η := lt_min (half_pos hη₀_pos) (half_pos hη₁_pos)
  have hη_lt0 : η < η₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hη₀_pos)
  have hη_lt1 : η < η₁ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hη₁_pos)
  let h : ℂ → ℝ := fun u => if 0 < u.re then -Real.log ‖g u‖ else 0
  have hg_diff_H : DifferentiableOn ℂ g (Metric.ball 0 η ∩ {u : ℂ | 0 < u.re}) := by
    have hw_d : DifferentiableOn ℂ wMap (Metric.ball 0 η ∩ {u : ℂ | 0 < u.re}) :=
      ((differentiableOn_const _).mul differentiableOn_id).div ((differentiableOn_const 1).add differentiableOn_id)
        (fun u hu => hwMap_den u ((mem_ball_zero_iff.mp hu.1).le.trans hη_lt0.le))
    have hloc_d : DifferentiableOn ℂ (loc ∘ wMap) (Metric.ball 0 η ∩ {u : ℂ | 0 < u.re}) :=
      hloc_diff.comp hw_d (fun u hu => Metric.ball_subset_ball (by dsimp [δ₁]; linarith [min_le_left (δ₀ / 2) (‖v‖ / 2)])
        (hwMap_ball u ((mem_ball_zero_iff.mp hu.1).le.trans hη_lt0.le)))
    exact hφ_diff.comp hloc_d (fun u hu => hloc_inter_U _ ⟨hwMap_ball u ((mem_ball_zero_iff.mp hu.1).le.trans hη_lt0.le),
      hwMap_in_Δ u ((mem_ball_zero_iff.mp hu.1).le.trans hη_lt0.le) hu.2⟩)
  have hg_nz_H : ∀ u ∈ Metric.closedBall (0 : ℂ) η, 0 < u.re → 1 / 2 < ‖g u‖ := fun u hu hre =>
    hη₁_half u ⟨Metric.closedBall_subset_closedBall hη_lt0.le hu, hre⟩ (lt_of_le_of_lt (mem_closedBall_zero_iff.mp hu) hη_lt1)
  have hh_harm : InnerProductSpace.HarmonicOnNhd h (Metric.ball 0 η ∩ {u : ℂ | 0 < u.re}) := by
    intro u hu
    have hopen : IsOpen (Metric.ball (0 : ℂ) η ∩ {x : ℂ | 0 < x.re}) := isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)
    have hev : h =ᶠ[𝓝 u] fun x => -Real.log ‖g x‖ :=
      Filter.eventually_of_mem (hopen.mem_nhds hu) (fun x hx => if_pos hx.2)
    have h1 : InnerProductSpace.HarmonicAt (fun x => -Real.log ‖g x‖) u := by
      have hgnz : g u ≠ 0 := norm_pos_iff.mp (by linarith [hg_nz_H u (ball_subset_closedBall hu.1) hu.2])
      exact ((hg_diff_H.analyticAt (hopen.mem_nhds hu)).harmonicAt_log_norm hgnz).neg
    exact (InnerProductSpace.harmonicAt_congr_nhds hev).mpr h1
  have hh_cont : ContinuousOn h (Metric.closedBall 0 η ∩ {u : ℂ | 0 ≤ u.re}) := by
    intro u hu
    rcases eq_or_lt_of_le (show (0 : ℝ) ≤ u.re from hu.2) with hre0 | hre_pos
    · have hu_im : u = ((u.im : ℝ) : ℂ) * Complex.I := by apply Complex.ext <;> simp [← hre0]
      have hy_le : |u.im| ≤ η₀ := (Complex.abs_im_le_norm u).trans ((mem_closedBall_zero_iff.mp hu.1).trans hη_lt0.le)
      have hlim_g := hg_bdry u.im hy_le
      have hlim_log : Tendsto (fun x => -Real.log ‖g x‖) (𝓝[Metric.closedBall (0 : ℂ) η₀ ∩ {x : ℂ | 0 < x.re}] u) (𝓝 0) := by
        rw [hu_im]
        have h1 := ((Real.continuousAt_log one_ne_zero).tendsto.comp hlim_g).neg
        simpa [Function.comp_def, Real.log_one] using h1
      have hhu : h u = 0 := by dsimp [h]; rw [if_neg (by linarith)]
      rw [ContinuousWithinAt, hhu, Metric.tendsto_nhds]
      intro ε hε
      have hev1 := (Metric.tendsto_nhds.mp hlim_log) ε hε
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp hev1
      rw [Filter.Eventually, Metric.mem_nhdsWithin_iff]
      refine ⟨r, hr, fun x ⟨hx_r, hx_dom⟩ => ?_⟩
      by_cases hxre : 0 < x.re
      · have h1 := hball ⟨hx_r, Metric.closedBall_subset_closedBall hη_lt0.le hx_dom.1, hxre⟩
        simpa [h, if_pos hxre] using h1
      · simp [h, if_neg hxre, hε]
    · have hopen_p : IsOpen (Metric.ball (0 : ℂ) η₀ ∩ {x : ℂ | 0 < x.re}) :=
        isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)
      have hu_in : u ∈ Metric.ball (0 : ℂ) η₀ ∩ {x : ℂ | 0 < x.re} :=
        ⟨closedBall_subset_ball hη_lt0 hu.1, hre_pos⟩
      have hg_c : ContinuousAt g u := by
        have hw_c : ContinuousAt wMap u :=
          (continuousAt_const.mul continuousAt_id).div (continuousAt_const.add continuousAt_id)
            (hwMap_den u ((mem_closedBall_zero_iff.mp hu.1).trans hη_lt0.le))
        have hloc_c : ContinuousAt loc (wMap u) :=
          hloc_diff.continuousOn.continuousAt (isOpen_ball.mem_nhds (Metric.ball_subset_ball
            (by dsimp [δ₁]; linarith [min_le_left (δ₀ / 2) (‖v‖ / 2)]) (hwMap_ball u ((mem_closedBall_zero_iff.mp hu.1).trans hη_lt0.le))))
        have hφ_c : ContinuousAt φ (loc (wMap u)) :=
          hφ_diff.continuousOn.continuousAt (hU_open.mem_nhds (hloc_inter_U _ ⟨hwMap_ball u ((mem_closedBall_zero_iff.mp hu.1).trans hη_lt0.le),
            hwMap_in_Δ u ((mem_closedBall_zero_iff.mp hu.1).trans hη_lt0.le) hre_pos⟩))
        exact ContinuousAt.comp (g := φ) (f := fun x => loc (wMap x)) hφ_c (hloc_c.comp hw_c)
      have hgnz : ‖g u‖ ≠ 0 := by linarith [hg_nz_H u hu.1 hre_pos]
      have hlog_c : ContinuousAt (fun x => -Real.log ‖g x‖) u :=
        ContinuousAt.neg (ContinuousAt.comp (g := Real.log) (f := fun x => ‖g x‖) (Real.continuousAt_log hgnz)
          (continuous_norm.continuousAt.comp hg_c))
      have hev : h =ᶠ[𝓝 u] fun x => -Real.log ‖g x‖ :=
        Filter.eventually_of_mem ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hre_pos) (fun x hx => if_pos hx)
      exact (hlog_c.congr hev.symm).continuousWithinAt
  obtain ⟨F_ref, α, hα_pos, hF_diff, hF0, hdF0, hF_re⟩ :=
    odd_reflection_holomorphic_extension hη_pos hh_harm hh_cont
      (fun u hu hre => by
        dsimp [h]; rw [if_pos hre]
        exact neg_pos.mpr (Real.log_neg (by linarith [hg_nz_H u hu hre]) (hg_lt1 u ((mem_closedBall_zero_iff.mp hu).trans hη_lt0.le) hre)))
      (fun y hy => by dsimp [h]; simp)
  -- `g u * exp(F_ref u)` has modulus `1` on `ball 0 η ∩ {Re u > 0}`, hence equals a constant `ζ₀ ∈ 𝕋`!
  have hex_ζ0 : ∃ ζ₀ : ℂ, ‖ζ₀‖ = 1 ∧ ∀ u ∈ Metric.ball (0 : ℂ) η, 0 < u.re → g u = ζ₀ * Complex.exp (-F_ref u) := by
    let H_op : Set ℂ := Metric.ball (0 : ℂ) η ∩ {u : ℂ | 0 < u.re}
    have hH_open : IsOpen H_op := isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)
    have hH_conn : IsPreconnected H_op := ((convex_ball (0 : ℂ) η).inter (convex_halfSpace_re_gt 0)).isPreconnected
    let Mfn : ℂ → ℂ := fun u => g u * Complex.exp (F_ref u)
    have hM_diff : DifferentiableOn ℂ Mfn H_op := hg_diff_H.mul (hF_diff.mono Set.inter_subset_left).cexp
    have hM_norm1 : ∀ u ∈ H_op, ‖Mfn u‖ = 1 := fun u hu => by
      dsimp [Mfn]; rw [norm_mul, Complex.norm_exp, hF_re u hu.1 hu.2]
      dsimp [h]; rw [if_pos (show (0 : ℝ) < u.re from hu.2), Real.exp_neg, Real.exp_log (by linarith [hg_nz_H u (ball_subset_closedBall hu.1) hu.2])]
      exact mul_inv_cancel₀ (by linarith [hg_nz_H u (ball_subset_closedBall hu.1) hu.2])
    set u₀ : ℂ := ((η / 2 : ℝ) : ℂ)
    have hu₀_H : u₀ ∈ H_op := ⟨by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (half_pos hη_pos).le]; exact half_lt_self hη_pos,
      by simp [u₀, half_pos hη_pos]⟩
    have hM_max : IsMaxOn (fun u => ‖Mfn u‖) H_op u₀ := fun u hu => by
      change ‖Mfn u‖ ≤ ‖Mfn u₀‖; rw [hM_norm1 u hu, hM_norm1 u₀ hu₀_H]
    have hM_eq := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hH_conn hH_open hM_diff hu₀_H hM_max
    refine ⟨Mfn u₀, hM_norm1 u₀ hu₀_H, fun u hu hre => ?_⟩
    have h1 := hM_eq ⟨hu, hre⟩
    dsimp [Mfn] at h1
    calc g u = g u * Complex.exp (F_ref u) * Complex.exp (-F_ref u) := by
          rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
      _ = Mfn u₀ * Complex.exp (-F_ref u) := by rw [h1]
  rcases hex_ζ0 with ⟨ζ₀, hζ₀_norm, hg_eq_exp⟩
  have hζ₀_ne : ζ₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hζ₀_norm]; exact one_ne_zero)
  -- Define `ξ(z) := (α / 4) * ((ζ₀ + φ z) / (ζ₀ - φ z))` on `U`!
  -- Wait: check `ζ₀ + φ z` vs `ζ₀ - φ z`!
  -- Near `u = 0`, `φ(loc(wMap u)) = g u = ζ₀ * exp(-F_ref u) = ζ₀ * (1 - α u + O(u²))`!
  -- So `(ζ₀ + g u) / (ζ₀ - g u) = (2 - α u + O(u²)) / (α u + O(u²)) = 2 / (α u) + O(1)`!
  -- Multiply by `α / 4`: `ξ(loc(wMap u)) = 1 / (2 u) + O(1) = (v / wMap u - 1/2) + O(1)`!!
  -- EXACT MATCH!!
  let ξ : ℂ → ℂ := fun z => ((α / 4 : ℝ) : ℂ) * ((ζ₀ + φ z) / (ζ₀ - φ z))
  have hξ_den : ∀ z ∈ U, ζ₀ - φ z ≠ 0 := fun z hz h0 => by
    have h1 : φ z = ζ₀ := (sub_eq_zero.mp h0).symm
    have h2 : ‖φ z‖ < 1 := mem_ball_zero_iff.mp (hφ_bij.mapsTo hz)
    rw [h1, hζ₀_norm] at h2; exact lt_irrefl 1 h2
  have hξ_diff : DifferentiableOn ℂ ξ U :=
    (differentiableOn_const _).mul (((differentiableOn_const ζ₀).add hφ_diff).div ((differentiableOn_const ζ₀).sub hφ_diff) hξ_den)
  have hξ_bij : BijOn ξ U rightHalfPlane := by
    have hα4_pos : 0 < α / 4 := by positivity
    have hα4_ne : ((α / 4 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα4_pos.ne'
    refine ⟨fun z hz => ?_, fun z₁ hz₁ z₂ hz₂ heq => ?_, fun W hW => ?_⟩
    · change 0 < (ξ z).re; dsimp [ξ]
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        cayley_poisson_re_eq hζ₀_norm (hξ_den z hz)]
      have hlt : ‖φ z‖ < 1 := mem_ball_zero_iff.mp (hφ_bij.mapsTo hz)
      have hnum : 0 < 1 - ‖φ z‖ ^ 2 := by nlinarith [norm_nonneg (φ z)]
      have hden : 0 < ‖ζ₀ - φ z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (hξ_den z hz))
      positivity
    · have h1 := mul_left_cancel₀ hα4_ne heq
      have hd1 := hξ_den z₁ hz₁; have hd2 := hξ_den z₂ hz₂
      have hcross : (ζ₀ + φ z₁) * (ζ₀ - φ z₂) = (ζ₀ + φ z₂) * (ζ₀ - φ z₁) :=
        (div_eq_div_iff hd1 hd2).mp h1
      have hφ_eq : φ z₁ = φ z₂ := by
        have : 2 * ζ₀ * (φ z₁ - φ z₂) = 0 := by linear_combination hcross
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (mul_ne_zero two_ne_zero hζ₀_ne))
      exact hφ_bij.injOn hz₁ hz₂ hφ_eq
    · -- Solve `((α / 4) * (ζ₀ + w) / (ζ₀ - w)) = W` → `w = ζ₀ * (W - α/4) / (W + α/4) ∈ 𝔻`!
      set W' : ℂ := W / ((α / 4 : ℝ) : ℂ)
      have hW'_re : 0 < W'.re := by
        dsimp [W']; rw [Complex.div_ofReal_re]; exact div_pos hW hα4_pos
      have hW'_den : W' + 1 ≠ 0 := fun h0 => by
        have := congrArg Complex.re h0; simp at this; linarith
      set w : ℂ := ζ₀ * ((W' - 1) / (W' + 1))
      have hw_B : w ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff]; dsimp [w]; rw [norm_mul, hζ₀_norm, one_mul, norm_div, div_lt_one (norm_pos_iff.mpr hW'_den)]
        have hsq : ‖W' + 1‖ ^ 2 - ‖W' - 1‖ ^ 2 = 4 * W'.re := by
          simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
            Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, add_zero, sub_zero]; ring
        nlinarith [norm_nonneg (W' + 1), norm_nonneg (W' - 1)]
      refine ⟨ψ w, hψ_bij.mapsTo hw_B, ?_⟩
      dsimp [ξ]; rw [hφψ w hw_B]
      have hw_num : ζ₀ + w = 2 * ζ₀ * W' / (W' + 1) := by dsimp [w]; field_simp [hW'_den]; ring
      have hw_den : ζ₀ - w = 2 * ζ₀ / (W' + 1) := by dsimp [w]; field_simp [hW'_den]; ring
      rw [hw_num, hw_den]
      have h2z : 2 * ζ₀ ≠ 0 := mul_ne_zero two_ne_zero hζ₀_ne
      have hW_den : W + ((α / 4 : ℝ) : ℂ) ≠ 0 := fun h0 => by
        have := congrArg Complex.re h0; simp at this; linarith [show 0 < W.re from hW]
      dsimp [W']; field_simp [hα4_ne, hW_den, h2z]
  -- Verify `((v / Q z - 1/2) / ξ z) → 1` as `z → 0` within `U`!
  have hξ_asymp : Tendsto (fun z => (v / Q.eval z - (1 / 2 : ℂ)) / ξ z) (𝓝[U] 0) (𝓝 1) := by
    -- Express via `u(z) := Q z / (2 v - Q z)` (inverse of `wMap`!), which tends to `0` in `ball 0 η ∩ {Re u > 0}` as `z → 0` in `U`!
    let uOf : ℂ → ℂ := fun z => Q.eval z / (2 * v - Q.eval z)
    have huOf_tend : Tendsto uOf (𝓝[U] 0) (𝓝 (0 : ℂ)) := by
      have hc : ContinuousAt uOf 0 :=
        Q.continuous.continuousAt.div ((continuousAt_const.sub Q.continuous.continuousAt))
          (by rw [hQ.2.1, sub_zero]; exact mul_ne_zero two_ne_zero hv_ne)
      have h0 : uOf 0 = 0 := by simp [uOf, hQ.2.1]
      exact (h0 ▸ hc.tendsto).mono_left nhdsWithin_le_nhds
    -- Check `Tendsto (fun u => (1 / (2 u)) / ((α / 4) * ((1 + exp(-F_ref u)) / (1 - exp(-F_ref u))))) (𝓝[≠] 0) (𝓝 1)`!
    have hF_slope : Tendsto (fun u : ℂ => (1 - Complex.exp (-F_ref u)) / u) (𝓝[≠] 0) (𝓝 (α : ℂ)) := by
      have hFd : HasDerivAt F_ref (α : ℂ) 0 := by
        rw [← hdF0]; exact (hF_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hη_pos))).hasDerivAt
      have hexpd : HasDerivAt (fun u => 1 - Complex.exp (-F_ref u)) (α : ℂ) 0 := by
        have h1 := ((Complex.hasDerivAt_exp (-F_ref 0)).comp 0 hFd.neg).const_sub (1 : ℂ)
        simpa [hF0] using h1
      simpa [slope_def_field, hF0, div_eq_inv_mul] using hasDerivAt_iff_tendsto_slope_zero.mp hexpd
    have hrat_lim : Tendsto (fun u : ℂ => ((1 - Complex.exp (-F_ref u)) / u) / ((α / 2 : ℝ) * (1 + Complex.exp (-F_ref u))))
        (𝓝[≠] 0) (𝓝 1) := by
      have hnum := hF_slope
      have hden : Tendsto (fun u : ℂ => (((α / 2 : ℝ) : ℂ) * (1 + Complex.exp (-F_ref u)))) (𝓝[≠] 0) (𝓝 (α : ℂ)) := by
        have hFc : ContinuousAt F_ref 0 := (hF_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hη_pos))).continuousAt
        have h1 : (((α / 2 : ℝ) : ℂ) * (1 + Complex.exp (-F_ref 0))) = (α : ℂ) := by
          simp [hF0]; push_cast; ring
        have hcont : ContinuousAt (fun u : ℂ => (((α / 2 : ℝ) : ℂ) * (1 + Complex.exp (-F_ref u)))) 0 :=
          continuousAt_const.mul (continuousAt_const.add (Complex.continuous_exp.continuousAt.comp hFc.neg))
        exact (h1 ▸ hcont.tendsto).mono_left nhdsWithin_le_nhds
      have hdiv := hnum.div hden (Complex.ofReal_ne_zero.mpr hα_pos.ne')
      rwa [div_self (Complex.ofReal_ne_zero.mpr hα_pos.ne')] at hdiv
    -- Near `z = 0` in `U`, `loc (Q z) = z`, `wMap (uOf z) = Q z`, `uOf z ∈ ball 0 η ∩ {Re > 0}`, and `uOf z ≠ 0`!
    have hQ'_ne0 : Q.derivative.eval 0 ≠ 0 := by rw [hQ.2.2]; exact one_ne_zero
    have hleft := (Q.hasStrictDerivAt 0).eventually_left_inverse hQ'_ne0
    obtain ⟨δQ, hδQ, hQ_left⟩ := Metric.eventually_nhds_iff_ball.mp hleft
    have hloc_c0 : ContinuousAt loc 0 := hloc_diff.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hδ₀))
    have hloc_cQ : ContinuousAt loc (Q.eval 0) := by rwa [hQ.2.1]
    have hQ_c0 : ContinuousAt (fun x => Q.eval x) 0 := Q.continuous.continuousAt
    have hloc_ball : ∀ᶠ z in 𝓝 (0 : ℂ), loc (Q.eval z) ∈ Metric.ball (0 : ℂ) δQ :=
      (ContinuousAt.comp (g := loc) (f := fun x => Q.eval x) hloc_cQ hQ_c0).tendsto.eventually
        (by rw [Function.comp_apply, hQ.2.1, hloc0]; exact Metric.ball_mem_nhds 0 hδQ)
    have hQ_ball : ∀ᶠ z in 𝓝 (0 : ℂ), Q.eval z ∈ Metric.ball (0 : ℂ) δ₀ :=
      Q.continuous.continuousAt.tendsto.eventually (by rw [hQ.2.1]; exact Metric.ball_mem_nhds 0 hδ₀)
    have huOf_in : Tendsto uOf (𝓝[U] 0) (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]; refine ⟨huOf_tend, ?_⟩
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Q.continuous.continuousAt.tendsto.eventually (by rw [hQ.2.1]; exact Metric.ball_mem_nhds 0 hv))] with z hzU hzQv
      have hQz_Δ : Q.eval z ∈ tangentDisc v 1 := connectedComponentIn_subset (Q.eval ⁻¹' tangentDisc v 1) p₀ hzU
      have hQz_ne0 : Q.eval z ≠ 0 := fun h0 => by rw [h0] at hQz_Δ; simp [tangentDisc] at hQz_Δ
      have h2v_ne : 2 * v - Q.eval z ≠ 0 := fun h0 => by
        have h1 : Q.eval z = 2 * v := (sub_eq_zero.mp h0).symm
        have h2 : ‖Q.eval z‖ < ‖v‖ := mem_ball_zero_iff.mp hzQv
        rw [h1, norm_mul, Complex.norm_ofNat] at h2; linarith
      exact div_ne_zero hQz_ne0 h2v_ne
    refine (hrat_lim.comp huOf_in).congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hδQ),
      nhdsWithin_le_nhds hloc_ball,
      nhdsWithin_le_nhds hQ_ball,
      huOf_tend.eventually (Metric.ball_mem_nhds (0 : ℂ) (lt_min hη_pos (by norm_num : (0 : ℝ) < 1 / 2)))] with z hzU hz_δQ hloc_δQ hQ_δ0 hu_small
    have hz_loc : loc (Q.eval z) = z := by
      have e1 := hQ_left z hz_δQ
      have e2 := hQ_left (loc (Q.eval z)) hloc_δQ
      rw [hloc_inv (Q.eval z) hQ_δ0] at e2; exact e2.symm.trans e1
    have hQz_Δ : Q.eval z ∈ tangentDisc v 1 := connectedComponentIn_subset (Q.eval ⁻¹' tangentDisc v 1) p₀ hzU
    have hQz_ne0 : Q.eval z ≠ 0 := fun h0 => by rw [h0] at hQz_Δ; simp [tangentDisc] at hQz_Δ
    have hu_lt_η : uOf z ∈ Metric.ball (0 : ℂ) η := Metric.ball_subset_ball (min_le_left _ _) hu_small
    have h1pu_ne : 1 + uOf z ≠ 0 := by
      have hlt : ‖uOf z‖ < 1 / 2 := mem_ball_zero_iff.mp (Metric.ball_subset_ball (min_le_right _ _) hu_small)
      intro h0; have : uOf z = -1 := eq_neg_of_add_eq_zero_right h0; rw [this, norm_neg, norm_one] at hlt; linarith
    have h2v_ne : 2 * v - Q.eval z ≠ 0 := fun h0 => by
      have h1 : Q.eval z = 2 * v := (sub_eq_zero.mp h0).symm
      rw [h1, hΔ_eq, mem_ball, dist_eq_norm] at hQz_Δ
      have : 2 * v - v = v := by ring
      rw [this] at hQz_Δ; exact lt_irrefl ‖v‖ hQz_Δ
    have hwMap_u : wMap (uOf z) = Q.eval z := by
      dsimp [wMap, uOf]; field_simp [h2v_ne]; ring
    have hu_re_pos : 0 < (uOf z).re := by
      -- `Q z ∈ ball v ‖v‖` ↔ `Re (v / Q z - 1/2) > 0` ↔ `Re(1 / (2 uOf z)) > 0` ↔ `Re(uOf z) > 0`!
      have hu_inv : v / Q.eval z - (1 / 2 : ℂ) = 1 / (2 * uOf z) := by
        dsimp [uOf]; field_simp [hQz_ne0, h2v_ne]
      have hre_vQ : 0 < (v / Q.eval z - (1 / 2 : ℂ)).re := by
        rw [hΔ_eq, mem_ball, dist_eq_norm] at hQz_Δ
        have hsq : ‖Q.eval z - v‖ ^ 2 < ‖v‖ ^ 2 := by nlinarith [norm_nonneg (Q.eval z - v)]
        have hexp : ‖v‖ ^ 2 - ‖Q.eval z - v‖ ^ 2 = 2 * ‖Q.eval z‖ ^ 2 * (v / Q.eval z - (1 / 2 : ℂ)).re := by
          have h1 : (v / Q.eval z - (1 / 2 : ℂ)).re = (v.re * (Q.eval z).re + v.im * (Q.eval z).im) / ‖Q.eval z‖ ^ 2 - 1 / 2 := by
            rw [Complex.sub_re, Complex.div_re, Complex.normSq_eq_norm_sq]; norm_num; ring
          rw [h1]
          have hnsq1 : ‖v‖ ^ 2 = v.re ^ 2 + v.im ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
          have hnsq2 : ‖Q.eval z‖ ^ 2 = (Q.eval z).re ^ 2 + (Q.eval z).im ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
          have hnsq3 : ‖Q.eval z - v‖ ^ 2 = ((Q.eval z).re - v.re) ^ 2 + ((Q.eval z).im - v.im) ^ 2 := by
            rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [Complex.sub_re, Complex.sub_im]; ring
          have hQ2_ne : ‖Q.eval z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_pos_iff.mpr hQz_ne0).ne'
          field_simp [hQ2_ne]; linarith
        have hQ2_pos : 0 < 2 * ‖Q.eval z‖ ^ 2 := by positivity
        nlinarith
      rw [hu_inv, one_div, Complex.inv_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero] at hre_vQ
      have hden_pos : 0 < Complex.normSq (2 * uOf z) :=
        Complex.normSq_pos.mpr (mul_ne_zero two_ne_zero (div_ne_zero hQz_ne0 h2v_ne))
      have := (div_pos_iff_of_pos_right hden_pos).mp hre_vQ
      linarith
    have hφz_eq : φ z = ζ₀ * Complex.exp (-F_ref (uOf z)) := by
      have h1 := hg_eq_exp (uOf z) hu_lt_η hu_re_pos
      dsimp [g] at h1; rwa [hwMap_u, hz_loc] at h1
    have hu_inv : v / Q.eval z - (1 / 2 : ℂ) = 1 / (2 * uOf z) := by
      dsimp [uOf]; field_simp [hQz_ne0, h2v_ne]
    dsimp [ξ]; rw [hu_inv, hφz_eq]
    have h1me : 1 - Complex.exp (-F_ref (uOf z)) ≠ 0 := by
      have hden := hξ_den z hzU
      rw [hφz_eq] at hden
      intro h0; apply hden; rw [show ζ₀ - ζ₀ * Complex.exp (-F_ref (uOf z)) = ζ₀ * (1 - Complex.exp (-F_ref (uOf z))) by ring, h0, mul_zero]
    have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα_pos.ne'
    have hu_ne : uOf z ≠ 0 := div_ne_zero hQz_ne0 h2v_ne
    push_cast
    field_simp [hζ₀_ne, h1me, hα_ne, hu_ne]
    ring
  -- Invoke `cor_2_2_kernel_secant_bound` (`s = 1`)!
  refine ⟨hU_noHoles, ξ, hξ_diff, hξ_bij, hξ_asymp, fun z hz => ?_⟩
  have hcor := cor_2_2_kernel_secant_bound hd hQ hv (by norm_num : (1 / 2 : ℝ) < 1)
    ⟨p₀, hp₀, rfl⟩ ⟨loc, δ₀, hδ₀, hloc_diff, hloc0, hloc_inv, fun t ht0 ht1 ht2 => hloc_in t ht0 ht1 (by linarith)⟩
    hξ_diff hξ_bij (by simpa using hξ_asymp) hz
  simpa using hcor.1

/-- **Green-Function Right-Derivative Formula Along `Ψ_k`:**
    If `W : ℝ → ℂ` maps `(0, ε)` into `{Re > 0}` with `s * W s → 1` as `s ↓ 0`, then for every
    `a ∈ {Re > 0}`:
    `Tendsto (fun s : ℝ => (-Real.log ‖(W s - a) / (W s + star a)‖) / s) (𝓝[>] 0) (𝓝 (2 * a.re))`! -/
lemma tendsto_rhp_green_div_t {W : ℝ → ℂ} {a : ℂ} (ha : 0 < a.re)
    (hW_rhp : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < (W s).re)
    (hW_asymp : Tendsto (fun s : ℝ => (s : ℂ) * W s) (𝓝[>] (0 : ℝ)) (𝓝 1)) :
    Tendsto (fun s : ℝ => (-Real.log ‖(W s - a) / (W s + star a)‖) / s) (𝓝[>] (0 : ℝ)) (𝓝 (2 * a.re)) := by
  -- Set `x s := 1 - ‖(W s - a) / (W s + star a)‖² = 4 * a.re * s * (s * W s).re / ‖s * W s + s * star a‖²`!
  -- Show `x s / s → 4 * a.re`, and since `log(1 - x) / (-x) → 1`, `-log(‖...‖) / s = -(1/2) * (log(1 - x s) / x s) * (x s / s) → 2 * a.re`!
  let x : ℝ → ℝ := fun s => 1 - ‖(W s - a) / (W s + star a)‖ ^ 2
  have hx_div_lim : Tendsto (fun s : ℝ => x s / s) (𝓝[>] (0 : ℝ)) (𝓝 (4 * a.re)) := by
    have hnum : Tendsto (fun s : ℝ => 4 * a.re * ((s : ℂ) * W s).re) (𝓝[>] (0 : ℝ)) (𝓝 (4 * a.re)) := by
      simpa using tendsto_const_nhds.mul ((Complex.continuous_re.tendsto 1).comp hW_asymp)
    have hden : Tendsto (fun s : ℝ => ‖(s : ℂ) * W s + (s : ℂ) * star a‖ ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have h1 : Tendsto (fun s : ℝ => (s : ℂ) * W s + (s : ℂ) * star a) (𝓝[>] (0 : ℝ)) (𝓝 (1 + 0)) :=
        hW_asymp.add (by simpa using ((Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds).mul tendsto_const_nhds)
      rw [add_zero] at h1
      simpa using ((continuous_norm.tendsto 1).comp h1).pow 2
    have hq := hnum.div hden one_ne_zero
    rw [div_one] at hq
    refine hq.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hW_rhp] with s hs hWre
    have hs_pos : 0 < s := Set.mem_Ioi.mp hs
    have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
    have hWpa_ne : W s + star a ≠ 0 := fun h0 => by
      have := congrArg Complex.re h0; simp at this; linarith
    have hdiff_sq : ‖W s + star a‖ ^ 2 - ‖W s - a‖ ^ 2 = 4 * a.re * (W s).re := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
    have hsc_den : ‖(s : ℂ) * W s + (s : ℂ) * star a‖ ^ 2 = s ^ 2 * ‖W s + star a‖ ^ 2 := by
      rw [← mul_add, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le, mul_pow]
    have hsc_re : ((s : ℂ) * W s).re = s * (W s).re := by simp
    dsimp only [x, Pi.div_apply]; simp only [Complex.star_def] at hWpa_ne hdiff_sq hsc_den ⊢
    rw [norm_div, div_pow, hsc_den, hsc_re]
    have hWpa2 : ‖W s + (starRingEnd ℂ) a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hWpa_ne)
    field_simp [hs_pos.ne', hWpa2]
    linear_combination -hdiff_sq
  have hx_zero : Tendsto x (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h1 := hx_div_lim.mul (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0))
    rw [mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact div_mul_cancel₀ _ (Set.mem_Ioi.mp hs).ne'
  have hx_pos : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < x s ∧ x s < 1 := by
    filter_upwards [self_mem_nhdsWithin, hx_div_lim.eventually (Ioi_mem_nhds (by linarith : 0 < 4 * a.re)),
      hx_zero.eventually (Iio_mem_nhds zero_lt_one)] with s hs hxdiv hxlt1
    have hs_pos : 0 < s := Set.mem_Ioi.mp hs
    exact ⟨(div_pos_iff_of_pos_right hs_pos).mp hxdiv, hxlt1⟩
  -- `Real.log (1 - t) / (-t) → 1` as `t → 0` (`t ≠ 0`), via `HasDerivAt (fun t => Real.log (1 - t)) (-1) 0`!
  have hlog_slope : Tendsto (fun t : ℝ => -Real.log (1 - t) / t) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
    have hd : HasDerivAt (fun t : ℝ => -Real.log (1 - t)) 1 0 := by
      have h0 : HasDerivAt (fun t : ℝ => 1 - t) (-1) 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_sub 1
      have hlog1 : HasDerivAt Real.log 1⁻¹ (1 - (0 : ℝ)) := by simpa using Real.hasDerivAt_log one_ne_zero
      have h1 : HasDerivAt (fun t : ℝ => -Real.log (1 - t)) ((-1 : ℝ) * (1⁻¹ * (-1))) 0 :=
        ((hlog1.comp (0 : ℝ) h0).const_mul (-1 : ℝ)).congr_of_eventuallyEq
          (Eventually.of_forall fun t => by simp [Function.comp_def])
      simpa using h1
    simpa [slope_def_field, div_eq_inv_mul, mul_neg] using hasDerivAt_iff_tendsto_slope_zero.mp hd
  have hx_ne0 : Tendsto x (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]; exact ⟨hx_zero, hx_pos.mono fun s hs => hs.1.ne'⟩
  have hprod := ((hlog_slope.comp hx_ne0).mul hx_div_lim).const_mul (1 / 2 : ℝ)
  have hlim_val : (1 / 2 : ℝ) * (1 * (4 * a.re)) = 2 * a.re := by ring
  rw [hlim_val] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hx_pos] with s hs ⟨hxp, hxl⟩
  have hs_pos : 0 < s := Set.mem_Ioi.mp hs
  have hnorm_pos : 0 < ‖(W s - a) / (W s + star a)‖ := by
    have hsq : 0 < ‖(W s - a) / (W s + star a)‖ ^ 2 := by
      dsimp only [x] at hxl; linarith [hxl]
    exact lt_of_le_of_ne (norm_nonneg _) (fun h0 => by rw [← h0] at hsq; norm_num at hsq)
  have h1mx : 1 - x s = ‖(W s - a) / (W s + star a)‖ ^ 2 := by dsimp [x]; ring
  rw [Function.comp_apply, h1mx, Real.log_pow]
  push_cast
  field_simp [hxp.ne', hs_pos.ne']

/-! ### Part 2: Sublevel Blaschke Hyperbolic-Derivative Lower Bound on `u_d` -/

/-- **Blaschke Hyperbolic-Derivative Lower Bound on `u(z) = ∑_{c ∈ K} G_U(z, c)` (line 666):**
    Given a normalized polynomial `P_poly` (`deg = d ≥ 2`), `A` (`‖A‖ = 1`), `0 < δ < r < 1`,
    domains `V := connectedComponentIn {|P_poly - A| < δ} y₀ ⊆ U`, a biholomorphism
    `ξ_U : U ≃ rightHalfPlane`, and a Riemann map `φ_V : V ≃ 𝔻` (`ψ_V : 𝔻 ≃ V`, `ψ_V 0 = y₀`):
    for every `Y ∈ V` with `P_poly'(Y) ≠ 0`, setting `K := (criticalCopies P_poly).filter (· ∈ V)`
    and `u(z) := (K.map (fun c => -Real.log ‖(ξ_U z - ξ_U c) / (ξ_U z + star (ξ_U c))‖)).sum`:
    `-Real.log ((1 - ‖φ_V Y‖ ^ 2) * ‖P_poly.derivative.eval Y‖ / (δ * ‖deriv φ_V Y‖ * (1 - ‖(P_poly.eval Y - A) / δ‖ ^ 2))) ≤ u Y`! -/
theorem blaschke_hyperbolic_deriv_le_green_sum
    {d : ℕ} (hd : 2 ≤ d) {P_poly : ℂ[X]} (hP : IsNormalized d P_poly)
    {A y₀ : ℂ} {δ : ℝ} (hδ : 0 < δ) (hy₀ : ‖P_poly.eval y₀ - A‖ < δ)
    {U : Set ℂ} (hV_sub_U : connectedComponentIn (P_poly.eval ⁻¹' Metric.ball A δ) y₀ ⊆ U)
    {ξ_U : ℂ → ℂ} (hξU_diff : DifferentiableOn ℂ ξ_U U) (hξU_inj : InjOn ξ_U U)
    (hξU_rhp : ∀ z ∈ U, 0 < (ξ_U z).re)
    {φ_V ψ_V : ℂ → ℂ}
    (hφV_diff : DifferentiableOn ℂ φ_V (connectedComponentIn (P_poly.eval ⁻¹' Metric.ball A δ) y₀))
    (hψV_diff : DifferentiableOn ℂ ψ_V (Metric.ball 0 1))
    (hφV_bij : BijOn φ_V (connectedComponentIn (P_poly.eval ⁻¹' Metric.ball A δ) y₀) (Metric.ball 0 1))
    (hψV_bij : BijOn ψ_V (Metric.ball 0 1) (connectedComponentIn (P_poly.eval ⁻¹' Metric.ball A δ) y₀))
    (hψφ : ∀ z ∈ connectedComponentIn (P_poly.eval ⁻¹' Metric.ball A δ) y₀, ψ_V (φ_V z) = z)
    (hφψ : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, φ_V (ψ_V ζ) = ζ)
    {Y : ℂ} (hY : Y ∈ connectedComponentIn (P_poly.eval ⁻¹' Metric.ball A δ) y₀)
    (hY_reg : P_poly.derivative.eval Y ≠ 0) :
    let V := connectedComponentIn (P_poly.eval ⁻¹' Metric.ball A δ) y₀
    let K := (criticalCopies P_poly).filter (fun c => c ∈ V)
    let u : ℂ → ℝ := fun z => (K.map (fun c => -Real.log ‖(ξ_U z - ξ_U c) / (ξ_U z + star (ξ_U c))‖)).sum
    let β : ℝ := (1 - ‖φ_V Y‖ ^ 2) * ‖P_poly.derivative.eval Y‖ /
      (δ * ‖deriv φ_V Y‖ * (1 - ‖(P_poly.eval Y - A) / (δ : ℂ)‖ ^ 2))
    (-Real.log β) ≤ u Y := by
  intro V K u β
  have hV_open : IsOpen V := (isOpen_ball.preimage P_poly.continuous).connectedComponentIn
  let μ : ℂ → ℂ := fun w => (w - A) / (δ : ℂ)
  let μ_inv : ℂ → ℂ := fun w => A + (δ : ℂ) * w
  have hδ_ne : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
  have hμ_bij : BijOn μ (Metric.ball A δ) (Metric.ball 0 1) := by
    refine ⟨fun w hw => ?_, fun w₁ _ w₂ _ heq => sub_left_inj.mp ((div_left_inj' hδ_ne).mp heq), fun ζ hζ => ?_⟩
    · rw [mem_ball_zero_iff]; dsimp [μ]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hδ.le, div_lt_one hδ]
      simpa [mem_ball, dist_eq_norm] using hw
    · refine ⟨μ_inv ζ, ?_, by dsimp [μ, μ_inv]; rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hδ_ne]⟩
      rw [mem_ball, dist_eq_norm]; dsimp [μ_inv]
      rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le]
      have := mem_ball_zero_iff.mp hζ; nlinarith
  let hB : ℂ → ℂ := fun ζ => μ (P_poly.eval (ψ_V ζ))
  have hhB_diff : DifferentiableOn ℂ hB (Metric.ball 0 1) :=
    (((P_poly.differentiable.differentiableOn.comp hψV_diff (mapsTo_univ _ _)).sub (differentiableOn_const A)).div_const _)
  have hhB_maps : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, ‖hB ζ‖ < 1 := fun ζ hζ =>
    mem_ball_zero_iff.mp (hμ_bij.mapsTo (connectedComponentIn_subset (P_poly.eval ⁻¹' Metric.ball A δ) y₀ (hψV_bij.mapsTo hζ)))
  have hhB_prop : ∀ ε > 0, ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ ζ ∈ Metric.ball (0 : ℂ) 1, r ≤ ‖ζ‖ → 1 - ε < ‖hB ζ‖ :=
    proper_of_component_riemann_map hd hP isOpen_ball isBounded_ball (by simpa [mem_ball, dist_eq_norm] using hy₀)
      hφV_diff hψV_bij hφψ hμ_bij (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
      (fun ζ hζ => by
        rw [mem_ball, dist_eq_norm]; dsimp [μ_inv]
        rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le]
        have := mem_ball_zero_iff.mp hζ; nlinarith)
      (fun w _ => by dsimp [μ, μ_inv]; rw [mul_div_cancel₀ _ hδ_ne, add_sub_cancel])
  obtain ⟨mB, lam, aB, hlam, haB, hhB_eq⟩ := proper_holomorphic_disk_is_blaschke hhB_diff hhB_maps hhB_prop
  -- `mB ≥ 1` since `hB` is nonconstant (otherwise `P_poly` is constant on open `V`, contradicting `deg P = d ≥ 2`)!
  have hmB_pos : 0 < mB := by
    by_contra hm0; have hm : mB = 0 := by omega
    subst hm
    have hconst : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, hB ζ = lam := fun ζ hζ => by simpa using hhB_eq ζ hζ
    have hnorm1 := hhB_maps 0 (mem_ball_self zero_lt_one)
    rw [hconst 0 (mem_ball_self zero_lt_one), hlam] at hnorm1; exact lt_irrefl 1 hnorm1
  have hS_ne : (Finset.univ : Finset (Fin mB)).Nonempty := ⟨⟨0, hmB_pos⟩, Finset.mem_univ _⟩
  -- Factor `B'(ζ) = C(ζ) * q(ζ)` via `blaschke_critical_factorization`!
  obtain ⟨mC, uC, qC, huC, hqC_diff, hqC_nz, hB'_fac, _⟩ :=
    blaschke_critical_factorization (Finset.univ : Finset (Fin mB)) hS_ne lam hlam aB (fun j _ => haB j)
  -- Identify `K` with `(List.ofFn (ψ_V ∘ uC) : Multiset ℂ)` via `analyticOrderAt_blaschke_crit_fac` and `analyticOrderAt_poly_comp_bihol`!
  have hP'_ne : P_poly.derivative ≠ 0 := fun h0 => by
    have := congrArg (fun q : ℂ[X] => q.eval 0) h0; simp [hP.2.2] at this
  have hK_eq : ((List.ofFn (fun j : Fin mC => ψ_V (uC j)) : List ℂ) : Multiset ℂ) = K := by
    ext c
    by_cases hcV : c ∈ V
    · set ζ : ℂ := φ_V c
      have hζB : ζ ∈ Metric.ball (0 : ℂ) 1 := hφV_bij.mapsTo hcV
      have hψζ : ψ_V ζ = c := hψφ c hcV
      -- Count on LHS = `#{j | uC j = ζ}` = `analyticOrderAt (deriv B) ζ`!
      have hlhs : Multiset.count c ((List.ofFn (fun j : Fin mC => ψ_V (uC j)) : List ℂ) : Multiset ℂ) =
          Multiset.count ζ ((List.ofFn uC : List ℂ) : Multiset ℂ) := by
        rw [multiset_count_ofFn, multiset_count_ofFn]
        congr 1; ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => by rw [← hφψ (uC j) (mem_ball_zero_iff.mpr (huC j)), h], fun h => by rw [h, hψζ]⟩
      rw [hlhs]
      have hord_B : analyticOrderAt (deriv (fun w => lam * ∏ k : Fin mB, (w - aB k) / (1 - star (aB k) * w))) ζ =
          ((((List.ofFn uC : List ℂ) : Multiset ℂ).count ζ : ℕ) : ℕ∞) := by
        rw [analyticOrderAt_congr (Filter.eventually_of_mem (isOpen_ball.mem_nhds hζB) hB'_fac)]
        exact analyticOrderAt_blaschke_crit_fac huC hqC_diff hqC_nz hζB
      -- `deriv B = deriv hB = (1 / δ) * (P_poly' ∘ ψ_V) * deriv ψ_V` near `ζ`!
      have hB_eq_hB : (fun w => lam * ∏ k : Fin mB, (w - aB k) / (1 - star (aB k) * w)) =ᶠ[𝓝 ζ] hB :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hζB) (fun w hw => (hhB_eq w hw).symm)
      have hderiv_eq : deriv (fun w => lam * ∏ k : Fin mB, (w - aB k) / (1 - star (aB k) * w)) =ᶠ[𝓝 ζ]
          fun w => (P_poly.derivative.eval (ψ_V w)) * (deriv ψ_V w / (δ : ℂ)) := by
        filter_upwards [isOpen_ball.mem_nhds hζB] with w hw
        have hevBw : (fun x => lam * ∏ k : Fin mB, (x - aB k) / (1 - star (aB k) * x)) =ᶠ[𝓝 w] hB :=
          Filter.eventually_of_mem (isOpen_ball.mem_nhds hw) (fun x hx => by simpa [mobiusDisk] using (hhB_eq x hx).symm)
        have h1 : deriv (fun x => lam * ∏ k : Fin mB, (x - aB k) / (1 - star (aB k) * x)) w = deriv hB w := hevBw.deriv_eq
        have h2 : HasDerivAt hB (P_poly.derivative.eval (ψ_V w) * deriv ψ_V w / (δ : ℂ)) w :=
          ((((P_poly.hasDerivAt (ψ_V w)).comp w ((hψV_diff.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt)).sub_const A).div_const (δ : ℂ))
        rw [h1, h2.deriv]; ring
      have hdψ_nz : deriv ψ_V ζ ≠ 0 := deriv_ne_zero_of_injOn isOpen_ball hψV_diff hψV_bij.injOn ζ hζB
      have hord_eq : analyticOrderAt (deriv (fun w => lam * ∏ k : Fin mB, (w - aB k) / (1 - star (aB k) * w))) ζ =
          analyticOrderAt (fun w => P_poly.derivative.eval (ψ_V w)) ζ := by
        rw [analyticOrderAt_congr hderiv_eq]
        have hf1 : AnalyticAt ℂ (fun w => P_poly.derivative.eval (ψ_V w)) ζ :=
          (P_poly.derivative.differentiable.analyticAt _).comp (hψV_diff.analyticAt (isOpen_ball.mem_nhds hζB))
        have hf2 : AnalyticAt ℂ (fun w => deriv ψ_V w / (δ : ℂ)) ζ :=
          ((hψV_diff.analyticOnNhd isOpen_ball).deriv ζ hζB).div analyticAt_const hδ_ne
        have hmul := analyticOrderAt_mul hf1 hf2
        have hord2 : analyticOrderAt (fun w => deriv ψ_V w / (δ : ℂ)) ζ = 0 :=
          hf2.analyticOrderAt_eq_zero.mpr (div_ne_zero hdψ_nz hδ_ne)
        rw [hord2, add_zero] at hmul
        exact hmul
      have hord_poly := analyticOrderAt_poly_comp_bihol hP'_ne (hψV_diff.analyticAt (isOpen_ball.mem_nhds hζB)) hdψ_nz
      rw [hψζ] at hord_poly
      have hnat_eq : Multiset.count ζ ((List.ofFn uC : List ℂ) : Multiset ℂ) = P_poly.derivative.rootMultiplicity c := by
        have h1 : ((Multiset.count ζ ((List.ofFn uC : List ℂ) : Multiset ℂ) : ℕ) : ENat) =
            ((P_poly.derivative.rootMultiplicity c : ℕ) : ENat) := by
          rw [← hord_B, hord_eq, hord_poly, Polynomial.count_roots]
        exact_mod_cast h1
      dsimp [K, criticalCopies]
      rw [Multiset.count_filter_of_pos hcV, Polynomial.count_roots, hnat_eq]
    · dsimp [K]; rw [Multiset.count_filter_of_neg hcV]
      rw [Multiset.count_eq_zero]
      intro hmem
      rcases List.mem_ofFn.mp (Multiset.mem_coe.mp hmem) with ⟨j, rfl⟩
      exact hcV (hψV_bij.mapsTo (mem_ball_zero_iff.mpr (huC j)))
  -- Apply `lemma_2_3_blaschke_hyperbolic_deriv` at `ζY := φ_V Y`!
  set ζY : ℂ := φ_V Y
  have hζY_B : ζY ∈ Metric.ball (0 : ℂ) 1 := hφV_bij.mapsTo hY
  have hblaschke := lemma_2_3_blaschke_hyperbolic_deriv (Finset.univ : Finset (Fin mB)) hS_ne lam hlam aB (fun j _ => haB j)
    (Finset.univ : Finset (Fin mC)) 1 (by simp) uC (fun j _ => huC j) qC hqC_diff hqC_nz
    (fun z hz => by simpa using hB'_fac z hz) ζY hζY_B
  -- Relate the RHS of `hblaschke` to `β`!
  have hB_ζY : (lam * ∏ k : Fin mB, (ζY - aB k) / (1 - star (aB k) * ζY)) = (P_poly.eval Y - A) / (δ : ℂ) := by
    have h := hhB_eq ζY hζY_B
    dsimp [hB, μ, mobiusDisk, ζY] at h
    rw [hψφ Y hY] at h; exact h.symm
  have hdB_ζY : ‖deriv (fun w => lam * ∏ k : Fin mB, (w - aB k) / (1 - star (aB k) * w)) ζY‖ =
      ‖P_poly.derivative.eval Y‖ / (δ * ‖deriv φ_V Y‖) := by
    have hevB : (fun w => lam * ∏ k : Fin mB, (w - aB k) / (1 - star (aB k) * w)) =ᶠ[𝓝 ζY] hB :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hζY_B) (fun w hw => by simpa [mobiusDisk] using (hhB_eq w hw).symm)
    have h1 : deriv (fun w => lam * ∏ k : Fin mB, (w - aB k) / (1 - star (aB k) * w)) ζY = deriv hB ζY := hevB.deriv_eq
    have h2 : HasDerivAt hB (P_poly.derivative.eval Y * deriv ψ_V ζY / (δ : ℂ)) ζY := by
      have := ((((P_poly.hasDerivAt (ψ_V ζY)).comp ζY ((hψV_diff.differentiableAt (isOpen_ball.mem_nhds hζY_B)).hasDerivAt)).sub_const A).div_const (δ : ℂ))
      rwa [hψφ Y hY] at this
    have hchain : deriv φ_V Y * deriv ψ_V ζY = 1 := by
      have hφd := (hφV_diff.differentiableAt (hV_open.mem_nhds hY)).hasDerivAt
      have hψd := (hψV_diff.differentiableAt (isOpen_ball.mem_nhds hζY_B)).hasDerivAt
      have hcomp := (hψφ Y hY ▸ hφd).comp ζY hψd
      have hev : (fun w => φ_V (ψ_V w)) =ᶠ[𝓝 ζY] id := Filter.eventually_of_mem (isOpen_ball.mem_nhds hζY_B) hφψ
      simpa [Function.comp_def, hψφ Y hY] using (hcomp.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_id ζY)
    have hdψ_norm : ‖deriv ψ_V ζY‖ = ‖deriv φ_V Y‖⁻¹ := by
      have := congrArg norm hchain; rw [norm_mul, norm_one] at this; exact eq_inv_of_mul_eq_one_right this
    rw [h1, h2.deriv, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le, hdψ_norm]
    ring
  have hrhs_eq_β : (1 - ‖ζY‖ ^ 2) * ‖deriv (fun w => lam * ∏ k : Fin mB, (w - aB k) / (1 - star (aB k) * w)) ζY‖ /
      (1 - ‖lam * ∏ k : Fin mB, (ζY - aB k) / (1 - star (aB k) * ζY)‖ ^ 2) = β := by
    rw [hB_ζY, hdB_ζY]; dsimp [β, ζY]; rw [← mul_div_assoc, div_div]
  rw [hrhs_eq_β] at hblaschke
  -- Since `|C(ζY)| ≤ 1`, `|C(ζY)| ≤ 2 |C(ζY)| / (1 + |C(ζY)|²) ≤ β`!
  set Cval : ℝ := ‖(1 : ℂ) * ∏ j : Fin mC, (ζY - uC j) / (1 - star (uC j) * ζY)‖
  have hCval_eq : Cval = ∏ j : Fin mC, ‖(ζY - uC j) / (1 - star (uC j) * ζY)‖ := by
    dsimp [Cval]; rw [one_mul, norm_prod]
  have hC_le1 : Cval ≤ 1 := by
    rw [hCval_eq]
    refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
    have h1 := mem_ball_zero_iff.mp hζY_B
    have h2 := huC j
    have hden_pos : 0 < ‖1 - star (uC j) * ζY‖ := norm_pos_iff.mpr fun h0 => by
      have heq : star (uC j) * ζY = 1 := (sub_eq_zero.mp h0).symm
      have hn := congrArg norm heq; rw [norm_mul, norm_star, norm_one] at hn; nlinarith [norm_nonneg (uC j), norm_nonneg ζY]
    rw [norm_div, div_le_one hden_pos]
    have hsq : ‖1 - star (uC j) * ζY‖ ^ 2 - ‖ζY - uC j‖ ^ 2 = (1 - ‖uC j‖ ^ 2) * (1 - ‖ζY‖ ^ 2) := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
        Complex.one_re, Complex.one_im]; ring
    have hnn : 0 ≤ (1 - ‖uC j‖ ^ 2) * (1 - ‖ζY‖ ^ 2) :=
      mul_nonneg (by nlinarith [norm_nonneg (uC j)]) (by nlinarith [norm_nonneg ζY])
    nlinarith [norm_nonneg (1 - star (uC j) * ζY), norm_nonneg (ζY - uC j)]
  have hC_le_β : Cval ≤ β := by
    have h1 : Cval ≤ 2 * Cval / (1 + Cval ^ 2) := by
      rw [le_div_iff₀ (by positivity : 0 < 1 + Cval ^ 2)]
      nlinarith [norm_nonneg ((1 : ℂ) * ∏ j : Fin mC, (ζY - uC j) / (1 - star (uC j) * ζY))]
    exact h1.trans hblaschke
  have hC_pos : 0 < Cval := by
    rw [hCval_eq]; refine Finset.prod_pos fun j _ => norm_pos_iff.mpr (div_ne_zero ?_ ?_)
    · intro h0
      have heq : ζY = uC j := sub_eq_zero.mp h0
      have hc_mem : ψ_V (uC j) ∈ K := by rw [← hK_eq]; exact Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨j, rfl⟩)
      have hc_crit : P_poly.derivative.eval (ψ_V (uC j)) = 0 :=
        (Polynomial.mem_roots hP'_ne).mp (Multiset.mem_filter.mp hc_mem).1
      rw [← heq, hψφ Y hY] at hc_crit; exact hY_reg hc_crit
    · intro h0
      have heq : star (uC j) * ζY = 1 := (sub_eq_zero.mp h0).symm
      have hn := congrArg norm heq; rw [norm_mul, norm_star, norm_one] at hn
      nlinarith [norm_nonneg (uC j), norm_nonneg ζY, huC j, mem_ball_zero_iff.mp hζY_B]
  -- Domain monotonicity via `schwarz_pick_rhp`: for each `j : Fin mC`,
  -- `‖(ξ_U Y - ξ_U (ψ_V (uC j))) / (ξ_U Y + star (ξ_U (ψ_V (uC j))))‖ ≤ ‖(ζY - uC j) / (1 - star (uC j) * ζY)‖`!
  have hsp_j : ∀ j : Fin mC,
      -Real.log ‖(ζY - uC j) / (1 - star (uC j) * ζY)‖ ≤
      -Real.log ‖(ξ_U Y - ξ_U (ψ_V (uC j))) / (ξ_U Y + star (ξ_U (ψ_V (uC j))))‖ := by
    intro j
    -- Map `rightHalfPlane → ball 0 1` by Cayley `C_inv w = (w - 1) / (w + 1)`?
    -- Even easier: `f_j(ζ) := ξ_U (ψ_V ((ζ + uC j) / (1 + star (uC j) * ζ)))`? No, just use `schwarz_pick_rhp`
    -- on `G(w) := ξ_U (ψ_V ((w - 1) / (w + 1)))` from `rightHalfPlane → rightHalfPlane`!
    let cay : ℂ → ℂ := fun w => (w - 1) / (w + 1)
    have hcay_den : ∀ w ∈ rightHalfPlane, w + 1 ≠ 0 := fun w hw h0 => by
      have := congrArg Complex.re h0; simp at this; linarith [show 0 < w.re from hw]
    have hcay_maps : MapsTo cay rightHalfPlane (Metric.ball 0 1) := fun w hw => by
      rw [mem_ball_zero_iff]; dsimp [cay]; rw [norm_div, div_lt_one (norm_pos_iff.mpr (hcay_den w hw))]
      have hsq : ‖w + 1‖ ^ 2 - ‖w - 1‖ ^ 2 = 4 * w.re := by
        simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
          Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, add_zero, sub_zero]; ring
      nlinarith [norm_nonneg (w + 1), norm_nonneg (w - 1), show 0 < w.re from hw]
    have hcay_diff : DifferentiableOn ℂ cay rightHalfPlane :=
      (differentiableOn_id.sub (differentiableOn_const 1)).div (differentiableOn_id.add (differentiableOn_const 1)) hcay_den
    let G : ℂ → ℂ := fun w => ξ_U (ψ_V (cay w))
    have hG_diff : DifferentiableOn ℂ G rightHalfPlane :=
      hξU_diff.comp (hψV_diff.comp hcay_diff hcay_maps) (fun w hw => hV_sub_U (hψV_bij.mapsTo (hcay_maps hw)))
    have hG_rhp : ∀ w ∈ rightHalfPlane, 0 < (G w).re := fun w hw =>
      hξU_rhp _ (hV_sub_U (hψV_bij.mapsTo (hcay_maps hw)))
    set w₁ : ℂ := (1 + ζY) / (1 - ζY)
    set w₂ : ℂ := (1 + uC j) / (1 - uC j)
    have h1m1 : 1 - ζY ≠ 0 := fun h0 => by have h1 : ζY = 1 := (sub_eq_zero.mp h0).symm; have h2 := mem_ball_zero_iff.mp hζY_B; rw [h1, norm_one] at h2; exact lt_irrefl 1 h2
    have h1m2 : 1 - uC j ≠ 0 := fun h0 => by have h1 : uC j = 1 := (sub_eq_zero.mp h0).symm; have h2 := huC j; rw [h1, norm_one] at h2; exact lt_irrefl 1 h2
    have hw₁_rhp : w₁ ∈ rightHalfPlane := by
      change 0 < w₁.re; dsimp [w₁]; rw [cayley_poisson_re_eq (by simp : ‖(1 : ℂ)‖ = 1) h1m1]
      have : ‖ζY‖ < 1 := mem_ball_zero_iff.mp hζY_B; have : 0 < 1 - ‖ζY‖ ^ 2 := by nlinarith [norm_nonneg ζY]
      positivity
    have hw₂_rhp : w₂ ∈ rightHalfPlane := by
      change 0 < w₂.re; dsimp [w₂]; rw [cayley_poisson_re_eq (by simp : ‖(1 : ℂ)‖ = 1) h1m2]
      have : ‖uC j‖ < 1 := huC j; have : 0 < 1 - ‖uC j‖ ^ 2 := by nlinarith [norm_nonneg (uC j)]
      positivity
    have hcay1 : cay w₁ = ζY := by dsimp [cay, w₁]; field_simp [h1m1, hcay_den w₁ hw₁_rhp]; ring
    have hcay2 : cay w₂ = uC j := by dsimp [cay, w₂]; field_simp [h1m2, hcay_den w₂ hw₂_rhp]; ring
    have hsp := schwarz_pick_rhp hG_diff hG_rhp hw₁_rhp hw₂_rhp
    have hG1 : G w₁ = ξ_U Y := by dsimp [G]; rw [hcay1, hψφ Y hY]
    have hG2 : G w₂ = ξ_U (ψ_V (uC j)) := by dsimp [G]; rw [hcay2]
    rw [hG1, hG2] at hsp
    have hrhs_eq : ‖(w₁ - w₂) / (w₁ + star w₂)‖ = ‖(ζY - uC j) / (1 - star (uC j) * ζY)‖ := by
      have hstar2 : star w₂ = (1 + star (uC j)) / (1 - star (uC j)) := by simp [w₂]
      have h1ms2 : 1 - star (uC j) ≠ 0 := by intro h0; apply h1m2; have := congrArg star h0; simpa using this
      have hden_s : 1 - star (uC j) * ζY ≠ 0 := fun h0 => by
        have := congrArg norm (sub_eq_zero.mp h0).symm; rw [norm_mul, norm_star, norm_one] at this
        nlinarith [norm_nonneg (uC j), norm_nonneg ζY, huC j, mem_ball_zero_iff.mp hζY_B]
      have hden_w : w₁ + star w₂ ≠ 0 := fun h0 => by
        have := congrArg Complex.re h0; simp at this; linarith [show 0 < w₁.re from hw₁_rhp, show 0 < w₂.re from hw₂_rhp]
      have halg : (w₁ - w₂) / (w₁ + star w₂) = ((1 - star (uC j)) / (1 - uC j)) * ((ζY - uC j) / (1 - star (uC j) * ζY)) := by
        rw [hstar2] at hden_w ⊢; dsimp [w₁, w₂] at hden_w ⊢
        simp only [Complex.star_def] at h1ms2 hden_s hden_w ⊢
        field_simp [h1m1, h1m2, h1ms2, hden_s, hden_w]
        rw [div_eq_div_iff]
        · ring
        · intro h0; apply hden_s; linear_combination h0 / 2
        · intro h0; apply hden_s; linear_combination h0
      rw [halg, norm_mul, norm_div]
      have hnorm_conj : ‖1 - star (uC j)‖ = ‖1 - uC j‖ := by
        have : 1 - star (uC j) = star (1 - uC j) := by simp
        rw [this, norm_star]
      rw [hnorm_conj, div_self (norm_ne_zero_iff.mpr h1m2), one_mul]
    rw [hrhs_eq] at hsp
    have hpos_l : 0 < ‖(ξ_U Y - ξ_U (ψ_V (uC j))) / (ξ_U Y + star (ξ_U (ψ_V (uC j))))‖ := by
      refine norm_pos_iff.mpr (div_ne_zero (sub_ne_zero.mpr fun h0 => ?_) fun h0 => ?_)
      · have hYc : Y = ψ_V (uC j) :=
          hξU_inj (hV_sub_U hY) (hV_sub_U (hψV_bij.mapsTo (mem_ball_zero_iff.mpr (huC j)))) h0
        have hc_mem : ψ_V (uC j) ∈ K := by rw [← hK_eq]; exact Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨j, rfl⟩)
        have hc_crit : P_poly.derivative.eval (ψ_V (uC j)) = 0 :=
          (Polynomial.mem_roots hP'_ne).mp (Multiset.mem_filter.mp hc_mem).1
        rw [← hYc] at hc_crit; exact hY_reg hc_crit
      · have := congrArg Complex.re h0; simp at this
        linarith [hξU_rhp Y (hV_sub_U hY), hξU_rhp _ (hV_sub_U (hψV_bij.mapsTo (mem_ball_zero_iff.mpr (huC j))))]
    exact neg_le_neg (Real.log_le_log hpos_l hsp)
  have hlog_C : -Real.log β ≤ -Real.log Cval := neg_le_neg (Real.log_le_log hC_pos hC_le_β)
  have hlog_prod : -Real.log Cval = ∑ j : Fin mC, -Real.log ‖(ζY - uC j) / (1 - star (uC j) * ζY)‖ := by
    rw [hCval_eq, Real.log_prod (fun j _ => by
      refine norm_ne_zero_iff.mpr (div_ne_zero (sub_ne_zero.mpr fun h0 => ?_) fun h0 => ?_)
      · have hc_mem : ψ_V (uC j) ∈ K := by rw [← hK_eq]; exact Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨j, rfl⟩)
        have hc_crit : P_poly.derivative.eval (ψ_V (uC j)) = 0 := (Polynomial.mem_roots hP'_ne).mp (Multiset.mem_filter.mp hc_mem).1
        rw [← h0, hψφ Y hY] at hc_crit; exact hY_reg hc_crit
      · have := congrArg norm (sub_eq_zero.mp h0).symm; rw [norm_mul, norm_star, norm_one] at this
        nlinarith [norm_nonneg (uC j), norm_nonneg ζY, huC j, mem_ball_zero_iff.mp hζY_B])]
    rw [← Finset.sum_neg_distrib]
  have hu_eq : u Y = ∑ j : Fin mC, -Real.log ‖(ξ_U Y - ξ_U (ψ_V (uC j))) / (ξ_U Y + star (ξ_U (ψ_V (uC j))))‖ := by
    dsimp [u]; rw [← hK_eq, Multiset.map_coe, Multiset.sum_coe, List.map_ofFn, List.sum_ofFn]
    rfl
  rw [hu_eq]
  exact hlog_C.trans (hlog_prod.le.trans (Finset.sum_le_sum fun j _ => hsp_j j))

/-! ### Part 3: Elementary Contraction, Montel Normal Family & Tract Tangent-Disc Transfer -/

/-- Self-contained `(1/2)`-contraction fixed-point theorem on a complex closed ball `closedBall y δ`. -/
lemma closedBall_contraction_unique {y : ℂ} {δ : ℝ} (hδ : 0 < δ) {T : ℂ → ℂ}
    (hlip : ∀ z₁ ∈ Metric.closedBall y δ, ∀ z₂ ∈ Metric.closedBall y δ,
      ‖T z₁ - T z₂‖ ≤ (1 / 2 : ℝ) * ‖z₁ - z₂‖)
    (hy : ‖T y - y‖ ≤ δ / 2) :
    ∃ z ∈ Metric.closedBall y δ, T z = z ∧ ‖z - y‖ ≤ 2 * ‖T y - y‖ ∧
      ∀ z' ∈ Metric.closedBall y δ, T z' = z' → z' = z := by
  let x : ℕ → ℂ := fun n => T^[n] y
  have hx_ind : ∀ n : ℕ, x n ∈ Metric.closedBall y δ ∧
      ‖x (n + 1) - x n‖ ≤ ‖T y - y‖ * (1 / 2 : ℝ) ^ n ∧
      ‖x n - y‖ ≤ 2 * (1 - (1 / 2 : ℝ) ^ n) * ‖T y - y‖ := by
    intro n
    induction n with
    | zero =>
      refine ⟨mem_closedBall_self hδ.le, by simp [x], by simp [x]⟩
    | succ n ih =>
      rcases ih with ⟨hmem, hstep, hdist⟩
      have hdist_next : ‖x (n + 1) - y‖ ≤ 2 * (1 - (1 / 2 : ℝ) ^ (n + 1)) * ‖T y - y‖ := by
        have htri : ‖x (n + 1) - y‖ ≤ ‖x (n + 1) - x n‖ + ‖x n - y‖ := by
          calc ‖x (n + 1) - y‖ = ‖(x (n + 1) - x n) + (x n - y)‖ := by ring_nf
            _ ≤ _ := norm_add_le _ _
        have halg : ‖T y - y‖ * (1 / 2 : ℝ) ^ n + 2 * (1 - (1 / 2 : ℝ) ^ n) * ‖T y - y‖ =
            2 * (1 - (1 / 2 : ℝ) ^ (n + 1)) * ‖T y - y‖ := by rw [pow_succ]; ring
        linarith
      have hmem_next : x (n + 1) ∈ Metric.closedBall y δ := by
        rw [mem_closedBall, dist_eq_norm]
        have hpow : 0 ≤ (1 / 2 : ℝ) ^ (n + 1) := by positivity
        nlinarith [norm_nonneg (T y - y)]
      have hstep_next : ‖x (n + 2) - x (n + 1)‖ ≤ ‖T y - y‖ * (1 / 2 : ℝ) ^ (n + 1) := by
        have h1 : x (n + 2) = T (x (n + 1)) := Function.iterate_succ_apply' T (n + 1) y
        have h2 : x (n + 1) = T (x n) := Function.iterate_succ_apply' T n y
        have hsub : x (n + 2) - x (n + 1) = T (x (n + 1)) - T (x n) := by rw [h1]; congr 1
        rw [hsub]
        calc ‖T (x (n + 1)) - T (x n)‖ ≤ (1 / 2 : ℝ) * ‖x (n + 1) - x n‖ := hlip _ hmem_next _ hmem
          _ ≤ (1 / 2 : ℝ) * (‖T y - y‖ * (1 / 2 : ℝ) ^ n) := by linarith
          _ = ‖T y - y‖ * (1 / 2 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring
      exact ⟨hmem_next, hstep_next, hdist_next⟩
  have hcauchy : CauchySeq x := cauchySeq_of_le_geometric (1 / 2) ‖T y - y‖ (by norm_num) (fun n => by
    rw [dist_eq_norm, norm_sub_rev]; exact (hx_ind n).2.1)
  obtain ⟨z, hz_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hz_mem : z ∈ Metric.closedBall y δ :=
    isClosed_closedBall.mem_of_tendsto hz_lim (Eventually.of_forall fun n => (hx_ind n).1)
  have hz_dist : ‖z - y‖ ≤ 2 * ‖T y - y‖ := by
    have hlim_n : Tendsto (fun n => ‖x n - y‖) atTop (𝓝 ‖z - y‖) :=
      ((continuous_norm.comp (continuous_id.sub continuous_const)).tendsto z).comp hz_lim
    refine le_of_tendsto hlim_n (Eventually.of_forall fun n => ?_)
    have h1 := (hx_ind n).2.2
    have hpow : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
    nlinarith [norm_nonneg (T y - y)]
  have hz_fix : T z = z := by
    have hlim_next : Tendsto (fun n => x (n + 1)) atTop (𝓝 z) := hz_lim.comp (tendsto_add_atTop_nat 1)
    have hlim_T : Tendsto (fun n => x (n + 1)) atTop (𝓝 (T z)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hz_lim (2 * ε) (by positivity)
      refine ⟨N, fun n hn => ?_⟩
      rw [dist_eq_norm, show x (n + 1) = T (x n) from Function.iterate_succ_apply' T n y]
      have h1 : ‖T (x n) - T z‖ ≤ (1 / 2 : ℝ) * ‖x n - z‖ := hlip _ (hx_ind n).1 z hz_mem
      have h2 : ‖x n - z‖ < 2 * ε := by simpa [dist_eq_norm] using hN n hn
      linarith
    exact tendsto_nhds_unique hlim_T hlim_next
  refine ⟨z, hz_mem, hz_fix, hz_dist, fun z' hz' hfix' => ?_⟩
  have h1 : ‖z' - z‖ ≤ (1 / 2 : ℝ) * ‖z' - z‖ := by
    calc ‖z' - z‖ = ‖T z' - T z‖ := by rw [hfix', hz_fix]
      _ ≤ (1 / 2 : ℝ) * ‖z' - z‖ := hlip z' hz' z hz_mem
  have h0 : ‖z' - z‖ = 0 := by linarith [norm_nonneg (z' - z)]
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

/-- Self-contained Montel compactness theorem on the unit disc `Metric.ball 0 1`:
    if `h : ℕ → ℂ → ℂ` are holomorphic on `ball 0 1` and locally uniformly bounded (`∀ ρ < 1,
    ∃ M, ∀ᶠ m, ∀ z ∈ closedBall 0 ρ, ‖h m z‖ ≤ M`), then `h` has a locally uniformly convergent
    subsequence on `ball 0 1`! -/
theorem montel_ball_subseq (h : ℕ → ℂ → ℂ)
    (hdiff : ∀ m, DifferentiableOn ℂ (h m) (Metric.ball 0 1))
    (hbdd : ∀ ρ : ℝ, 0 < ρ → ρ < 1 → ∃ M : ℝ, ∀ᶠ m in atTop, ∀ z ∈ Metric.closedBall (0 : ℂ) ρ, ‖h m z‖ ≤ M) :
    ∃ (τ : ℕ → ℕ) (H : ℂ → ℂ), StrictMono τ ∧ DifferentiableOn ℂ H (Metric.ball 0 1) ∧
      TendstoLocallyUniformlyOn (fun k => h (τ k)) H atTop (Metric.ball 0 1) := by
  -- Pick a countable dense sequence `q : ℕ → ℂ` in `ball 0 1`!
  haveI : Nonempty (Metric.ball (0 : ℂ) 1) := ⟨⟨0, mem_ball_self zero_lt_one⟩⟩
  obtain ⟨q_sub, hq_dense⟩ := TopologicalSpace.exists_dense_seq (Metric.ball (0 : ℂ) 1)
  let q : ℕ → ℂ := fun j => (q_sub j).1
  have hq_mem : ∀ j, q j ∈ Metric.ball (0 : ℂ) 1 := fun j => (q_sub j).2
  -- Diagonalize over `j : ℕ` so `h (τ k) (q j)` converges for every `j`!
  have hstep : ∀ (j : ℕ) (seq : ℕ → ℕ), StrictMono seq →
      ∃ (φ : ℕ → ℕ) (L : ℂ), StrictMono φ ∧ Tendsto (fun k => h (seq (φ k)) (q j)) atTop (𝓝 L) := by
    intro j seq hseq
    set ρ : ℝ := (‖q j‖ + 1) / 2
    have hρ0 : 0 < ρ := by dsimp [ρ]; linarith [norm_nonneg (q j)]
    have hρ1 : ρ < 1 := by dsimp [ρ]; linarith [mem_ball_zero_iff.mp (hq_mem j)]
    obtain ⟨M, hM⟩ := hbdd ρ hρ0 hρ1
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hM
    let M' : ℝ := max M 0
    have hcb : ∀ k, h (seq (N + k)) (q j) ∈ Metric.closedBall (0 : ℂ) M' := fun k => by
      rw [mem_closedBall_zero_iff]
      have hge : N ≤ seq (N + k) := le_trans (Nat.le_add_right N k) (hseq.id_le (N + k))
      have hqj_cb : q j ∈ Metric.closedBall (0 : ℂ) ρ := by
        rw [mem_closedBall_zero_iff]; dsimp [ρ]; linarith [mem_ball_zero_iff.mp (hq_mem j)]
      exact (hN _ hge (q j) hqj_cb).trans (le_max_left M 0)
    obtain ⟨L, _, φ₀, hφ₀, hlim⟩ := (isCompact_closedBall (0 : ℂ) M').tendsto_subseq hcb
    exact ⟨fun k => N + φ₀ k, L, fun a b hab => Nat.add_lt_add_left (hφ₀ hab) N, hlim⟩
  let tower : (j : ℕ) → {p : (ℕ → ℕ) × ℂ // StrictMono p.1 ∧
      Tendsto (fun k => h (p.1 k) (q j)) atTop (𝓝 p.2)} :=
    Nat.rec
      (let hs := hstep 0 id strictMono_id
       ⟨(hs.choose, hs.choose_spec.choose), hs.choose_spec.choose_spec.1, hs.choose_spec.choose_spec.2⟩)
      (fun j prev =>
        let hs := hstep (j + 1) prev.1.1 prev.2.1
        ⟨(prev.1.1 ∘ hs.choose, hs.choose_spec.choose),
          prev.2.1.comp hs.choose_spec.choose_spec.1, hs.choose_spec.choose_spec.2⟩)
  have htower_sub : ∀ a b, a ≤ b → ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ k, (tower b).1.1 k = (tower a).1.1 (φ k) := by
    intro a b hab
    induction hab with
    | refl => exact ⟨id, strictMono_id, fun _ => rfl⟩
    | @step m _ ih =>
      rcases ih with ⟨φ, hφ, heq⟩
      let hs := hstep (m + 1) (tower m).1.1 (tower m).2.1
      exact ⟨φ ∘ hs.choose, hφ.comp hs.choose_spec.choose_spec.1, fun k => heq (hs.choose k)⟩
  let τ : ℕ → ℕ := fun k => (tower k).1.1 k
  have hτ_strict : StrictMono τ := strictMono_nat_of_lt_succ fun k => by
    obtain ⟨φ, hφ, heq⟩ := htower_sub k (k + 1) (Nat.le_succ k)
    change (tower k).1.1 k < (tower (k + 1)).1.1 (k + 1)
    rw [heq (k + 1)]
    exact (tower k).2.1 (lt_of_lt_of_le (Nat.lt_succ_self k) (hφ.id_le (k + 1)))
  have hdiag_conv : ∀ j : ℕ, Tendsto (fun k => h (τ k) (q j)) atTop (𝓝 (tower j).1.2) := by
    intro j
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tower j).2.2 ε hε
    refine ⟨max j N, fun k hk => ?_⟩
    obtain ⟨φ, hφ, heq⟩ := htower_sub j k (le_trans (le_max_left j N) hk)
    change dist (h ((tower k).1.1 k) (q j)) (tower j).1.2 < ε
    rw [heq k]
    exact hN (φ k) (le_trans (le_trans (le_max_right j N) hk) (hφ.id_le k))
  -- Cauchy Lipschitz bound on every `closedBall 0 ρ` (`0 < ρ < 1`): `h (τ k)` is uniformly Cauchy!
  have hunif_cauchy : ∀ ρ : ℝ, 0 < ρ → ρ < 1 →
      ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ z ∈ Metric.closedBall (0 : ℂ) ρ,
        ‖h (τ m) z - h (τ n) z‖ < ε := by
    intro ρ hρ0 hρ1 ε hε
    set ρ₁ : ℝ := (ρ + 1) / 2
    set r_c : ℝ := (1 - ρ) / 4
    have hρ₁0 : 0 < ρ₁ := by dsimp [ρ₁]; linarith
    have hρ₁1 : ρ₁ < 1 := by dsimp [ρ₁]; linarith
    have hr_c0 : 0 < r_c := by dsimp [r_c]; linarith
    obtain ⟨M, hM⟩ := hbdd (ρ₁ + r_c) (by positivity) (by dsimp [ρ₁, r_c]; linarith)
    obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp hM
    let M' : ℝ := max M 1
    have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    let L : ℝ := M' / r_c
    have hL_pos : 0 < L := div_pos hM'_pos hr_c0
    -- For every `k ≥ N0`, `h (τ k)` is `L`-Lipschitz on `closedBall 0 ρ₁`!
    have hlip_k : ∀ k ≥ N0, ∀ z₁ ∈ Metric.closedBall (0 : ℂ) ρ₁, ∀ z₂ ∈ Metric.closedBall (0 : ℂ) ρ₁,
        ‖h (τ k) z₁ - h (τ k) z₂‖ ≤ L * ‖z₁ - z₂‖ := by
      intro k hk z₁ hz₁ z₂ hz₂
      have hd_bd : ∀ w ∈ Metric.closedBall (0 : ℂ) ρ₁, ‖deriv (h (τ k)) w‖ ≤ L := fun w hw => by
        have hball_sub : Metric.closedBall w r_c ⊆ Metric.ball (0 : ℂ) 1 := fun u hu => by
          rw [mem_ball_zero_iff]
          have h1 : ‖u - w‖ ≤ r_c := by simpa [mem_closedBall, dist_eq_norm] using hu
          have h2 : ‖w‖ ≤ ρ₁ := mem_closedBall_zero_iff.mp hw
          have htri : ‖u‖ ≤ ‖u - w‖ + ‖w‖ := by calc ‖u‖ = ‖(u - w) + w‖ := by ring_nf
            _ ≤ _ := norm_add_le _ _
          dsimp [ρ₁, r_c] at *; linarith
        have hsph_bd : ∀ u ∈ Metric.sphere w r_c, ‖h (τ k) u‖ ≤ M' := fun u hu => by
          have hu_cb : u ∈ Metric.closedBall (0 : ℂ) (ρ₁ + r_c) := by
            rw [mem_closedBall_zero_iff]
            have h1 : ‖u - w‖ = r_c := by simpa [mem_sphere, dist_eq_norm] using hu
            have h2 : ‖w‖ ≤ ρ₁ := mem_closedBall_zero_iff.mp hw
            have htri : ‖u‖ ≤ ‖u - w‖ + ‖w‖ := by calc ‖u‖ = ‖(u - w) + w‖ := by ring_nf
              _ ≤ _ := norm_add_le _ _
            linarith
          exact (hN0 (τ k) (le_trans hk (hτ_strict.id_le k)) u hu_cb).trans (le_max_left M 1)
        exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr_c0
          ⟨(hdiff (τ k)).mono (ball_subset_closedBall.trans hball_sub),
            ((hdiff (τ k)).continuousOn.mono hball_sub).mono closure_ball_subset_closedBall⟩ hsph_bd
      have hseg : ∀ t ∈ Set.uIcc (0 : ℝ) 1, z₂ + (t : ℂ) * (z₁ - z₂) ∈ Metric.closedBall (0 : ℂ) ρ₁ := fun t ht => by
        rw [Set.uIcc_of_le zero_le_one] at ht
        have hconv := (convex_closedBall (0 : ℂ) ρ₁) hz₂ hz₁ (show 0 ≤ 1 - t by linarith [ht.2]) ht.1 (by ring)
        have heq : (1 - t : ℝ) • z₂ + t • z₁ = z₂ + (t : ℂ) * (z₁ - z₂) := by simp [Complex.real_smul]; ring
        rwa [heq] at hconv
      have hder : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ => h (τ k) (z₂ + (s : ℂ) * (z₁ - z₂)))
            (deriv (h (τ k)) (z₂ + (t : ℂ) * (z₁ - z₂)) * (z₁ - z₂)) t := fun t ht => by
        have h1 := ((hdiff (τ k)).differentiableAt (isOpen_ball.mem_nhds (closedBall_subset_ball hρ₁1 (hseg t ht)))).hasDerivAt
        have h2 : HasDerivAt (fun s : ℝ => z₂ + (s : ℂ) * (z₁ - z₂)) (z₁ - z₂) t := by
          simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (z₁ - z₂)).const_add z₂
        simpa [Function.comp_def] using h1.comp t h2
      have hcont : ContinuousOn (fun t : ℝ => deriv (h (τ k)) (z₂ + (t : ℂ) * (z₁ - z₂)) * (z₁ - z₂)) (Set.Icc 0 1) :=
        ((((hdiff (τ k)).analyticOnNhd isOpen_ball).deriv.continuousOn.mono (closedBall_subset_ball hρ₁1)).comp
          (continuous_const.add ((Complex.continuous_ofReal).mul continuous_const)).continuousOn
          (fun t ht => hseg t (by rw [Set.uIcc_of_le zero_le_one]; exact ht))).mul continuousOn_const
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hcont.intervalIntegrable_of_Icc zero_le_one)
      simp only [Complex.ofReal_one, one_mul, add_sub_cancel, Complex.ofReal_zero, zero_mul, add_zero] at hftc
      rw [← hftc]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun t : ℝ => deriv (h (τ k)) (z₂ + (t : ℂ) * (z₁ - z₂)) * (z₁ - z₂))
        (a := (0 : ℝ)) (b := 1) (C := L * ‖z₁ - z₂‖)
        (fun t ht => by
          rw [Set.uIoc_of_le zero_le_one] at ht; rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hd_bd _ (hseg t (by rw [Set.uIcc_of_le zero_le_one]; exact ⟨ht.1.le, ht.2⟩))) (norm_nonneg _))
      simpa using hbd
    -- Cover compact `closedBall 0 ρ` by finitely many balls `ball (q j) δ_c` with `δ_c = min (ε / (3 L)) ((ρ₁ - ρ) / 2)`!
    set δ_c : ℝ := min (ε / (3 * L)) ((ρ₁ - ρ) / 2)
    have hδ_c0 : 0 < δ_c := lt_min (by positivity) (by dsimp [ρ₁]; linarith)
    have hcov : Metric.closedBall (0 : ℂ) ρ ⊆ ⋃ j : ℕ, Metric.ball (q j) δ_c := by
      intro z hz
      have hzB : z ∈ Metric.ball (0 : ℂ) 1 := closedBall_subset_ball hρ1 hz
      obtain ⟨_, ⟨j, rfl⟩, hj⟩ := Metric.mem_closure_iff.mp (hq_dense ⟨z, hzB⟩) δ_c hδ_c0
      exact mem_iUnion.mpr ⟨j, by rw [mem_ball]; simpa [q, Subtype.dist_eq] using hj⟩
    obtain ⟨F, hF_cov⟩ := (isCompact_closedBall (0 : ℂ) ρ).elim_finite_subcover (fun j => Metric.ball (q j) δ_c)
      (fun _ => isOpen_ball) hcov
    have hN_fin : ∀ j ∈ F, ∃ Nj : ℕ, ∀ m ≥ Nj, ∀ n ≥ Nj, ‖h (τ m) (q j) - h (τ n) (q j)‖ < ε / 3 := fun j _ => by
      obtain ⟨Nj, hNj⟩ := Metric.cauchySeq_iff.mp (hdiag_conv j).cauchySeq (ε / 3) (by positivity)
      exact ⟨Nj, fun m hm n hn => by simpa [dist_eq_norm] using hNj m hm n hn⟩
    choose Nj hNj using hN_fin
    let N : ℕ := max N0 (F.sup (fun j => if hj : j ∈ F then Nj j hj else 0))
    refine ⟨N, fun m hm n hn z hz => ?_⟩
    rcases mem_iUnion₂.mp (hF_cov hz) with ⟨j, hjF, hzj⟩
    have hqj_cb : q j ∈ Metric.closedBall (0 : ℂ) ρ₁ := by
      rw [mem_closedBall_zero_iff]
      have h1 : ‖q j - z‖ < δ_c := by rw [norm_sub_rev, ← dist_eq_norm]; exact mem_ball.mp hzj
      have h2 : ‖z‖ ≤ ρ := mem_closedBall_zero_iff.mp hz
      have h3 : δ_c ≤ (ρ₁ - ρ) / 2 := min_le_right _ _
      have htri : ‖q j‖ ≤ ‖q j - z‖ + ‖z‖ := by calc ‖q j‖ = ‖(q j - z) + z‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
      dsimp [ρ₁] at *; linarith
    have hz_cb1 : z ∈ Metric.closedBall (0 : ℂ) ρ₁ :=
      Metric.closedBall_subset_closedBall (by dsimp [ρ₁]; linarith) hz
    have hm0 : N0 ≤ m := le_trans (le_max_left _ _) hm
    have hn0 : N0 ≤ n := le_trans (le_max_left _ _) hn
    have hNj_le : Nj j hjF ≤ N := le_trans (by
      have := Finset.le_sup (f := fun i => if hi : i ∈ F then Nj i hi else 0) hjF
      simpa [dif_pos hjF] using this) (le_max_right _ _)
    have h1 : ‖h (τ m) z - h (τ m) (q j)‖ < ε / 3 := by
      have hlip := hlip_k m hm0 z hz_cb1 (q j) hqj_cb
      have hzq0 : ‖z - q j‖ < δ_c := by rw [← dist_eq_norm]; exact mem_ball.mp hzj
      have hzq : ‖z - q j‖ < ε / (3 * L) := lt_of_lt_of_le hzq0 (min_le_left _ _)
      have hmul : L * ‖z - q j‖ < ε / 3 := by have := (lt_div_iff₀ (by positivity : 0 < 3 * L)).mp hzq; linarith
      linarith
    have h2 : ‖h (τ m) (q j) - h (τ n) (q j)‖ < ε / 3 := hNj j hjF m (le_trans hNj_le hm) n (le_trans hNj_le hn)
    have h3 : ‖h (τ n) (q j) - h (τ n) z‖ < ε / 3 := by
      rw [norm_sub_rev]
      have hlip := hlip_k n hn0 z hz_cb1 (q j) hqj_cb
      have hzq0 : ‖z - q j‖ < δ_c := by rw [← dist_eq_norm]; exact mem_ball.mp hzj
      have hzq : ‖z - q j‖ < ε / (3 * L) := lt_of_lt_of_le hzq0 (min_le_left _ _)
      have hmul : L * ‖z - q j‖ < ε / 3 := by have := (lt_div_iff₀ (by positivity : 0 < 3 * L)).mp hzq; linarith
      linarith
    calc ‖h (τ m) z - h (τ n) z‖
        = ‖(h (τ m) z - h (τ m) (q j)) + (h (τ m) (q j) - h (τ n) (q j)) + (h (τ n) (q j) - h (τ n) z)‖ := by ring_nf
      _ ≤ ‖(h (τ m) z - h (τ m) (q j)) + (h (τ m) (q j) - h (τ n) (q j))‖ + ‖h (τ n) (q j) - h (τ n) z‖ := norm_add_le _ _
      _ ≤ ‖h (τ m) z - h (τ m) (q j)‖ + ‖h (τ m) (q j) - h (τ n) (q j)‖ + ‖h (τ n) (q j) - h (τ n) z‖ := by
          linarith [norm_add_le (h (τ m) z - h (τ m) (q j)) (h (τ m) (q j) - h (τ n) (q j))]
      _ < ε := by linarith
  -- Pointwise limit `H z := limUnder atTop (fun k => h (τ k) z)` is locally uniform & holomorphic on `ball 0 1`!
  let H : ℂ → ℂ := fun z => limUnder atTop (fun k => h (τ k) z)
  have hpt_lim : ∀ z ∈ Metric.ball (0 : ℂ) 1, Tendsto (fun k => h (τ k) z) atTop (𝓝 (H z)) := by
    intro z hz
    set ρ : ℝ := (‖z‖ + 1) / 2
    have hc : CauchySeq (fun k => h (τ k) z) := by
      rw [Metric.cauchySeq_iff]; intro ε hε
      obtain ⟨N, hN⟩ := hunif_cauchy ρ (by dsimp [ρ]; linarith [norm_nonneg z]) (by dsimp [ρ]; linarith [mem_ball_zero_iff.mp hz]) ε hε
      exact ⟨N, fun m hm n hn => by rw [dist_eq_norm]; exact hN m hm n hn z (by rw [mem_closedBall_zero_iff]; dsimp [ρ]; linarith [mem_ball_zero_iff.mp hz])⟩
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
    have heq : H z = L := hL.limUnder_eq
    rwa [heq]
  have hloc_lim : TendstoLocallyUniformlyOn (fun k => h (τ k)) H atTop (Metric.ball 0 1) := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
    intro K hKB hKcomp
    obtain ⟨ρ, hρ0, hρ1, hKsub⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ K ⊆ Metric.closedBall (0 : ℂ) ρ := by
      by_cases hKne : K.Nonempty
      · obtain ⟨wM, hwM_K, hwM⟩ := hKcomp.exists_isMaxOn hKne continuous_norm.continuousOn
        have hlt : ‖wM‖ < 1 := mem_ball_zero_iff.mp (hKB hwM_K)
        refine ⟨(‖wM‖ + 1) / 2, by linarith [norm_nonneg wM], by linarith, fun z hz => ?_⟩
        have hzw : ‖z‖ ≤ ‖wM‖ := hwM hz
        rw [mem_closedBall_zero_iff]; linarith
      · rw [Set.not_nonempty_iff_eq_empty] at hKne; exact ⟨1 / 2, by norm_num, by norm_num, by simp [hKne]⟩
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    obtain ⟨N, hN⟩ := hunif_cauchy ρ hρ0 hρ1 (ε / 2) (half_pos hε)
    refine Filter.eventually_atTop.mpr ⟨N, fun m hm z hz => ?_⟩
    have hlim_n : Tendsto (fun n => ‖h (τ m) z - h (τ n) z‖) atTop (𝓝 ‖h (τ m) z - H z‖) :=
      ((continuous_norm.comp (continuous_const.sub continuous_id)).tendsto (H z)).comp (hpt_lim z (hKB hz))
    have hle : ‖h (τ m) z - H z‖ ≤ ε / 2 :=
      le_of_tendsto hlim_n (Filter.eventually_atTop.mpr ⟨N, fun n hn => (hN m hm n hn z (hKsub hz)).le⟩)
    rw [dist_eq_norm, norm_sub_rev]; linarith
  exact ⟨τ, H, hτ_strict, hloc_lim.differentiableOn (Eventually.of_forall fun k => hdiff (τ k)) isOpen_ball, hloc_lim⟩

/-- **Tract Tangent-Disc Transfer (`transfer_tract_tangent_disc`, Theorem 1.2 Part 1, line 671):**
    Transfers the limiting logarithmic tract `Ψ` on a neighborhood of `closedBall (L : ℂ) L`
    to holomorphic maps `Ψ_k` on `ball (L : ℂ) L ∪ ball 0 (1 / 8)` satisfying
    `(P k).eval (Ψ_k k s) = A_k k * (1 - r_k k * exp (-s))`, `Ψ_k k 0 = f k ((1 - r_k k) * A_k k)`,
    and `Ψ_k → Ψ` uniformly on `closedBall (L : ℂ) L`! -/
theorem transfer_tract_tangent_disc
    (P : ℕ → ℂ[X]) (f : ℕ → ℂ → ℂ) (A_k : ℕ → ℂ) (r_k : ℕ → ℝ)
    (g : ℂ → ℂ) (A : ℂ) (Ψ : ℂ → ℂ) {L : ℝ} (hL : 0 < L)
    (hnoHoles : HasNoHoles (convDomain P)) (h0_dom : (0 : ℂ) ∈ convDomain P)
    (hg_maps : MapsTo g (Metric.ball 0 1) (convDomain P))
    (hg_inv : ∀ w ∈ Metric.ball (0 : ℂ) 1, convLimit P (g w) = w)
    (hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1)) (hg0 : g 0 = 0)
    (hΨ_diff : DifferentiableOn ℂ Ψ ({s : ℂ | 0 < s.re} ∪ Metric.ball (0 : ℂ) (1 / 2)))
    (hΨ_maps : MapsTo Ψ {s : ℂ | 0 < s.re} (convDomain P))
    (hΨ_F : ∀ s : ℂ, 0 < s.re → convLimit P (Ψ s) = A * (1 - Complex.exp (-s)))
    (hΨ_real : ∀ x : ℝ, 0 < x → Ψ (x : ℂ) = g (((1 - Real.exp (-x) : ℝ) : ℂ) * A))
    (hΨ0 : Ψ 0 = 0) (hA : ‖A‖ = 1)
    (hinv : ∀ k, IsFirstInverseBranch (P k) (f k) 1)
    (hflim : TendstoLocallyUniformlyOn f g atTop (Metric.ball 0 1))
    (hAk_lim : Tendsto A_k atTop (𝓝 A)) (hAk_norm : ∀ k, ‖A_k k‖ = 1)
    (hrk_lim : Tendsto r_k atTop (𝓝 1)) (hrk_Ioo : ∀ k, 0 < r_k k ∧ r_k k < 1) :
    ∃ Ψ_k : ℕ → ℂ → ℂ,
      (∀ᶠ k in atTop, DifferentiableOn ℂ (Ψ_k k) (Metric.ball (L : ℂ) L ∪ Metric.ball (0 : ℂ) (1 / 8))) ∧
      (∀ᶠ k in atTop, ∀ s ∈ Metric.closedBall (L : ℂ) L ∪ Metric.closedBall (0 : ℂ) (1 / 8),
        (P k).eval (Ψ_k k s) = A_k k * (1 - (r_k k : ℂ) * Complex.exp (-s))) ∧
      (∀ᶠ k in atTop, Ψ_k k 0 = f k (((1 - r_k k : ℝ) : ℂ) * A_k k)) ∧
      TendstoUniformlyOn Ψ_k Ψ atTop (Metric.closedBall (L : ℂ) L ∪ Metric.closedBall (0 : ℂ) (1 / 8)) := by
  -- Step 1: Extend `Ψ s = g (A * (1 - exp (-s))) ∈ convDomain P` & `F (Ψ s) = A * (1 - exp (-s))` to `O₁ := {Re > 0} ∪ ball 0 (1/4)`!
  have h1mexp_lt1 : ∀ s ∈ Metric.ball (0 : ℂ) (1 / 4), ‖A * (1 - Complex.exp (-s))‖ < 1 := by
    intro s hs
    have hs14 : ‖s‖ < 1 / 4 := mem_ball_zero_iff.mp hs
    rw [norm_mul, hA, one_mul]
    have hftc : (∫ t in (0 : ℝ)..1, s * Complex.exp (-((t : ℂ) * s))) = 1 - Complex.exp (-s) := by
      have hder : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun u : ℝ => -Complex.exp (-((u : ℂ) * s))) (s * Complex.exp (-((t : ℂ) * s))) t := fun t _ => by
        have h0 : HasDerivAt (fun u : ℝ => (u : ℂ)) (1 : ℂ) t := Complex.ofRealCLM.hasDerivAt
        have h1 : HasDerivAt (fun u : ℝ => -((u : ℂ) * s)) (-s) t := by
          have h1' : HasDerivAt (fun u : ℝ => (u : ℂ) * (-s)) (1 * (-s)) t := h0.mul_const (-s)
          rw [one_mul] at h1'
          exact h1'.congr_of_eventuallyEq (Eventually.of_forall fun u => by ring)
        have h2 := ((Complex.hasDerivAt_exp (-((t : ℂ) * s))).comp t h1).const_mul (-1 : ℂ)
        rw [show (-1 : ℂ) * (Complex.exp (-((t : ℂ) * s)) * (-s)) = s * Complex.exp (-((t : ℂ) * s)) by ring] at h2
        exact h2.congr_of_eventuallyEq (Eventually.of_forall fun u => by simp [Function.comp_def])
      have hcont : ContinuousOn (fun t : ℝ => s * Complex.exp (-((t : ℂ) * s))) (Set.Icc 0 1) := by fun_prop
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hcont.intervalIntegrable_of_Icc zero_le_one)
      simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero] at h
      linear_combination h
    rw [← hftc]
    have hbd : ‖∫ t in (0 : ℝ)..1, s * Complex.exp (-((t : ℂ) * s))‖ ≤ ‖s‖ * Real.exp (1 / 4) := by
      have hint := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun t : ℝ => s * Complex.exp (-((t : ℂ) * s))) (a := (0 : ℝ)) (b := 1) (C := ‖s‖ * Real.exp (1 / 4))
        (fun t ht => by
          rw [Set.uIoc_of_le zero_le_one] at ht
          rw [norm_mul, Complex.norm_exp]
          have hre : (-((t : ℂ) * s)).re ≤ 1 / 4 := by
            have h1 := Complex.abs_re_le_norm (-((t : ℂ) * s))
            rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le] at h1
            have h2 := (abs_le.mp h1).2
            nlinarith [ht.2, norm_nonneg s]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre) (norm_nonneg s))
      simpa using hint
    have hexp14 : Real.exp (1 / 4 : ℝ) < 2 := by
      have h1 : Real.exp (1 / 4 : ℝ) ≤ (1 - (1 / 4 : ℝ))⁻¹ := by
        have := Real.add_one_le_exp (-(1 / 4 : ℝ))
        rw [Real.exp_neg] at this
        have hpos : 0 < Real.exp (1 / 4 : ℝ) := Real.exp_pos _
        rw [le_inv_comm₀ hpos (by norm_num : (0 : ℝ) < 1 - 1 / 4)]
        linarith
      linarith
    nlinarith [norm_nonneg s]
  have hΨ_ball14 : ∀ s ∈ Metric.ball (0 : ℂ) (1 / 4), Ψ s = g (A * (1 - Complex.exp (-s))) := by
    let G0 : ℂ → ℂ := fun s => g (A * (1 - Complex.exp (-s)))
    have hG0_diff : DifferentiableOn ℂ G0 (Metric.ball 0 (1 / 4)) :=
      hg_diff.comp ((differentiableOn_const A).mul ((differentiableOn_const 1).sub differentiableOn_id.neg.cexp))
        (fun s hs => mem_ball_zero_iff.mpr (h1mexp_lt1 s hs))
    have hΨ_an : AnalyticOnNhd ℂ Ψ (Metric.ball 0 (1 / 4)) :=
      (hΨ_diff.mono (fun s hs => Or.inr (Metric.ball_subset_ball (by norm_num) hs))).analyticOnNhd isOpen_ball
    have hG0_an : AnalyticOnNhd ℂ G0 (Metric.ball 0 (1 / 4)) := hG0_diff.analyticOnNhd isOpen_ball
    have hfreq : ∃ᶠ s in 𝓝[≠] ((1 / 8 : ℝ) : ℂ), Ψ s = G0 s := by
      rw [Filter.frequently_iff]
      intro U hU
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp hU
      let t : ℝ := 1 / 8 + min (r / 2) (1 / 16)
      have ht_pos : 0 < t := by dsimp [t]; positivity
      have ht_ne : (t : ℂ) ≠ ((1 / 8 : ℝ) : ℂ) := by
        intro h0; have := Complex.ofReal_injective h0; dsimp [t] at this
        linarith [lt_min (half_pos hr) (by norm_num : (0 : ℝ) < 1 / 16)]
      have ht_mem : (t : ℂ) ∈ U := hball ⟨by
        rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        dsimp [t]; rw [add_sub_cancel_left, abs_of_pos (lt_min (half_pos hr) (by norm_num))]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr), ht_ne⟩
      refine ⟨(t : ℂ), ht_mem, ?_⟩
      rw [hΨ_real t ht_pos]; dsimp [G0]
      congr 1; rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_exp, Complex.ofReal_neg]; ring
    exact hΨ_an.eqOn_of_preconnected_of_frequently_eq hG0_an (convex_ball 0 (1 / 4)).isPreconnected
      (by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]; norm_num) hfreq
  let O₁ : Set ℂ := {s : ℂ | 0 < s.re} ∪ Metric.ball (0 : ℂ) (1 / 4)
  have hO₁_open : IsOpen O₁ := (isOpen_lt continuous_const Complex.continuous_re).union isOpen_ball
  have hΨ_O₁_diff : DifferentiableOn ℂ Ψ O₁ :=
    hΨ_diff.mono (Set.union_subset_union_right _ (Metric.ball_subset_ball (by norm_num)))
  have hΨ_O₁_maps : MapsTo Ψ O₁ (convDomain P) := fun s hs => by
    rcases hs with hre | hb
    · exact hΨ_maps hre
    · rw [hΨ_ball14 s hb]; exact hg_maps (mem_ball_zero_iff.mpr (h1mexp_lt1 s hb))
  have hΨ_O₁_F : ∀ s ∈ O₁, convLimit P (Ψ s) = A * (1 - Complex.exp (-s)) := fun s hs => by
    rcases hs with hre | hb
    · exact hΨ_F s hre
    · rw [hΨ_ball14 s hb, hg_inv _ (mem_ball_zero_iff.mpr (h1mexp_lt1 s hb))]
  -- Step 2: Compact set `K_L := closedBall (L : ℂ) L ∪ closedBall 0 (1 / 8) ⊆ O₁`!
  let K_L : Set ℂ := Metric.closedBall (L : ℂ) L ∪ Metric.closedBall (0 : ℂ) (1 / 8)
  have hKL_comp : IsCompact K_L := (isCompact_closedBall _ _).union (isCompact_closedBall _ _)
  have hKL_sub : K_L ⊆ O₁ := fun s hs => by
    rcases hs with hcbL | hcb0
    · by_cases hre : 0 < s.re
      · exact Or.inl hre
      · push_neg at hre
        have hsq : (s.re - L) ^ 2 + s.im ^ 2 ≤ L ^ 2 := by
          have h1 : ‖s - (L : ℂ)‖ ≤ L := by simpa [mem_closedBall, dist_eq_norm] using hcbL
          have h2 : ‖s - (L : ℂ)‖ ^ 2 ≤ L ^ 2 := by nlinarith [norm_nonneg (s - (L : ℂ))]
          rwa [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
            Complex.ofReal_re, Complex.ofReal_im, sub_zero, ← sq, ← sq] at h2
        have hs0 : s = 0 := by apply Complex.ext <;> simp <;> nlinarith
        exact Or.inr (by rw [hs0]; exact mem_ball_self (by norm_num))
    · exact Or.inr (closedBall_subset_ball (by norm_num) hcb0)
  have hF_diff : DifferentiableOn ℂ (convLimit P) (convDomain P) :=
    (differentiableOn_convOpen P).mono (connectedComponentIn_subset (convOpen P) 0)
  have hF'_nz_O₁ : ∀ s ∈ O₁, deriv (convLimit P) (Ψ s) ≠ 0 := fun s hs h0 => by
    have hFd := (hF_diff.differentiableAt (hnoHoles.1.mem_nhds (hΨ_O₁_maps hs))).hasDerivAt
    have hΨd := (hΨ_O₁_diff.differentiableAt (hO₁_open.mem_nhds hs)).hasDerivAt
    have hcomp := hFd.comp s hΨd
    have h1 : HasDerivAt (fun u => A * (1 - Complex.exp (-u))) (A * Complex.exp (-s)) s := by
      have hneg : HasDerivAt (fun u : ℂ => -u) (-1) s := (hasDerivAt_id s).neg
      have hce := (((Complex.hasDerivAt_exp (-s)).comp s hneg).const_sub (1 : ℂ)).const_mul A
      rw [show A * -(Complex.exp (-s) * (-1)) = A * Complex.exp (-s) by ring] at hce
      exact hce.congr_of_eventuallyEq (Eventually.of_forall fun u => by simp [Function.comp_def])
    have hev : (fun u => convLimit P (Ψ u)) =ᶠ[𝓝 s] (fun u => A * (1 - Complex.exp (-u))) :=
      Filter.eventually_of_mem (hO₁_open.mem_nhds hs) hΨ_O₁_F
    have heq := (hcomp.congr_of_eventuallyEq hev.symm).unique h1
    rw [h0, zero_mul] at heq
    exact mul_ne_zero (norm_ne_zero_iff.mp (by rw [hA]; exact one_ne_zero)) (Complex.exp_ne_zero (-s)) heq.symm
  -- Step 3: Uniform `m > 0` (`m ≤ ‖F'(Ψ s)‖` on `K_L`) and uniform `δ > 0` so on `closedBall (Ψ s) δ ⊆ Ω`,
  -- `‖1 - (F'(Ψ s))⁻¹ * F'(z)‖ ≤ 1 / 4`!
  have hKL_ne : K_L.Nonempty := ⟨0, Or.inr (mem_closedBall_self (by norm_num))⟩
  have hF'Ψ_cont : ContinuousOn (fun s => deriv (convLimit P) (Ψ s)) K_L :=
    ((hF_diff.analyticOnNhd hnoHoles.1).deriv.continuousOn).comp (hΨ_O₁_diff.continuousOn.mono hKL_sub) (hΨ_O₁_maps.mono_left hKL_sub)
  obtain ⟨s_m, hs_m_K, hs_m_min⟩ := hKL_comp.exists_isMinOn hKL_ne (continuous_norm.comp_continuousOn hF'Ψ_cont)
  set m : ℝ := ‖deriv (convLimit P) (Ψ s_m)‖
  have hm_pos : 0 < m := norm_pos_iff.mpr (hF'_nz_O₁ s_m (hKL_sub hs_m_K))
  have hF'_ge_m : ∀ s ∈ K_L, m ≤ ‖deriv (convLimit P) (Ψ s)‖ := fun s hs => hs_m_min hs
  -- Compactness gives `δ₁ > 0` with `⋃ s ∈ K_L, closedBall (Ψ s) δ₁ ⊆ convDomain P`!
  have hex_δ₁ : ∃ δ₁ > 0, ∀ s ∈ K_L, Metric.closedBall (Ψ s) δ₁ ⊆ convDomain P := by
    by_contra hnot; push_neg at hnot
    have hseq : ∀ n : ℕ, ∃ s ∈ K_L, ∃ z ∈ Metric.closedBall (Ψ s) (1 / ((n : ℝ) + 1)), z ∉ convDomain P := fun n => by
      obtain ⟨s, hs, hns⟩ := hnot (1 / ((n : ℝ) + 1)) (by positivity)
      rw [Set.not_subset] at hns; rcases hns with ⟨z, hz1, hz2⟩; exact ⟨s, hs, z, hz1, hz2⟩
    choose s hsK z hzcb hznot using hseq
    obtain ⟨s₀, hs₀K, φ, hφ_mono, hs_lim⟩ := hKL_comp.tendsto_subseq hsK
    have hΨ_lim : Tendsto (fun n => Ψ (s (φ n))) atTop (𝓝 (Ψ s₀)) :=
      ((hΨ_O₁_diff.continuousOn.continuousAt (hO₁_open.mem_nhds (hKL_sub hs₀K))).tendsto).comp hs_lim
    have hz_lim : Tendsto (fun n => z (φ n)) atTop (𝓝 (Ψ s₀)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp hΨ_lim (ε / 2) (half_pos hε)
      obtain ⟨N2, hN2⟩ := exists_nat_one_div_lt (half_pos hε)
      refine ⟨max N1 N2, fun n hn => ?_⟩
      have h1 : dist (z (φ n)) (Ψ (s (φ n))) ≤ 1 / ((φ n : ℝ) + 1) := mem_closedBall.mp (hzcb (φ n))
      have h2 : 1 / ((φ n : ℝ) + 1) < ε / 2 := lt_of_le_of_lt
        (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right (le_trans (le_max_right N1 N2) (le_trans hn (hφ_mono.id_le n))) 1)) hN2
      have h3 : dist (Ψ (s (φ n))) (Ψ s₀) < ε / 2 := hN1 n (le_trans (le_max_left N1 N2) hn)
      exact lt_of_le_of_lt (dist_triangle _ _ _) (by linarith)
    obtain ⟨n, hn⟩ := (hz_lim.eventually (hnoHoles.1.mem_nhds (hΨ_O₁_maps (hKL_sub hs₀K)))).exists
    exact hznot (φ n) hn
  rcases hex_δ₁ with ⟨δ₁, hδ₁_pos, hcb_Ω⟩
  -- Compact thickening `K_Ω := {z | ∃ s ∈ K_L, ‖z - Ψ s‖ ≤ δ₁} ⊆ convDomain P`!
  have hKΩ_comp : IsCompact {z : ℂ | ∃ s ∈ K_L, z ∈ Metric.closedBall (Ψ s) δ₁} := by
    have heq : {z : ℂ | ∃ s ∈ K_L, z ∈ Metric.closedBall (Ψ s) δ₁} =
        (fun p : ℂ × ℂ => Ψ p.1 + p.2) '' (K_L ×ˢ Metric.closedBall (0 : ℂ) δ₁) := by
      ext z; simp only [mem_setOf_eq, mem_image, mem_prod, mem_closedBall, dist_eq_norm, sub_zero, Prod.exists]
      exact ⟨fun ⟨s, hs, hle⟩ => ⟨s, z - Ψ s, ⟨hs, hle⟩, add_sub_cancel _ _⟩,
             fun ⟨s, w, ⟨hs, hle⟩, hzw⟩ => ⟨s, hs, by rw [← hzw, add_sub_cancel_left]; exact hle⟩⟩
    rw [heq]
    exact (hKL_comp.prod (isCompact_closedBall 0 δ₁)).image_of_continuousOn
      (((hΨ_O₁_diff.continuousOn.mono hKL_sub).comp continuous_fst.continuousOn (fun _ hp => hp.1)).add continuous_snd.continuousOn)
  have hKΩ_sub : {z : ℂ | ∃ s ∈ K_L, z ∈ Metric.closedBall (Ψ s) δ₁} ⊆ convDomain P := by
    rintro z ⟨s, hs, hz⟩; exact hcb_Ω s hs hz
  -- Uniform continuity of `deriv (convLimit P)` on `K_Ω` gives `δ ∈ (0, δ₁]` with `‖F'(z) - F'(Ψ s)‖ ≤ m / 4`!
  have huc_F' := hKΩ_comp.uniformContinuousOn_of_continuous
    ((hF_diff.analyticOnNhd hnoHoles.1).deriv.continuousOn.mono hKΩ_sub)
  obtain ⟨δ₂, hδ₂_pos, huc_bd⟩ := Metric.uniformContinuousOn_iff.mp huc_F' (m / 4) (by positivity)
  set δ : ℝ := min δ₁ (δ₂ / 2)
  have hδ_pos : 0 < δ := lt_min hδ₁_pos (half_pos hδ₂_pos)
  have hF'_osc : ∀ s ∈ K_L, ∀ z ∈ Metric.closedBall (Ψ s) δ,
      ‖1 - (deriv (convLimit P) (Ψ s))⁻¹ * deriv (convLimit P) z‖ ≤ 1 / 4 := by
    intro s hs z hz
    have hα_ne : deriv (convLimit P) (Ψ s) ≠ 0 := hF'_nz_O₁ s (hKL_sub hs)
    have hrew : (1 : ℂ) - (deriv (convLimit P) (Ψ s))⁻¹ * deriv (convLimit P) z =
        (deriv (convLimit P) (Ψ s))⁻¹ * (deriv (convLimit P) (Ψ s) - deriv (convLimit P) z) := by
      field_simp [hα_ne]
    rw [hrew, norm_mul, norm_inv]
    have hdist : dist (Ψ s) z < δ₂ := by
      rw [dist_comm]; exact lt_of_le_of_lt (mem_closedBall.mp hz) (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ₂_pos))
    have hdiff : ‖deriv (convLimit P) (Ψ s) - deriv (convLimit P) z‖ < m / 4 := by
      simpa [dist_eq_norm] using huc_bd (Ψ s) ⟨s, hs, mem_closedBall_self hδ₁_pos.le⟩ z
        ⟨s, hs, Metric.closedBall_subset_closedBall (min_le_left _ _) hz⟩ hdist
    have hm_le := hF'_ge_m s hs
    rw [inv_mul_le_iff₀ (norm_pos_iff.mpr hα_ne)]
    linarith
  -- Step 4: Uniform convergence of `P_k → F`, `P_k' → F'` on `K_Ω`, and `w_k s := A_k (1 - r_k exp(-s)) → A (1 - exp(-s))` on `K_L`!
  have hF_lim_Ω : TendstoLocallyUniformlyOn (fun k z => (P k).eval z) (convLimit P) atTop (convDomain P) :=
    (tendstoLocallyUniformlyOn_convOpen P).mono (connectedComponentIn_subset (convOpen P) 0)
  have hF'_lim_Ω : TendstoLocallyUniformlyOn (fun k z => (P k).derivative.eval z) (deriv (convLimit P)) atTop (convDomain P) := by
    have h1 := hF_lim_Ω.deriv (Eventually.of_forall fun k => (P k).differentiable.differentiableOn) hnoHoles.1
    have heq_fn : (deriv ∘ fun k x => (P k).eval x) = fun k => (P k).derivative.eval := by
      funext k z; exact ((P k).hasDerivAt z).deriv
    rwa [heq_fn] at h1
  have hunif_P : TendstoUniformlyOn (fun k z => (P k).eval z) (convLimit P) atTop {z : ℂ | ∃ s ∈ K_L, z ∈ Metric.closedBall (Ψ s) δ₁} :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hnoHoles.1).mp hF_lim_Ω _ hKΩ_sub hKΩ_comp
  have hunif_P' : TendstoUniformlyOn (fun k z => (P k).derivative.eval z) (deriv (convLimit P)) atTop {z : ℂ | ∃ s ∈ K_L, z ∈ Metric.closedBall (Ψ s) δ₁} :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hnoHoles.1).mp hF'_lim_Ω _ hKΩ_sub hKΩ_comp
  let w_k : ℕ → ℂ → ℂ := fun k s => A_k k * (1 - (r_k k : ℂ) * Complex.exp (-s))
  let w_lim : ℂ → ℂ := fun s => A * (1 - Complex.exp (-s))
  have hunif_w : TendstoUniformlyOn w_k w_lim atTop K_L := by
    obtain ⟨sE, _, hsE⟩ := hKL_comp.exists_isMaxOn hKL_ne (continuous_norm.comp (Complex.continuous_exp.comp continuous_neg)).continuousOn
    let ME : ℝ := max ‖Complex.exp (-sE)‖ 1
    have hME_pos : 0 < ME := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    have hevA := (Metric.tendsto_atTop.mp hAk_lim) (ε / (2 * (1 + ME))) (by positivity)
    have hevr := (Metric.tendsto_atTop.mp hrk_lim) (ε / (2 * ME)) (by positivity)
    filter_upwards [Filter.eventually_atTop.mpr hevA, Filter.eventually_atTop.mpr hevr] with k hkA hkr s hs
    rw [dist_eq_norm]
    have hE_le : ‖Complex.exp (-s)‖ ≤ ME := (hsE hs).trans (le_max_left _ _)
    have hdiff : w_lim s - w_k k s = (A - A_k k) * (1 - Complex.exp (-s)) +
        A_k k * (((r_k k - 1 : ℝ) : ℂ) * Complex.exp (-s)) := by dsimp [w_lim, w_k]; push_cast; ring
    rw [hdiff]
    have ht1 : ‖(A - A_k k) * (1 - Complex.exp (-s))‖ < ε / 2 := by
      rw [norm_mul]
      have h1 : ‖A - A_k k‖ < ε / (2 * (1 + ME)) := by simpa [dist_eq_norm, norm_sub_rev] using hkA
      have h2 : ‖1 - Complex.exp (-s)‖ ≤ 1 + ME := by
        calc ‖1 - Complex.exp (-s)‖ ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (-s)‖ := norm_sub_le _ _
          _ ≤ 1 + ME := by rw [norm_one]; linarith
      have h3 : ‖A - A_k k‖ * (1 + ME) < ε / 2 := by
        have := (lt_div_iff₀ (by positivity : 0 < 2 * (1 + ME))).mp h1; linarith
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)) h3
    have ht2 : ‖A_k k * (((r_k k - 1 : ℝ) : ℂ) * Complex.exp (-s))‖ < ε / 2 := by
      rw [norm_mul, hAk_norm k, one_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h1 : |r_k k - 1| < ε / (2 * ME) := by simpa [Real.dist_eq] using hkr
      have h2 : |r_k k - 1| * ME < ε / 2 := by
        have := (lt_div_iff₀ (by positivity : 0 < 2 * ME)).mp h1; linarith
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hE_le (abs_nonneg _)) h2
    exact lt_of_le_of_lt (norm_add_le _ _) (by linarith)
  -- For all large `k`, every `s ∈ K_L` has a unique fixed point `Ψ_k k s ∈ closedBall (Ψ s) δ`!
  have hev_contr : ∀ᶠ k in atTop,
      (∀ s ∈ K_L, ∀ z ∈ Metric.closedBall (Ψ s) δ,
        ‖1 - (deriv (convLimit P) (Ψ s))⁻¹ * (P k).derivative.eval z‖ ≤ 1 / 2) ∧
      (∀ s ∈ K_L, ‖(P k).eval (Ψ s) - w_k k s‖ < m * δ / 4) := by
    have hev1 := Metric.tendstoUniformlyOn_iff.mp hunif_P' (m / 4) (by positivity)
    have hev2 := Metric.tendstoUniformlyOn_iff.mp hunif_P (m * δ / 8) (by positivity)
    have hev3 := Metric.tendstoUniformlyOn_iff.mp hunif_w (m * δ / 8) (by positivity)
    filter_upwards [hev1, hev2, hev3] with k hk1 hk2 hk3
    refine ⟨fun s hs z hz => ?_, fun s hs => ?_⟩
    · have hα_ne := hF'_nz_O₁ s (hKL_sub hs)
      have h1 := hF'_osc s hs z hz
      have h2 : ‖deriv (convLimit P) z - (P k).derivative.eval z‖ < m / 4 := by
        simpa [dist_eq_norm] using hk1 z ⟨s, hs, Metric.closedBall_subset_closedBall (min_le_left _ _) hz⟩
      have hdiff : (1 : ℂ) - (deriv (convLimit P) (Ψ s))⁻¹ * (P k).derivative.eval z =
          (1 - (deriv (convLimit P) (Ψ s))⁻¹ * deriv (convLimit P) z) +
          (deriv (convLimit P) (Ψ s))⁻¹ * (deriv (convLimit P) z - (P k).derivative.eval z) := by ring
      rw [hdiff]
      have h3 : ‖(deriv (convLimit P) (Ψ s))⁻¹ * (deriv (convLimit P) z - (P k).derivative.eval z)‖ ≤ 1 / 4 := by
        rw [norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr hα_ne)]
        linarith [hF'_ge_m s hs]
      exact (norm_add_le _ _).trans (by linarith)
    · have h1 : ‖convLimit P (Ψ s) - (P k).eval (Ψ s)‖ < m * δ / 8 := by
        simpa [dist_eq_norm] using hk2 (Ψ s) ⟨s, hs, mem_closedBall_self hδ₁_pos.le⟩
      have h2 : ‖w_lim s - w_k k s‖ < m * δ / 8 := by simpa [dist_eq_norm] using hk3 s hs
      have h3 : convLimit P (Ψ s) = w_lim s := hΨ_O₁_F s (hKL_sub hs)
      rw [h3] at h1
      calc ‖(P k).eval (Ψ s) - w_k k s‖
          = ‖((P k).eval (Ψ s) - w_lim s) + (w_lim s - w_k k s)‖ := by ring_nf
        _ ≤ ‖(P k).eval (Ψ s) - w_lim s‖ + ‖w_lim s - w_k k s‖ := norm_add_le _ _
        _ < m * δ / 4 := by rw [norm_sub_rev] at h1; linarith
  -- Construct `Ψ_k k s` via `closedBall_contraction_unique`!
  have hlip_of_contr : ∀ (k : ℕ) (s : ℂ), s ∈ K_L →
      (∀ z ∈ Metric.closedBall (Ψ s) δ, ‖1 - (deriv (convLimit P) (Ψ s))⁻¹ * (P k).derivative.eval z‖ ≤ 1 / 2) →
      ∀ z₁ ∈ Metric.closedBall (Ψ s) δ, ∀ z₂ ∈ Metric.closedBall (Ψ s) δ,
        let T : ℂ → ℂ := fun z => z - (deriv (convLimit P) (Ψ s))⁻¹ * ((P k).eval z - w_k k s)
        ‖T z₁ - T z₂‖ ≤ (1 / 2 : ℝ) * ‖z₁ - z₂‖ := by
    intro k s _ hbd z₁ hz₁ z₂ hz₂ T
    have hseg : ∀ t ∈ Set.uIcc (0 : ℝ) 1, z₂ + (t : ℂ) * (z₁ - z₂) ∈ Metric.closedBall (Ψ s) δ := fun t ht => by
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hconv := (convex_closedBall (Ψ s) δ) hz₂ hz₁ (show 0 ≤ 1 - t by linarith [ht.2]) ht.1 (by ring)
      have heq : (1 - t : ℝ) • z₂ + t • z₁ = z₂ + (t : ℂ) * (z₁ - z₂) := by simp [Complex.real_smul]; ring
      rwa [heq] at hconv
    have hder : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun u : ℝ => T (z₂ + (u : ℂ) * (z₁ - z₂)))
          ((1 - (deriv (convLimit P) (Ψ s))⁻¹ * (P k).derivative.eval (z₂ + (t : ℂ) * (z₁ - z₂))) * (z₁ - z₂)) t := fun t _ => by
      have hlin : HasDerivAt (fun u : ℝ => z₂ + (u : ℂ) * (z₁ - z₂)) (z₁ - z₂) t := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (z₁ - z₂)).const_add z₂
      have hT : HasDerivAt T (1 - (deriv (convLimit P) (Ψ s))⁻¹ * (P k).derivative.eval (z₂ + (t : ℂ) * (z₁ - z₂))) (z₂ + (t : ℂ) * (z₁ - z₂)) := by
        have h1 := (hasDerivAt_id (z₂ + (t : ℂ) * (z₁ - z₂))).sub
          ((((P k).hasDerivAt (z₂ + (t : ℂ) * (z₁ - z₂))).sub_const (w_k k s)).const_mul (deriv (convLimit P) (Ψ s))⁻¹)
        exact h1.congr_of_eventuallyEq (Eventually.of_forall fun z => by simp [T])
      simpa [Function.comp_def] using hT.comp t hlin
    have hcont : ContinuousOn (fun t : ℝ =>
        (1 - (deriv (convLimit P) (Ψ s))⁻¹ * (P k).derivative.eval (z₂ + (t : ℂ) * (z₁ - z₂))) * (z₁ - z₂)) (Set.Icc 0 1) := by
      have hP'c : Continuous (fun t : ℝ => (P k).derivative.eval (z₂ + (t : ℂ) * (z₁ - z₂))) :=
        (P k).derivative.continuous.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
      exact ((continuous_const.sub (continuous_const.mul hP'c)).mul continuous_const).continuousOn
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hcont.intervalIntegrable_of_Icc zero_le_one)
    simp only [Complex.ofReal_one, one_mul, add_sub_cancel, Complex.ofReal_zero, zero_mul, add_zero] at hftc
    rw [← hftc]
    have hbd_int := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun t : ℝ => (1 - (deriv (convLimit P) (Ψ s))⁻¹ * (P k).derivative.eval (z₂ + (t : ℂ) * (z₁ - z₂))) * (z₁ - z₂))
      (a := (0 : ℝ)) (b := 1) (C := (1 / 2 : ℝ) * ‖z₁ - z₂‖)
      (fun t ht => by
        rw [Set.uIoc_of_le zero_le_one] at ht; rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hbd _ (hseg t (by rw [Set.uIcc_of_le zero_le_one]; exact ⟨ht.1.le, ht.2⟩))) (norm_nonneg _))
    simpa using hbd_int
  let good : ℕ → Prop := fun k =>
    (∀ s ∈ K_L, ∀ z ∈ Metric.closedBall (Ψ s) δ,
      ‖1 - (deriv (convLimit P) (Ψ s))⁻¹ * (P k).derivative.eval z‖ ≤ 1 / 2) ∧
    (∀ s ∈ K_L, ‖(P k).eval (Ψ s) - w_k k s‖ < m * δ / 4)
  have hex_fp : ∀ k, good k → ∀ s ∈ K_L,
      ∃ z ∈ Metric.closedBall (Ψ s) δ,
        (P k).eval z = w_k k s ∧
        ‖z - Ψ s‖ ≤ 2 * m⁻¹ * ‖(P k).eval (Ψ s) - w_k k s‖ ∧
        ∀ z' ∈ Metric.closedBall (Ψ s) δ, (P k).eval z' = w_k k s → z' = z := by
    intro k hk s hs
    let T : ℂ → ℂ := fun z => z - (deriv (convLimit P) (Ψ s))⁻¹ * ((P k).eval z - w_k k s)
    have hα_ne := hF'_nz_O₁ s (hKL_sub hs)
    have hT_y : ‖T (Ψ s) - Ψ s‖ ≤ m⁻¹ * ‖(P k).eval (Ψ s) - w_k k s‖ := by
      dsimp [T]; rw [sub_sub_cancel_left, norm_neg, norm_mul, norm_inv]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hm_pos (hF'_ge_m s hs)) (norm_nonneg _)
    have hTy_le : ‖T (Ψ s) - Ψ s‖ ≤ δ / 2 := by
      have h1 := hk.2 s hs
      have h2 : m⁻¹ * (m * δ / 4) = δ / 4 := by field_simp [hm_pos.ne']
      have h3 : m⁻¹ * ‖(P k).eval (Ψ s) - w_k k s‖ < δ / 4 := by
        rw [← h2]; exact mul_lt_mul_of_pos_left h1 (inv_pos.mpr hm_pos)
      linarith
    obtain ⟨z, hz_mem, hz_fix, hz_dist, hz_uniq⟩ :=
      closedBall_contraction_unique hδ_pos (hlip_of_contr k s hs (hk.1 s hs)) hTy_le
    have hiff : ∀ z' : ℂ, T z' = z' ↔ (P k).eval z' = w_k k s := fun z' => by
      dsimp [T]; constructor
      · intro h0
        have h1 : (deriv (convLimit P) (Ψ s))⁻¹ * ((P k).eval z' - w_k k s) = 0 := by linear_combination -h0
        exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (inv_ne_zero hα_ne))
      · intro h0; rw [h0, sub_self, mul_zero, sub_zero]
    refine ⟨z, hz_mem, (hiff z).mp hz_fix, by linarith, fun z' hz' hPz' => hz_uniq z' hz' ((hiff z').mpr hPz')⟩
  let Ψ_k : ℕ → ℂ → ℂ := fun k s =>
    if h : good k ∧ s ∈ K_L then (hex_fp k h.1 s h.2).choose else Ψ s
  have hΨk_spec : ∀ k, good k → ∀ s ∈ K_L,
      Ψ_k k s ∈ Metric.closedBall (Ψ s) δ ∧
      (P k).eval (Ψ_k k s) = w_k k s ∧
      ‖Ψ_k k s - Ψ s‖ ≤ 2 * m⁻¹ * ‖(P k).eval (Ψ s) - w_k k s‖ ∧
      ∀ z' ∈ Metric.closedBall (Ψ s) δ, (P k).eval z' = w_k k s → z' = Ψ_k k s := by
    intro k hk s hs
    dsimp [Ψ_k]; rw [dif_pos ⟨hk, hs⟩]
    exact (hex_fp k hk s hs).choose_spec
  refine ⟨Ψ_k, ?_, ?_, ?_, ?_⟩
  · -- Holomorphicity on `U_L := ball (L : ℂ) L ∪ ball 0 (1 / 8)` via 3-line Lipschitz + slope quotient!
    let U_L : Set ℂ := Metric.ball (L : ℂ) L ∪ Metric.ball (0 : ℂ) (1 / 8)
    have hUL_open : IsOpen U_L := isOpen_ball.union isOpen_ball
    have hUL_sub : U_L ⊆ K_L := Set.union_subset_union ball_subset_closedBall ball_subset_closedBall
    filter_upwards [hev_contr] with k hk
    intro s₀ hs₀
    have hs₀_K : s₀ ∈ K_L := hUL_sub hs₀
    have hsp₀ := hΨk_spec k hk s₀ hs₀_K
    have hα_ne := hF'_nz_O₁ s₀ (hKL_sub hs₀_K)
    have hP'_ne : (P k).derivative.eval (Ψ_k k s₀) ≠ 0 := by
      intro h0
      have h1 := hk.1 s₀ hs₀_K (Ψ_k k s₀) hsp₀.1
      rw [h0, mul_zero, sub_zero, norm_one] at h1; linarith
    -- For `s` near `s₀`, `Ψ_k k s ∈ closedBall (Ψ s₀) δ` (since `‖Ψ_k k s - Ψ s‖ < δ / 2` and `Ψ` is continuous at `s₀`)!
    have hnear_cb : ∀ᶠ s in 𝓝 s₀, s ∈ K_L ∧ Ψ_k k s ∈ Metric.closedBall (Ψ s₀) δ := by
      have hΨc := (hΨ_O₁_diff.continuousOn.continuousAt (hO₁_open.mem_nhds (hKL_sub hs₀_K))).tendsto
      filter_upwards [hUL_open.mem_nhds hs₀, hΨc.eventually (Metric.ball_mem_nhds (Ψ s₀) (half_pos hδ_pos))] with s hsU hsΨ
      have hsK := hUL_sub hsU
      refine ⟨hsK, ?_⟩
      rw [mem_closedBall, dist_eq_norm]
      have h1 : ‖Ψ_k k s - Ψ s‖ < δ / 2 := by
        have hlt := hk.2 s hsK
        have h2 := (hΨk_spec k hk s hsK).2.2.1
        have h3 : 2 * m⁻¹ * (m * δ / 4) = δ / 2 := by field_simp [hm_pos.ne']; norm_num
        have h4 : 2 * m⁻¹ * ‖(P k).eval (Ψ s) - w_k k s‖ < δ / 2 := by
          rw [← h3]; exact mul_lt_mul_of_pos_left hlt (by positivity)
        linarith
      have h2 : ‖Ψ s - Ψ s₀‖ < δ / 2 := by simpa [mem_ball, dist_eq_norm] using hsΨ
      calc ‖Ψ_k k s - Ψ s₀‖ = ‖(Ψ_k k s - Ψ s) + (Ψ s - Ψ s₀)‖ := by ring_nf
        _ ≤ ‖Ψ_k k s - Ψ s‖ + ‖Ψ s - Ψ s₀‖ := norm_add_le _ _
        _ ≤ δ := by linarith
    -- Lower Lipschitz bound on `P_k` over `closedBall (Ψ s₀) δ`: `‖z₁ - z₂‖ ≤ 2 ‖α‖⁻¹ ‖P_k z₁ - P_k z₂‖`!
    have hlow_lip : ∀ z₁ ∈ Metric.closedBall (Ψ s₀) δ, ∀ z₂ ∈ Metric.closedBall (Ψ s₀) δ,
        (1 / 2 : ℝ) * ‖z₁ - z₂‖ ≤ ‖(deriv (convLimit P) (Ψ s₀))⁻¹‖ * ‖(P k).eval z₁ - (P k).eval z₂‖ := by
      intro z₁ hz₁ z₂ hz₂
      have hT := hlip_of_contr k s₀ hs₀_K (hk.1 s₀ hs₀_K) z₁ hz₁ z₂ hz₂
      have hdiff : (z₁ - z₂) - (deriv (convLimit P) (Ψ s₀))⁻¹ * ((P k).eval z₁ - (P k).eval z₂) =
          (z₁ - (deriv (convLimit P) (Ψ s₀))⁻¹ * ((P k).eval z₁ - w_k k s₀)) -
          (z₂ - (deriv (convLimit P) (Ψ s₀))⁻¹ * ((P k).eval z₂ - w_k k s₀)) := by ring
      have htri := norm_sub_norm_le (z₁ - z₂) ((deriv (convLimit P) (Ψ s₀))⁻¹ * ((P k).eval z₁ - (P k).eval z₂))
      rw [hdiff, norm_mul] at htri
      linarith
    have hΨk_cont : ContinuousAt (Ψ_k k) s₀ := by
      rw [Metric.continuousAt_iff]; intro ε hε
      have hwc : ContinuousAt (w_k k) s₀ :=
        continuousAt_const.mul (continuousAt_const.sub (continuousAt_const.mul (Complex.continuous_exp.continuousAt.comp continuousAt_id.neg)))
      obtain ⟨r1, hr1, hball1⟩ := Metric.eventually_nhds_iff_ball.mp hnear_cb
      obtain ⟨r2, hr2, hball2⟩ := Metric.continuousAt_iff.mp hwc (ε * ‖deriv (convLimit P) (Ψ s₀)‖ / 2)
        (by positivity : 0 < ε * ‖deriv (convLimit P) (Ψ s₀)‖ / 2)
      refine ⟨min r1 r2, lt_min hr1 hr2, fun s hs => ?_⟩
      have h1 := hball1 s (lt_of_lt_of_le hs (min_le_left _ _))
      have h2 : ‖w_k k s - w_k k s₀‖ < ε * ‖deriv (convLimit P) (Ψ s₀)‖ / 2 := by
        simpa [dist_eq_norm] using hball2 (lt_of_lt_of_le hs (min_le_right _ _))
      have h3 := hlow_lip (Ψ_k k s) h1.2 (Ψ_k k s₀) hsp₀.1
      rw [(hΨk_spec k hk s h1.1).2.1, hsp₀.2.1, norm_inv] at h3
      have h4 : ‖deriv (convLimit P) (Ψ s₀)‖⁻¹ * ‖w_k k s - w_k k s₀‖ < ε / 2 := by
        rw [inv_mul_lt_iff₀ (norm_pos_iff.mpr hα_ne)]; linarith
      rw [dist_eq_norm]; linarith
    -- Derivative of `w_k k` at `s₀` is `A_k k * r_k k * exp (-s₀) ≠ 0`!
    have hwk_deriv : HasDerivAt (w_k k) (A_k k * (r_k k : ℂ) * Complex.exp (-s₀)) s₀ := by
      have hneg : HasDerivAt (fun u : ℂ => -u) (-1) s₀ := (hasDerivAt_id s₀).neg
      have h1 := ((((Complex.hasDerivAt_exp (-s₀)).comp s₀ hneg).const_mul (r_k k : ℂ)).const_sub (1 : ℂ)).const_mul (A_k k)
      rw [show A_k k * -((r_k k : ℂ) * (Complex.exp (-s₀) * (-1))) = A_k k * (r_k k : ℂ) * Complex.exp (-s₀) by ring] at h1
      exact h1.congr_of_eventuallyEq (Eventually.of_forall fun u => by simp [w_k, Function.comp_def])
    have hwk'_ne : A_k k * (r_k k : ℂ) * Complex.exp (-s₀) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (norm_ne_zero_iff.mp (by rw [hAk_norm k]; exact one_ne_zero))
        (Complex.ofReal_ne_zero.mpr (hrk_Ioo k).1.ne')) (Complex.exp_ne_zero (-s₀))
    have hΨk_ne : ∀ᶠ s in 𝓝[≠] s₀, Ψ_k k s ≠ Ψ_k k s₀ := by
      have hslope_w := hasDerivAt_iff_tendsto_slope.mp hwk_deriv
      filter_upwards [hslope_w.eventually_ne hwk'_ne, nhdsWithin_le_nhds hnear_cb, self_mem_nhdsWithin] with s hsw hnc hsne hEq
      have hweq : w_k k s = w_k k s₀ := by rw [← (hΨk_spec k hk s hnc.1).2.1, ← hsp₀.2.1, hEq]
      simp [slope_def_field, hweq] at hsw
    have hΨk_nhdsWithin : Tendsto (Ψ_k k) (𝓝[≠] s₀) (𝓝[≠] (Ψ_k k s₀)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hΨk_cont.tendsto.mono_left nhdsWithin_le_nhds, hΨk_ne⟩
    have hP_slope : Tendsto (fun z => ((P k).eval z - (P k).eval (Ψ_k k s₀)) / (z - Ψ_k k s₀))
        (𝓝[≠] (Ψ_k k s₀)) (𝓝 ((P k).derivative.eval (Ψ_k k s₀))) :=
      (hasDerivAt_iff_tendsto_slope.mp ((P k).hasDerivAt (Ψ_k k s₀))).congr fun z => by
        simp [slope_def_field, div_eq_inv_mul]
    have hW_slope : Tendsto (fun s => (w_k k s - w_k k s₀) / (s - s₀))
        (𝓝[≠] s₀) (𝓝 (A_k k * (r_k k : ℂ) * Complex.exp (-s₀))) :=
      (hasDerivAt_iff_tendsto_slope.mp hwk_deriv).congr fun s => by
        simp [slope_def_field, div_eq_inv_mul]
    have hq := hW_slope.div (hP_slope.comp hΨk_nhdsWithin) hP'_ne
    have hdΨk : HasDerivAt (Ψ_k k) (A_k k * (r_k k : ℂ) * Complex.exp (-s₀) / (P k).derivative.eval (Ψ_k k s₀)) s₀ := by
      rw [hasDerivAt_iff_tendsto_slope]
      refine hq.congr' ?_
      filter_upwards [self_mem_nhdsWithin, hΨk_ne, nhdsWithin_le_nhds hnear_cb] with s hsne hΨne hnc
      have hweq : w_k k s = (P k).eval (Ψ_k k s) := ((hΨk_spec k hk s hnc.1).2.1).symm
      have hweq0 : w_k k s₀ = (P k).eval (Ψ_k k s₀) := hsp₀.2.1.symm
      simp only [Pi.div_apply, Function.comp_apply, slope_def_field, hweq, hweq0]
      have hsub_s : s - s₀ ≠ 0 := sub_ne_zero.mpr hsne
      have hsub_Ψ : Ψ_k k s - Ψ_k k s₀ ≠ 0 := sub_ne_zero.mpr hΨne
      have hsub_P : (P k).eval (Ψ_k k s) - (P k).eval (Ψ_k k s₀) ≠ 0 := by
        intro h0
        have h1 := hlow_lip (Ψ_k k s) hnc.2 (Ψ_k k s₀) hsp₀.1
        rw [h0, norm_zero, mul_zero] at h1
        exact hsub_Ψ (norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg _)))
      field_simp [hsub_s, hsub_Ψ, hsub_P]
    exact hdΨk.differentiableAt.differentiableWithinAt
  · filter_upwards [hev_contr] with k hk s hs
    exact (hΨk_spec k hk s hs).2.1
  · -- `Ψ_k k 0 = f k ((1 - r_k k) * A_k k)` for all large `k` by uniqueness in `closedBall (Ψ 0) δ`!
    have hbk_lim : Tendsto (fun k => f k (((1 - r_k k : ℝ) : ℂ) * A_k k)) atTop (𝓝 0) := by
      have harg_lim : Tendsto (fun k => ((1 - r_k k : ℝ) : ℂ) * A_k k) atTop (𝓝 0) := by
        have h1 : Tendsto (fun k => ((1 - r_k k : ℝ) : ℂ)) atTop (𝓝 0) := by
          have h0 : Tendsto (fun k => 1 - r_k k) atTop (𝓝 0) := by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hrk_lim
          have hc := (Complex.continuous_ofReal.tendsto 0).comp h0
          rw [Complex.ofReal_zero] at hc; exact hc
        simpa using h1.mul hAk_lim
      have hunif_f := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hflim
        (Metric.closedBall 0 (1 / 2)) (closedBall_subset_ball (by norm_num)) (isCompact_closedBall 0 (1 / 2))
      rw [Metric.tendsto_atTop]; intro ε hε
      have hgc : ContinuousAt g 0 := hg_diff.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
      obtain ⟨r_g, hr_g, hball_g⟩ := Metric.continuousAt_iff.mp hgc (ε / 2) (half_pos hε)
      have hev1 := harg_lim.eventually (Metric.ball_mem_nhds (0 : ℂ) (lt_min hr_g (by norm_num : (0 : ℝ) < 1 / 2)))
      have hev2 := Metric.tendstoUniformlyOn_iff.mp hunif_f (ε / 2) (half_pos hε)
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hev1.and hev2)
      refine ⟨N, fun k hk => ?_⟩
      rcases hN k hk with ⟨harg, hfk⟩
      have harg_cb : ((1 - r_k k : ℝ) : ℂ) * A_k k ∈ Metric.closedBall (0 : ℂ) (1 / 2) :=
        ball_subset_closedBall (Metric.ball_subset_ball (min_le_right _ _) harg)
      have h1 : ‖g (((1 - r_k k : ℝ) : ℂ) * A_k k) - f k (((1 - r_k k : ℝ) : ℂ) * A_k k)‖ < ε / 2 := by
        simpa [dist_eq_norm] using hfk _ harg_cb
      have h2 : ‖g (((1 - r_k k : ℝ) : ℂ) * A_k k)‖ < ε / 2 := by
        simpa [dist_eq_norm, hg0] using hball_g (Metric.ball_subset_ball (min_le_left _ _) harg)
      rw [dist_zero_right]
      calc ‖f k (((1 - r_k k : ℝ) : ℂ) * A_k k)‖
          = ‖g (((1 - r_k k : ℝ) : ℂ) * A_k k) - (g (((1 - r_k k : ℝ) : ℂ) * A_k k) - f k (((1 - r_k k : ℝ) : ℂ) * A_k k))‖ := by ring_nf
        _ ≤ ‖g (((1 - r_k k : ℝ) : ℂ) * A_k k)‖ + ‖g (((1 - r_k k : ℝ) : ℂ) * A_k k) - f k (((1 - r_k k : ℝ) : ℂ) * A_k k)‖ := norm_sub_le _ _
        _ < ε := by linarith
    filter_upwards [hev_contr, hbk_lim.eventually (Metric.ball_mem_nhds (0 : ℂ) hδ_pos)] with k hk hbk
    have h0K : (0 : ℂ) ∈ K_L := Or.inr (mem_closedBall_self (by norm_num))
    have hbk_cb : f k (((1 - r_k k : ℝ) : ℂ) * A_k k) ∈ Metric.closedBall (Ψ 0) δ := by
      rw [hΨ0]; exact ball_subset_closedBall hbk
    have hP_bk : (P k).eval (f k (((1 - r_k k : ℝ) : ℂ) * A_k k)) = w_k k 0 := by
      have harg_B : ((1 - r_k k : ℝ) : ℂ) * A_k k ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [(hrk_Ioo k).2]),
          hAk_norm k, mul_one]; linarith [(hrk_Ioo k).1]
      rw [(hinv k).2.2.2.1 _ harg_B]; dsimp [w_k]; simp [Complex.exp_zero]; ring
    exact ((hΨk_spec k hk 0 h0K).2.2.2 _ hbk_cb hP_bk).symm
  · -- Uniform convergence `Ψ_k → Ψ` on `K_L` from `‖Ψ_k k s - Ψ s‖ ≤ 2 m⁻¹ ‖P_k(Ψ s) - w_k s‖`!
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    have hevP := Metric.tendstoUniformlyOn_iff.mp hunif_P (m * ε / 4) (by positivity)
    have hevw := Metric.tendstoUniformlyOn_iff.mp hunif_w (m * ε / 4) (by positivity)
    filter_upwards [hev_contr, hevP, hevw] with k hk hkP hkw s hs
    have h1 := (hΨk_spec k hk s hs).2.2.1
    have h2 : ‖convLimit P (Ψ s) - (P k).eval (Ψ s)‖ < m * ε / 4 := by
      simpa [dist_eq_norm] using hkP (Ψ s) ⟨s, hs, mem_closedBall_self hδ₁_pos.le⟩
    have h3 : ‖w_lim s - w_k k s‖ < m * ε / 4 := by simpa [dist_eq_norm] using hkw s hs
    rw [hΨ_O₁_F s (hKL_sub hs)] at h2
    have h4 : ‖(P k).eval (Ψ s) - w_k k s‖ < m * ε / 2 := by
      calc ‖(P k).eval (Ψ s) - w_k k s‖
          = ‖((P k).eval (Ψ s) - w_lim s) + (w_lim s - w_k k s)‖ := by ring_nf
        _ ≤ ‖(P k).eval (Ψ s) - w_lim s‖ + ‖w_lim s - w_k k s‖ := norm_add_le _ _
        _ < m * ε / 2 := by rw [norm_sub_rev] at h2; linarith
    rw [dist_eq_norm, norm_sub_rev]
    have h5 : 2 * m⁻¹ * (m * ε / 2) = ε := by field_simp [hm_pos.ne']
    have h6 : 2 * m⁻¹ * ‖(P k).eval (Ψ s) - w_k k s‖ < ε := by
      rw [← h5]; exact mul_lt_mul_of_pos_left h4 (by positivity)
    linarith

/-- Every open complex disc `ball c R` (`R > 0`) has no holes (`HasNoHoles`). -/
lemma hasNoHoles_ball (c : ℂ) {R : ℝ} (hR : 0 < R) : HasNoHoles (Metric.ball c R) := by
  refine ⟨isOpen_ball, ⟨⟨c, mem_ball_self hR⟩, (convex_ball c R).isPreconnected⟩, ?_⟩
  intro W hW_open hW_conn hW_bdd hW_fr z hzW
  have hfr_comp : IsCompact (frontier W) := (hW_bdd.isCompact_closure).of_isClosed_subset isClosed_frontier frontier_subset_closure
  by_cases hfr_ne : (frontier W).Nonempty
  · obtain ⟨wM, hwM_fr, hwM⟩ := hfr_comp.exists_isMaxOn hfr_ne (continuous_norm.comp (continuous_id.sub continuous_const)).continuousOn
    have hlt : ‖wM - c‖ < R := by simpa [mem_ball, dist_eq_norm] using hW_fr hwM_fr
    have hle := Complex.norm_le_of_forall_mem_frontier_norm_le hW_bdd
      (f := fun u : ℂ => u - c) (differentiable_id.sub (differentiable_const c)).diffContOnCl
      (fun u hu => hwM hu) (subset_closure hzW)
    rw [mem_ball, dist_eq_norm]; exact lt_of_le_of_lt hle hlt
  · exfalso
    rw [Set.not_nonempty_iff_eq_empty] at hfr_ne
    have hW_cl : IsClosed W := by
      rw [← closure_subset_iff_isClosed]
      intro x hx; by_contra hnx
      have hmem : x ∈ frontier W := ⟨hx, fun h => hnx (interior_subset h)⟩
      rw [hfr_ne] at hmem; exact hmem
    have hWuniv : W = univ := (isClopen_iff.mp ⟨hW_cl, hW_open⟩).resolve_left hW_conn.nonempty.ne_empty
    obtain ⟨M, hM⟩ := hW_bdd.subset_closedBall (0 : ℂ)
    have hMnn : 0 ≤ M := le_trans (norm_nonneg z) (mem_closedBall_zero_iff.mp (hM hzW))
    have h1 := mem_closedBall_zero_iff.mp (hM (by rw [hWuniv]; exact mem_univ (((M + 1 : ℝ) : ℂ))))
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)] at h1; linarith

/-- Every nonvanishing holomorphic function `g` on a disc `ball c R` (`R > 0`) admits a holomorphic
    logarithm `L` with `exp (L z) = g z` on `ball c R` (and prescribed value `w₀` at `z₀` if `exp w₀ = g z₀`). -/
lemma exists_holomorphic_log_on_ball {c z₀ w₀ : ℂ} {R : ℝ} (hR : 0 < R)
    (hz₀ : z₀ ∈ Metric.ball c R) {g : ℂ → ℂ}
    (hg_diff : DifferentiableOn ℂ g (Metric.ball c R))
    (hg_nz : ∀ z ∈ Metric.ball c R, g z ≠ 0) (hw₀ : Complex.exp w₀ = g z₀) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (Metric.ball c R) ∧
      L z₀ = w₀ ∧ ∀ z ∈ Metric.ball c R, Complex.exp (L z) = g z := by
  have hlog_d : DifferentiableOn ℂ (fun z => deriv g z / g z) (Metric.ball c R) :=
    (hg_diff.deriv isOpen_ball).div hg_diff hg_nz
  obtain ⟨P, hP⟩ := exists_primitive_of_hasNoHoles (hasNoHoles_ball c hR) hlog_d
  let L : ℂ → ℂ := fun z => P z - P z₀ + w₀
  have hL_d : ∀ z ∈ Metric.ball c R, HasDerivAt L (deriv g z / g z) z := fun z hz => by
    simpa [L] using ((hP z hz).sub_const (P z₀)).add_const w₀
  let q : ℂ → ℂ := fun z => g z * Complex.exp (-L z)
  have hq_d : ∀ z ∈ Metric.ball c R, HasDerivAt q 0 z := fun z hz => by
    have h1 := (hg_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have h2 := (hL_d z hz).neg.cexp
    have h3 := h1.mul h2
    convert h3 using 1
    have hnz := hg_nz z hz; field_simp [hnz]; ring
  have hq_const : ∀ z ∈ Metric.ball c R, q z = 1 := fun z hz => by
    have hseg : ∀ t ∈ Set.uIcc (0 : ℝ) 1, z₀ + (t : ℂ) * (z - z₀) ∈ Metric.ball c R := fun t ht => by
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hconv := (convex_ball c R) hz₀ hz (show 0 ≤ 1 - t by linarith [ht.2]) ht.1 (by ring)
      have heq : (1 - t : ℝ) • z₀ + t • z = z₀ + (t : ℂ) * (z - z₀) := by simp [Complex.real_smul]; ring
      rwa [heq] at hconv
    have hder : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun u : ℝ => q (z₀ + (u : ℂ) * (z - z₀))) 0 t := fun t ht => by
      have h1 := hq_d _ (hseg t ht)
      have h2 : HasDerivAt (fun u : ℝ => z₀ + (u : ℂ) * (z - z₀)) (z - z₀) t := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (z - z₀)).const_add z₀
      simpa [Function.comp_def, zero_mul] using h1.comp t h2
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder intervalIntegrable_const
    simp only [intervalIntegral.integral_zero, Complex.ofReal_one, one_mul, add_sub_cancel,
      Complex.ofReal_zero, zero_mul, add_zero] at hftc
    have hqz0 : q z₀ = 1 := by
      dsimp [q, L]; rw [sub_self, zero_add, ← hw₀, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    linear_combination -hftc + hqz0
  refine ⟨L, fun z hz => (hL_d z hz).differentiableAt.differentiableWithinAt, by simp [L], fun z hz => ?_⟩
  have h1 := hq_const z hz
  dsimp [q] at h1
  calc Complex.exp (L z) = (g z * Complex.exp (-L z)) * Complex.exp (L z) := by rw [h1, one_mul]
    _ = g z * (Complex.exp (-L z) * Complex.exp (L z)) := by ring
    _ = g z := by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

/-! ### Part 4: Theorem 1.2 Part 1 Main Theorems (`liminf ∂_in u_d(b_d) ≥ 1`, `q ≥ 1`, `d * D_min(d) → 1`) -/

set_option maxHeartbeats 1600000 in
/-- **Theorem 1.2 Part 1 Core (`thm_1_2_subseq_sharp_lower`, eqs. (eq:ud-lower), (eq:hd-upper), (eq:partial-in-ge1)):**
    Along any normalized first-inverse-unit sequence `P_k` (`d_k → ∞`, `d_k * D(P_k) ≤ J`,
    `f_k → g` locally uniformly on `𝔻`, first singular targets `A_k`), let `A, Ω, F, Ψ` be the
    limiting tract from Proposition 4.4 (`prop_4_4_covering_and_tract`). For EVERY fixed
    `δ ∈ (0, 1 / 4)` and EVERY sequence of levels `r_k ∈ (0, 1)` with `r_k → 1`, setting:
    - `b_k := f k ((1 - r_k) * A_k)`
    - `U_k := connectedComponentIn ((P k)⁻¹' ball (A_k k) (r_k k)) (f k ((1 - r_k / 2) * A_k))`
    - `V_k := connectedComponentIn ((P k)⁻¹' ball (A_k k) δ) (Ψ (Real.log (1 / δ) + 1))`
    - `K_k := (criticalCopies (P k)).filter (· ∈ V_k)`
    there exist uniformizing biholomorphisms `ξ_k : U_k ≃ rightHalfPlane` (for large `k`) such that:
    1. `∀ᶠ k, V_k ⊆ U_k`;
    2. `∀ᶠ k, ∀ z ∈ U_k, 2 * (ξ_k k z).re ≤ (d k : ℝ) * (r_k k / ‖(P k).derivative.eval (b_k k)‖) ^ 2 / ‖z - b_k k‖ ^ 2`;
    3. `∀ᶠ k, Tendsto (fun z => ((((r_k k : ℂ) * A_k k) / ((P k).eval z - (P k).eval (b_k k))) - (1 / 2 : ℂ)) / ξ_k k z) (𝓝[U_k] (b_k k)) (𝓝 1)`;
    4. **`liminf ∂_in u_k(b_k) ≥ 1`**:
       `∀ ε > 0, ∀ᶠ k, 1 - ε ≤ ((K_k.map (fun c => 2 * (ξ_k k c).re)).sum) * (‖(P k).derivative.eval (b_k k)‖ / r_k k)`;
    5. **Target-concentration reciprocal-square lower bound (`eq:partial-in-ge1`):**
       `∀ ε > 0, ∀ᶠ k, 1 - ε ≤ (((d k - 1 : ℕ) : ℝ)⁻¹) * ((K_k.map (fun c => ‖c / (d k : ℂ)‖⁻¹ ^ 2)).sum)`! -/
theorem thm_1_2_subseq_sharp_lower
    (d : ℕ → ℕ) (P : ℕ → ℂ[X]) (f : ℕ → ℂ → ℂ) (A_k c_k : ℕ → ℂ) (g : ℂ → ℂ) (J : ℝ)
    (hJ : 1 ≤ J) (hd2 : ∀ k, 2 ≤ d k) (hd_inf : Tendsto (fun k => (d k : ℝ)) atTop atTop)
    (hnorm : ∀ k, IsNormalized (d k) (P k))
    (hinv : ∀ k, IsFirstInverseBranch (P k) (f k) 1)
    (hsing : ∀ k, IsFirstSingularTarget (P k) (f k) 1 (A_k k) (c_k k))
    (hD_le : ∀ k, (d k : ℝ) * dualSmaleD0 (P k) ≤ J)
    (hflim : TendstoLocallyUniformlyOn f g atTop (Metric.ball 0 1))
    (r_k : ℕ → ℝ) (hrk_Ioo : ∀ k, 0 < r_k k ∧ r_k k < 1) (hrk_lim : Tendsto r_k atTop (𝓝 1))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ14 : δ < 1 / 4) :
    ∃ (A : ℂ) (Ψ : ℂ → ℂ) (ξ_k : ℕ → ℂ → ℂ),
      IsBoundarySingularity g A ∧
      Tendsto A_k atTop (𝓝 A) ∧
      HasNoHoles (convDomain P) ∧
      (0 : ℂ) ∈ convDomain P ∧
      MapsTo g (Metric.ball 0 1) (convDomain P) ∧
      DifferentiableOn ℂ (convLimit P) (convDomain P) ∧
      convLimit P 0 = 0 ∧ deriv (convLimit P) 0 = 1 ∧
      HasTwicePuncturedDiscLifting (convDomain P) (convLimit P) A ∧
      DifferentiableOn ℂ Ψ ({s : ℂ | 0 < s.re} ∪ Metric.ball (0 : ℂ) (1 / 2)) ∧
      MapsTo Ψ {s : ℂ | 0 < s.re} (convDomain P) ∧
      InjOn Ψ {s : ℂ | 0 < s.re} ∧
      (∀ s : ℂ, 0 < s.re → convLimit P (Ψ s) = A * (1 - Complex.exp (-s))) ∧
      (∀ x : ℝ, 0 < x → Ψ (x : ℂ) = g (((1 - Real.exp (-x) : ℝ) : ℂ) * A)) ∧
      Ψ 0 = 0 ∧ ‖deriv Ψ 0‖ = 1 ∧
      let b_k : ℕ → ℂ := fun k => f k (((1 - r_k k : ℝ) : ℂ) * A_k k)
      let p₀_k : ℕ → ℂ := fun k => f k (((1 - r_k k / 2 : ℝ) : ℂ) * A_k k)
      let U_k : ℕ → Set ℂ := fun k => connectedComponentIn ((P k).eval ⁻¹' Metric.ball (A_k k) (r_k k)) (p₀_k k)
      let V_k : ℕ → Set ℂ := fun k => connectedComponentIn ((P k).eval ⁻¹' Metric.ball (A_k k) δ) (Ψ (Real.log (1 / δ) + 1))
      let K_k : ℕ → Multiset ℂ := fun k => (criticalCopies (P k)).filter (fun c => c ∈ V_k k)
      (∀ᶠ k in atTop, HasNoHoles (U_k k) ∧ DifferentiableOn ℂ (ξ_k k) (U_k k) ∧
        BijOn (ξ_k k) (U_k k) rightHalfPlane ∧
        V_k k ⊆ U_k k ∧
        Tendsto (fun z => ((((r_k k : ℂ) * A_k k) / ((P k).eval z - (P k).eval (b_k k))) - (1 / 2 : ℂ)) / ξ_k k z)
          (𝓝[U_k k] (b_k k)) (𝓝 1) ∧
        (∀ z ∈ U_k k, 2 * (ξ_k k z).re ≤ (d k : ℝ) * (r_k k / ‖(P k).derivative.eval (b_k k)‖) ^ 2 / ‖z - b_k k‖ ^ 2)) ∧
      (∀ ε > 0, ∀ᶠ k in atTop,
        1 - ε ≤ (((K_k k).map (fun c => 2 * (ξ_k k c).re)).sum) * (‖(P k).derivative.eval (b_k k)‖ / r_k k)) ∧
      (∀ ε > 0, ∀ᶠ k in atTop,
        1 - ε ≤ (((d k - 1 : ℕ) : ℝ)⁻¹) * (((K_k k).map (fun c => ‖c / (d k : ℂ)‖⁻¹ ^ 2)).sum)) := by
  -- Step 1: Extract `A, Ω, F, Ψ` from Proposition 4.4 and `A_k → A` from Proposition 4.2 + 4.3!
  obtain ⟨A, hA_S, hnoHoles, h0_dom, hg_maps, hF_diff, hF0, hdF0, hlift,
    Ψ, hΨ_diff, hΨ_maps, hΨ_inj, hΨ_F, hΨ_real, hΨ0, hdΨ0⟩ :=
    prop_4_4_covering_and_tract d P f g J hJ hd2 hd_inf hnorm hinv hD_le hflim
  have hA_uniq := (prop_4_3_unique_boundary_singularity d P f g J hJ hd2 hd_inf hnorm hinv hD_le hflim).choose_spec.2
  -- Wait: use `hA_S` directly: `prop_4_3` gives `∃ A', IsBoundarySingularity g A' ∧ ∀ B, IsBoundarySingularity g B → B = A'`!
  obtain ⟨A', hA'_S, hA'_uniq⟩ := prop_4_3_unique_boundary_singularity d P f g J hJ hd2 hd_inf hnorm hinv hD_le hflim
  have hA_eq_A' : A = A' := hA'_uniq A hA_S
  have hAk_lim : Tendsto A_k atTop (𝓝 A) := by
    rw [Metric.tendsto_atTop]; intro ε hε; by_contra hnot; push_neg at hnot
    let bad : ℕ → ℕ := Nat.rec (hnot 0).choose (fun _ prev => (hnot (prev + 1)).choose)
    have hbad_strict : StrictMono bad := strictMono_nat_of_lt_succ fun n => by
      change bad n < (hnot (bad n + 1)).choose; have := (hnot (bad n + 1)).choose_spec.1; omega
    obtain ⟨B, _, τ, hτ_mono, hBlim⟩ := (isCompact_sphere (0 : ℂ) 1).tendsto_subseq
      (fun n => by simpa [mem_sphere_zero_iff_norm] using (hsing (bad n)).1)
    have hflim_sub : TendstoLocallyUniformlyOn (f ∘ bad ∘ τ) g atTop (Metric.ball 0 1) := by
      intro u hu x hx
      obtain ⟨t, ht, htu⟩ := hflim u hu x hx
      exact ⟨t, ht, (hbad_strict.comp hτ_mono).tendsto_atTop.eventually htu⟩
    have h42s := prop_4_2_nontangential_escape (d ∘ bad ∘ τ) (P ∘ bad ∘ τ) (f ∘ bad ∘ τ) g J (by linarith)
      (fun m => hd2 _) (hd_inf.comp (hbad_strict.comp hτ_mono).tendsto_atTop) (fun m => hnorm _)
      (fun m => hinv _) (fun m => hD_le _) hflim_sub
    have hBS := h42s.2.2 (A_k ∘ bad ∘ τ) (c_k ∘ bad ∘ τ) B (fun m => hsing _) hBlim
    have hBA : B = A := (hA'_uniq B hBS).trans hA_eq_A'.symm
    rw [hBA] at hBlim
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hBlim ε hε
    have hge : ε ≤ dist (A_k (bad (τ M))) A := by
      cases h : τ M with
      | zero => exact (hnot 0).choose_spec.2
      | succ m => exact (hnot (bad m + 1)).choose_spec.2
    exact not_lt_of_ge hge (hM M le_rfl)
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) :=
    hflim.differentiableOn (Eventually.of_forall fun k => (hinv k).2.1) isOpen_ball
  have hg0 : g 0 = 0 := tendsto_nhds_unique (hflim.tendsto_at (mem_ball_self zero_lt_one))
    (by simp_rw [(hinv _).2.2.1]; exact tendsto_const_nhds)
  have hF_lim_Ω : TendstoLocallyUniformlyOn (fun k z => (P k).eval z) (convLimit P) atTop (convDomain P) :=
    (tendstoLocallyUniformlyOn_convOpen P).mono (connectedComponentIn_subset (convOpen P) 0)
  have hF'_lim_Ω : TendstoLocallyUniformlyOn (fun k z => (P k).derivative.eval z) (deriv (convLimit P)) atTop (convDomain P) := by
    have h1 := hF_lim_Ω.deriv (Eventually.of_forall fun k => (P k).differentiable.differentiableOn) hnoHoles.1
    have heq_fn : (deriv ∘ fun k x => (P k).eval x) = fun k => (P k).derivative.eval := by
      funext k z; exact ((P k).hasDerivAt z).deriv
    rwa [heq_fn] at h1
  have hg_inv : ∀ w ∈ Metric.ball (0 : ℂ) 1, convLimit P (g w) = w := fun w hw => by
    have hlim1 : Tendsto (fun k => (P k).eval (f k w)) atTop (𝓝 w) := by
      simp_rw [(hinv _).2.2.2.1 w hw]; exact tendsto_const_nhds
    obtain ⟨r_g, hr_g, hcb_g⟩ : ∃ r_g > 0, Metric.closedBall (g w) r_g ⊆ convDomain P := by
      obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp hnoHoles.1 (g w) (hg_maps hw)
      exact ⟨r / 2, half_pos hr, (closedBall_subset_ball (half_lt_self hr)).trans hb⟩
    have hunif := (tendstoLocallyUniformlyOn_iff_forall_isCompact hnoHoles.1).mp hF_lim_Ω _ hcb_g (isCompact_closedBall _ _)
    have hlim2 : Tendsto (fun k => (P k).eval (f k w)) atTop (𝓝 (convLimit P (g w))) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨δc, hδc, hballc⟩ := Metric.continuousAt_iff.mp
        (hF_diff.continuousOn.continuousAt (hnoHoles.1.mem_nhds (hg_maps hw))) (ε / 2) (half_pos hε)
      have hev1 := (hflim.tendsto_at hw).eventually (Metric.ball_mem_nhds (g w) (lt_min hδc hr_g))
      have hev2 := Metric.tendstoUniformlyOn_iff.mp hunif (ε / 2) (half_pos hε)
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hev1.and hev2)
      refine ⟨N, fun k hk => ?_⟩
      rcases hN k hk with ⟨hfk, hPk⟩
      have h1 : ‖convLimit P (f k w) - (P k).eval (f k w)‖ < ε / 2 := by
        simpa [dist_eq_norm] using hPk (f k w) (ball_subset_closedBall (Metric.ball_subset_ball (min_le_right _ _) hfk))
      have h2 : ‖convLimit P (f k w) - convLimit P (g w)‖ < ε / 2 := by
        simpa [dist_eq_norm] using hballc (Metric.ball_subset_ball (min_le_left _ _) hfk)
      rw [dist_eq_norm]
      calc ‖(P k).eval (f k w) - convLimit P (g w)‖
          = ‖((P k).eval (f k w) - convLimit P (f k w)) + (convLimit P (f k w) - convLimit P (g w))‖ := by ring_nf
        _ ≤ ‖(P k).eval (f k w) - convLimit P (f k w)‖ + ‖convLimit P (f k w) - convLimit P (g w)‖ := norm_add_le _ _
        _ < ε := by rw [norm_sub_rev] at h1; linarith
    exact tendsto_nhds_unique hlim2 hlim1
  -- Step 2: Uniformize `U_k` via `exists_tangentDisc_unit_uniformization` (Part 1)!
  let b_k : ℕ → ℂ := fun k => f k (((1 - r_k k : ℝ) : ℂ) * A_k k)
  let p₀_k : ℕ → ℂ := fun k => f k (((1 - r_k k / 2 : ℝ) : ℂ) * A_k k)
  let U_k : ℕ → Set ℂ := fun k => connectedComponentIn ((P k).eval ⁻¹' Metric.ball (A_k k) (r_k k)) (p₀_k k)
  set S : ℝ := Real.log (1 / δ)
  have hS_pos : 0 < S := Real.log_pos (by rw [one_div]; exact (one_lt_inv₀ hδ0).mpr (by linarith))
  have hexp_negS : Real.exp (-S) = δ := by
    dsimp [S]; rw [Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]
  let V_k : ℕ → Set ℂ := fun k => connectedComponentIn ((P k).eval ⁻¹' Metric.ball (A_k k) δ) (Ψ (S + 1))
  let K_k : ℕ → Multiset ℂ := fun k => (criticalCopies (P k)).filter (fun c => c ∈ V_k k)
  -- `b_k → 0` and `(P k)'(b_k) → 1`!
  have hbk_lim : Tendsto b_k atTop (𝓝 0) := by
    have harg : Tendsto (fun k => ((1 - r_k k : ℝ) : ℂ) * A_k k) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k => ((1 - r_k k : ℝ) : ℂ)) atTop (𝓝 0) := by
        have h0 : Tendsto (fun k => 1 - r_k k) atTop (𝓝 0) := by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hrk_lim
        have hc := (Complex.continuous_ofReal.tendsto 0).comp h0
        rw [Complex.ofReal_zero] at hc; exact hc
      simpa using h1.mul hAk_lim
    have hunif_f := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hflim
      (Metric.closedBall 0 (1 / 2)) (closedBall_subset_ball (by norm_num)) (isCompact_closedBall 0 (1 / 2))
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨δg, hδg, hballg⟩ := Metric.continuousAt_iff.mp
      (hg_diff.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))) (ε / 2) (half_pos hε)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      ((harg.eventually (Metric.ball_mem_nhds 0 (lt_min hδg (by norm_num : (0 : ℝ) < 1 / 2)))).and
       (Metric.tendstoUniformlyOn_iff.mp hunif_f (ε / 2) (half_pos hε)))
    refine ⟨N, fun k hk => ?_⟩
    rcases hN k hk with ⟨ha, hf⟩
    have h1 : ‖g (((1 - r_k k : ℝ) : ℂ) * A_k k) - b_k k‖ < ε / 2 := by
      simpa [b_k, dist_eq_norm] using hf _ (ball_subset_closedBall (Metric.ball_subset_ball (min_le_right _ _) ha))
    have h2 : ‖g (((1 - r_k k : ℝ) : ℂ) * A_k k)‖ < ε / 2 := by
      simpa [dist_eq_norm, hg0] using hballg (Metric.ball_subset_ball (min_le_left _ _) ha)
    rw [dist_zero_right]
    calc ‖b_k k‖ = ‖g (((1 - r_k k : ℝ) : ℂ) * A_k k) - (g (((1 - r_k k : ℝ) : ℂ) * A_k k) - b_k k)‖ := by ring_nf
      _ ≤ ‖g (((1 - r_k k : ℝ) : ℂ) * A_k k)‖ + ‖g (((1 - r_k k : ℝ) : ℂ) * A_k k) - b_k k‖ := norm_sub_le _ _
      _ < ε := by linarith
  have hP'bk_lim : Tendsto (fun k => (P k).derivative.eval (b_k k)) atTop (𝓝 1) := by
    obtain ⟨r0, hr0, hcb0⟩ : ∃ r0 > 0, Metric.closedBall (0 : ℂ) r0 ⊆ convDomain P := by
      obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp hnoHoles.1 0 h0_dom
      exact ⟨r / 2, half_pos hr, (closedBall_subset_ball (half_lt_self hr)).trans hb⟩
    have hunif := (tendstoLocallyUniformlyOn_iff_forall_isCompact hnoHoles.1).mp hF'_lim_Ω _ hcb0 (isCompact_closedBall 0 r0)
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨δc, hδc, hballc⟩ := Metric.continuousAt_iff.mp
      ((hF_diff.analyticOnNhd hnoHoles.1).deriv.continuousOn.continuousAt (hnoHoles.1.mem_nhds h0_dom)) (ε / 2) (half_pos hε)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      ((hbk_lim.eventually (Metric.ball_mem_nhds 0 (lt_min hδc hr0))).and
       (Metric.tendstoUniformlyOn_iff.mp hunif (ε / 2) (half_pos hε)))
    refine ⟨N, fun k hk => ?_⟩
    rcases hN k hk with ⟨hb, hP'⟩
    have h1 : ‖deriv (convLimit P) (b_k k) - (P k).derivative.eval (b_k k)‖ < ε / 2 := by
      simpa [dist_eq_norm] using hP' (b_k k) (ball_subset_closedBall (Metric.ball_subset_ball (min_le_right _ _) hb))
    have h2 : ‖deriv (convLimit P) (b_k k) - 1‖ < ε / 2 := by
      simpa [dist_eq_norm, hdF0] using hballc (Metric.ball_subset_ball (min_le_left _ _) hb)
    rw [dist_eq_norm]
    calc ‖(P k).derivative.eval (b_k k) - 1‖
        = ‖((P k).derivative.eval (b_k k) - deriv (convLimit P) (b_k k)) + (deriv (convLimit P) (b_k k) - 1)‖ := by ring_nf
      _ ≤ ‖(P k).derivative.eval (b_k k) - deriv (convLimit P) (b_k k)‖ + ‖deriv (convLimit P) (b_k k) - 1‖ := norm_add_le _ _
      _ < ε := by rw [norm_sub_rev] at h1; linarith
  -- Construct `ξ_k k` on `U_k k` for every `k` where `(P k)'(b_k k) ≠ 0` (true for ALL `k` since `b_k ∈ f k '' ball 0 1`!)!
  have hP'bk_ne : ∀ k, (P k).derivative.eval (b_k k) ≠ 0 := fun k => by
    have hwB : ((1 - r_k k : ℝ) : ℂ) * A_k k ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [(hrk_Ioo k).2]),
        (hsing k).1, mul_one]; linarith [(hrk_Ioo k).1]
    have h1 := ((P k).hasDerivAt (b_k k)).comp (((1 - r_k k : ℝ) : ℂ) * A_k k)
      (((hinv k).2.1.differentiableAt (isOpen_ball.mem_nhds hwB)).hasDerivAt)
    have hid : HasDerivAt (fun u => (P k).eval (f k u)) 1 (((1 - r_k k : ℝ) : ℂ) * A_k k) :=
      (hasDerivAt_id _).congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_ball.mem_nhds hwB) (hinv k).2.2.2.1)
    have hmul := h1.unique hid
    exact fun h0 => by rw [h0, zero_mul] at hmul; exact zero_ne_one hmul
  have hex_ξ : ∀ k, HasNoHoles (U_k k) ∧
      ∃ ξ : ℂ → ℂ, DifferentiableOn ℂ ξ (U_k k) ∧ BijOn ξ (U_k k) rightHalfPlane ∧
        Tendsto (fun z => ((((r_k k : ℂ) * A_k k) / ((P k).eval z - (P k).eval (b_k k))) - (1 / 2 : ℂ)) / ξ z)
          (𝓝[U_k k] (b_k k)) (𝓝 1) ∧
        ∀ z ∈ U_k k, 2 * (ξ z).re ≤ (d k : ℝ) * (r_k k / ‖(P k).derivative.eval (b_k k)‖) ^ 2 / ‖z - b_k k‖ ^ 2 := by
    intro k
    let Q := normalizePoly (P k) (b_k k)
    have hQ : IsNormalized (d k) Q := (affine_invariance (d k) (hd2 k) (P k) (hnorm k).1 (b_k k) (hP'bk_ne k)).1
    let α := (P k).derivative.eval (b_k k)
    have hα_ne : α ≠ 0 := hP'bk_ne k
    let v := (r_k k : ℂ) * A_k k / α
    have hv_norm : ‖v‖ = r_k k / ‖α‖ := by
      dsimp [v]; rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hrk_Ioo k).1.le, (hsing k).1, mul_one]
    have hv_pos : 0 < ‖v‖ := by rw [hv_norm]; exact div_pos (hrk_Ioo k).1 (norm_pos_iff.mpr hα_ne)
    have hP_bk : (P k).eval (b_k k) = ((1 - r_k k : ℝ) : ℂ) * A_k k := (hinv k).2.2.2.1 _ (by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [(hrk_Ioo k).2]),
        (hsing k).1, mul_one]; linarith [(hrk_Ioo k).1])
    have hQ_eval : ∀ w : ℂ, Q.eval w = ((P k).eval (b_k k + w) - ((1 - r_k k : ℝ) : ℂ) * A_k k) / α := fun w => by
      dsimp [Q, normalizePoly, α]; simp [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_comp, hP_bk, div_eq_inv_mul, add_comm]
    have hpre_iff : ∀ w : ℂ, Q.eval w ∈ tangentDisc v 1 ↔ (P k).eval (b_k k + w) ∈ Metric.ball (A_k k) (r_k k) := fun w => by
      rw [tangentDisc, mem_setOf_eq, mem_ball, dist_eq_norm, hQ_eval w]
      have hsub : ((P k).eval (b_k k + w) - ((1 - r_k k : ℝ) : ℂ) * A_k k) / α - (1 : ℝ) * v =
          ((P k).eval (b_k k + w) - A_k k) / α := by
        dsimp [v]; push_cast; field_simp [hα_ne]; ring
      rw [hsub, norm_div, one_mul, hv_norm, div_lt_div_iff_of_pos_right (norm_pos_iff.mpr hα_ne)]
    have hp₀_ball : (P k).eval (p₀_k k) ∈ Metric.ball (A_k k) (r_k k) := by
      have hwB : ((1 - r_k k / 2 : ℝ) : ℂ) * A_k k ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [(hrk_Ioo k).2]),
          (hsing k).1, mul_one]; linarith [(hrk_Ioo k).1]
      rw [(hinv k).2.2.2.1 _ hwB, mem_ball, dist_eq_norm]
      have hsub : ((1 - r_k k / 2 : ℝ) : ℂ) * A_k k - A_k k = -(((r_k k / 2 : ℝ) : ℂ) * A_k k) := by push_cast; ring
      rw [hsub, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (half_pos (hrk_Ioo k).1).le, (hsing k).1, mul_one]
      exact half_lt_self (hrk_Ioo k).1
    let loc : ℂ → ℂ := fun u => f k (((1 - r_k k : ℝ) : ℂ) * A_k k + α * u) - b_k k
    have hloc_maps : MapsTo (fun u : ℂ => ((1 - r_k k : ℝ) : ℂ) * A_k k + α * u) (Metric.ball 0 ‖v‖) (Metric.ball 0 1) := fun u hu => by
      rw [mem_ball_zero_iff] at hu ⊢
      have h1 : ‖α * u‖ < r_k k := by
        rw [hv_norm] at hu; rw [norm_mul]; exact (lt_div_iff₀' (norm_pos_iff.mpr hα_ne)).mp hu
      have h2 : ‖((1 - r_k k : ℝ) : ℂ) * A_k k‖ = 1 - r_k k := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [(hrk_Ioo k).2]), (hsing k).1, mul_one]
      exact lt_of_le_of_lt (norm_add_le _ _) (by linarith)
    have hloc_diff : DifferentiableOn ℂ loc (Metric.ball 0 ‖v‖) :=
      ((hinv k).2.1.comp ((differentiableOn_const _).add ((differentiableOn_const α).mul differentiableOn_id)) hloc_maps).sub
        (differentiableOn_const _)
    have hloc0 : loc 0 = 0 := by simp [loc, b_k]
    have hloc_inv : ∀ u ∈ Metric.ball (0 : ℂ) ‖v‖, Q.eval (loc u) = u := fun u hu => by
      rw [hQ_eval]; dsimp [loc]; rw [add_sub_cancel, (hinv k).2.2.2.1 _ (hloc_maps hu), add_sub_cancel_left, mul_div_cancel_left₀ _ hα_ne]
    -- Translation equivalence between `U_Q := connectedComponentIn (Q⁻¹' tangentDisc v 1) (p₀_k k - b_k k)` and `U_k k`!
    let U_Q : Set ℂ := connectedComponentIn (Q.eval ⁻¹' tangentDisc v 1) (p₀_k k - b_k k)
    have htrans_eq : ∀ z : ℂ, z ∈ U_k k ↔ z - b_k k ∈ U_Q := by
      have himg : (fun w : ℂ => b_k k + w) '' U_Q = U_k k := by
        let hhomeo : Homeomorph ℂ ℂ := Homeomorph.addLeft (b_k k)
        have hpre : hhomeo '' (Q.eval ⁻¹' tangentDisc v 1) = (P k).eval ⁻¹' Metric.ball (A_k k) (r_k k) := by
          ext z; simp only [mem_image, mem_preimage, hhomeo, Homeomorph.coe_addLeft]
          exact ⟨fun ⟨w, hw, hzw⟩ => by rw [← hzw]; exact (hpre_iff w).mp hw,
                 fun hz => ⟨z - b_k k, (hpre_iff _).mpr (by simpa [add_sub_cancel] using hz), add_sub_cancel _ _⟩⟩
        have hcc := hhomeo.image_connectedComponentIn (s := Q.eval ⁻¹' tangentDisc v 1)
          ((hpre_iff (p₀_k k - b_k k)).mpr (by simpa [add_sub_cancel] using hp₀_ball))
        rw [hpre] at hcc
        change (fun w : ℂ => b_k k + w) '' U_Q =
          connectedComponentIn ((P k).eval ⁻¹' Metric.ball (A_k k) (r_k k)) (b_k k + (p₀_k k - b_k k)) at hcc
        rwa [add_sub_cancel] at hcc
      intro z; rw [← himg]; simp only [mem_image]
      exact ⟨fun ⟨w, hw, hzw⟩ => by rwa [← hzw, add_sub_cancel_left], fun hz => ⟨z - b_k k, hz, add_sub_cancel _ _⟩⟩
    have hloc_in : ∀ t : ℝ, 0 < t → t * ‖v‖ < ‖v‖ → t < 2 → loc ((t : ℂ) * v) ∈ U_Q := by
      intro t ht0 htv _
      have ht1 : t < 1 := by nlinarith
      let γ : ℝ → ℂ := fun s => loc ((s : ℂ) * v)
      have hγ_cont : ContinuousOn γ (Set.Icc (min t (1 / 2)) (max t (1 / 2))) :=
        hloc_diff.continuousOn.comp ((Complex.continuous_ofReal).mul continuous_const).continuousOn (fun s hs => by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_trans (le_min ht0.le (by norm_num)) hs.1)]
          have hs1 : s < 1 := lt_of_le_of_lt hs.2 (max_lt ht1 (by norm_num))
          nlinarith)
      have hγ_pre : γ '' Set.Icc (min t (1 / 2)) (max t (1 / 2)) ⊆ Q.eval ⁻¹' tangentDisc v 1 := by
        rintro _ ⟨s, hs, rfl⟩
        have hs0 : 0 < s := lt_of_lt_of_le (lt_min ht0 (by norm_num)) hs.1
        have hs1 : s < 1 := lt_of_le_of_lt hs.2 (max_lt ht1 (by norm_num))
        have hsv_B : (s : ℂ) * v ∈ Metric.ball (0 : ℂ) ‖v‖ := by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le]; nlinarith
        change Q.eval (loc ((s : ℂ) * v)) ∈ tangentDisc v 1
        rw [hloc_inv _ hsv_B, tangentDisc, mem_setOf_eq]
        have hsub : (s : ℂ) * v - (1 : ℝ) * v = -(((1 - s : ℝ) : ℂ) * v) := by push_cast; ring
        rw [hsub, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), one_mul]; nlinarith
      have hγ_half : γ (1 / 2) = p₀_k k - b_k k := by
        dsimp [γ, loc, v, p₀_k]; congr 2; push_cast; field_simp [hα_ne]; ring
      have hsub_UQ := ((convex_Icc (min t (1 / 2)) (max t (1 / 2))).isPreconnected.image γ hγ_cont).subset_connectedComponentIn
        ⟨1 / 2, ⟨min_le_right _ _, le_max_right _ _⟩, hγ_half⟩ hγ_pre
      exact hsub_UQ ⟨t, ⟨min_le_left _ _, le_max_left _ _⟩, rfl⟩
    obtain ⟨hUQ_noHoles, ξ_Q, hξQ_diff, hξQ_bij, hξQ_asymp, hξQ_bd⟩ :=
      exists_tangentDisc_unit_uniformization (hd2 k) hQ hv_pos
        ((hpre_iff (p₀_k k - b_k k)).mpr (by simpa [add_sub_cancel] using hp₀_ball))
        hv_pos hloc_diff hloc0 hloc_inv hloc_in
    let ξ : ℂ → ℂ := fun z => ξ_Q (z - b_k k)
    have hUk_noHoles : HasNoHoles (U_k k) := by
      have hsub_eq : (fun z : ℂ => z - b_k k) ⁻¹' U_Q = U_k k := Set.ext fun z => (htrans_eq z).symm
      rw [← hsub_eq]
      refine ⟨hUQ_noHoles.1.preimage (continuous_id.sub continuous_const), ?_, ?_⟩
      · have himg : (fun w : ℂ => w + b_k k) '' U_Q = (fun z : ℂ => z - b_k k) ⁻¹' U_Q := by
          ext z; simp only [mem_image, mem_preimage]
          exact ⟨fun ⟨w, hw, hzw⟩ => by rwa [← hzw, add_sub_cancel_right], fun hz => ⟨z - b_k k, hz, sub_add_cancel _ _⟩⟩
        rw [← himg]; exact hUQ_noHoles.2.1.image _ (continuous_id.add continuous_const).continuousOn
      · intro W hW_open hW_conn hW_bdd hW_fr z hzW
        let W' : Set ℂ := (fun u : ℂ => u - b_k k) '' W
        have hW'_open : IsOpen W' := (Homeomorph.subRight (b_k k)).isOpenMap W hW_open
        have hW'_conn : IsConnected W' := hW_conn.image _ (continuous_id.sub continuous_const).continuousOn
        have hW'_bdd : Bornology.IsBounded W' := by
          obtain ⟨R, hR⟩ := hW_bdd.subset_closedBall (0 : ℂ)
          exact (isBounded_closedBall (x := (0 : ℂ)) (r := max R 0 + ‖b_k k‖)).subset (by
            rintro _ ⟨u, hu, rfl⟩; rw [mem_closedBall_zero_iff]
            have h1 := (mem_closedBall_zero_iff.mp (hR hu)).trans (le_max_left R 0)
            exact (norm_sub_le u (b_k k)).trans (by linarith))
        have hW'_fr : frontier W' ⊆ U_Q := by
          have hfr_eq : frontier W' = (fun u : ℂ => u - b_k k) '' frontier W :=
            (Homeomorph.subRight (b_k k)).image_frontier W |>.symm
          rw [hfr_eq]; rintro _ ⟨u, hu, rfl⟩; exact hW_fr hu
        exact hUQ_noHoles.2.2 W' hW'_open hW'_conn hW'_bdd hW'_fr ⟨z, hzW, rfl⟩
    refine ⟨hUk_noHoles, ξ, hξQ_diff.comp (differentiableOn_id.sub (differentiableOn_const _)) (fun z hz => (htrans_eq z).mp hz),
      ?_, ?_, ?_⟩
    · refine ⟨fun z hz => hξQ_bij.mapsTo ((htrans_eq z).mp hz),
        fun z₁ hz₁ z₂ hz₂ heq => sub_left_inj.mp (hξQ_bij.injOn ((htrans_eq z₁).mp hz₁) ((htrans_eq z₂).mp hz₂) heq),
        fun W hW => ?_⟩
      obtain ⟨w, hw, rfl⟩ := hξQ_bij.surjOn hW
      exact ⟨w + b_k k, (htrans_eq _).mpr (by simpa [add_sub_cancel_right] using hw), by simp [ξ]⟩
    · have hmap : Tendsto (fun z : ℂ => z - b_k k) (𝓝[U_k k] (b_k k)) (𝓝[U_Q] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨by
          have hsub_t : Tendsto (fun z : ℂ => z - b_k k) (𝓝 (b_k k)) (𝓝 (b_k k - b_k k)) :=
            (continuous_id.sub continuous_const).tendsto (b_k k)
          rw [sub_self] at hsub_t
          exact hsub_t.mono_left nhdsWithin_le_nhds,
          Filter.eventually_of_mem self_mem_nhdsWithin (fun z hz => (htrans_eq z).mp hz)⟩
      refine (hξQ_asymp.comp hmap).congr fun z => ?_
      simp only [Function.comp_apply, ξ]
      congr 2; rw [hQ_eval, add_sub_cancel, hP_bk]; dsimp [v]; field_simp [hα_ne]
    · intro z hz
      have h1 := hξQ_bd (z - b_k k) ((htrans_eq z).mp hz)
      have hd_pos : (0 : ℝ) < (d k : ℝ) := Nat.cast_pos.mpr (by have := hd2 k; omega)
      rw [div_le_iff₀ hd_pos, hv_norm] at h1
      have hrew : (r_k k / ‖α‖) ^ 2 / ‖z - b_k k‖ ^ 2 * (d k : ℝ) = (d k : ℝ) * (r_k k / ‖α‖) ^ 2 / ‖z - b_k k‖ ^ 2 := by ring
      linarith
  choose hUk_noHoles ξ_k hξk_diff hξk_bij hξk_asymp hξk_bd using hex_ξ
  -- Step 3: For EVERY fixed `x > S`, prove `liminf_{k → ∞} u_k(Ψ_k x) ≥ log(sinh(x - S) / (x - S))` via Carathéodory + Blaschke!
  -- First show `V_k k ⊆ U_k k` eventually (using a single `L₀ := S + 2`)!
  have hVk_sub_Uk : ∀ᶠ k in atTop, V_k k ⊆ U_k k := by
    obtain ⟨Ψ_k0, hΨk0_diff, hΨk0_eq, hΨk0_0, hΨk0_lim⟩ :=
      transfer_tract_tangent_disc P f A_k r_k g A Ψ (L := S + 2) (by linarith)
        hnoHoles h0_dom hg_maps hg_inv hg_diff hg0 hΨ_diff hΨ_maps hΨ_F hΨ_real hΨ0 hA_S.1
        hinv hflim hAk_lim (fun k => (hsing k).1) hrk_lim hrk_Ioo
    -- Pick `r_y > 0` so `closedBall (Ψ (S + 1)) r_y ⊆ convDomain P` and `‖F z - A‖ < δ` on it!
    have hy0_Ω : Ψ (S + 1) ∈ convDomain P := hΨ_maps (by simp; linarith)
    have hFy0_δ : ‖convLimit P (Ψ (S + 1)) - A‖ < δ := by
      rw [hΨ_F (S + 1) (by simp; linarith)]
      have hsub : A * (1 - Complex.exp (-((S + 1 : ℝ) : ℂ))) - A = -A * Complex.exp (-((S + 1 : ℝ) : ℂ)) := by ring
      rw [show ((S : ℂ) + 1) = ((S + 1 : ℝ) : ℂ) by push_cast; rfl, hsub, norm_mul, norm_neg, hA_S.1, one_mul,
        Complex.norm_exp, Complex.neg_re, Complex.ofReal_re, ← hexp_negS]
      exact Real.exp_lt_exp.mpr (by linarith)
    obtain ⟨r_y, hr_y, hcb_yΩ, hcb_yδ⟩ : ∃ r_y > 0, Metric.closedBall (Ψ (S + 1)) r_y ⊆ convDomain P ∧
        ∀ z ∈ Metric.closedBall (Ψ (S + 1)) r_y, ‖convLimit P z - A‖ < (‖convLimit P (Ψ (S + 1)) - A‖ + δ) / 2 := by
      obtain ⟨r1, hr1, hb1⟩ := Metric.isOpen_iff.mp hnoHoles.1 (Ψ (S + 1)) hy0_Ω
      obtain ⟨r2, hr2, hb2⟩ := Metric.continuousAt_iff.mp
        ((continuous_norm.comp (continuous_id.sub (continuous_const (y := A)))).continuousAt.comp
          (hF_diff.continuousOn.continuousAt (hnoHoles.1.mem_nhds hy0_Ω)))
        ((δ - ‖convLimit P (Ψ (S + 1)) - A‖) / 2) (by linarith)
      let r_y : ℝ := min (r1 / 2) (r2 / 2)
      refine ⟨r_y, lt_min (half_pos hr1) (half_pos hr2),
        (closedBall_subset_ball (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr1))).trans hb1, fun z hz => ?_⟩
      have h1 := hb2 (lt_of_le_of_lt (mem_closedBall.mp hz) (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr2)))
      dsimp only [Function.comp_apply] at h1
      have h2 := (abs_lt.mp (by simpa [Real.dist_eq] using h1)).2; linarith
    have hunif_y := (tendstoLocallyUniformlyOn_iff_forall_isCompact hnoHoles.1).mp hF_lim_Ω _ hcb_yΩ (isCompact_closedBall _ _)
    set gap : ℝ := (δ - ‖convLimit P (Ψ (S + 1)) - A‖) / 2
    have hgap : 0 < gap := by dsimp [gap]; linarith
    have hS1_in_KL : ((S + 1 : ℝ) : ℂ) ∈ Metric.closedBall ((S + 2 : ℝ) : ℂ) (S + 2) ∪ Metric.closedBall 0 (1 / 8) :=
      Or.inl (by rw [mem_closedBall, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; rw [abs_of_neg (by linarith)]; linarith)
    filter_upwards [hΨk0_diff, hΨk0_eq, hΨk0_0,
      Metric.tendstoUniformlyOn_iff.mp hΨk0_lim r_y hr_y,
      Metric.tendstoUniformlyOn_iff.mp hunif_y (gap / 2) (half_pos hgap),
      (Metric.tendsto_atTop.mp hAk_lim) (gap / 2) (half_pos hgap) |> Filter.eventually_atTop.mpr,
      hrk_lim.eventually (Ioi_mem_nhds (by linarith : δ < 1))] with k hdiff hpeq h0eq hΨclose hPclose hAclose hrk_gt
    -- `Ψ_k0 k (S + 1) ∈ U_k k` AND `Ψ_k0 k (S + 1) ∈ V_k k`!
    have hball_Vk : Metric.closedBall (Ψ (S + 1)) r_y ⊆ (P k).eval ⁻¹' Metric.ball (A_k k) δ := fun z hz => by
      rw [mem_preimage, mem_ball, dist_eq_norm]
      have h1 := hcb_yδ z hz
      have h2 : ‖convLimit P z - (P k).eval z‖ < gap / 2 := by simpa [dist_eq_norm] using hPclose z hz
      have h3 : ‖A_k k - A‖ < gap / 2 := by simpa [dist_eq_norm] using hAclose
      calc ‖(P k).eval z - A_k k‖
          = ‖((P k).eval z - convLimit P z) + (convLimit P z - A) + (A - A_k k)‖ := by ring_nf
        _ ≤ ‖((P k).eval z - convLimit P z) + (convLimit P z - A)‖ + ‖A - A_k k‖ := norm_add_le _ _
        _ ≤ ‖(P k).eval z - convLimit P z‖ + ‖convLimit P z - A‖ + ‖A - A_k k‖ := by linarith [norm_add_le ((P k).eval z - convLimit P z) (convLimit P z - A)]
        _ < δ := by rw [norm_sub_rev] at h2; rw [norm_sub_rev] at h3; dsimp [gap] at *; linarith
    have hball_in_Vk : Metric.closedBall (Ψ (S + 1)) r_y ⊆ V_k k :=
      (convex_closedBall (Ψ (S + 1)) r_y).isPreconnected.subset_connectedComponentIn (mem_closedBall_self hr_y.le) hball_Vk
    have hΨS1_Vk : Ψ_k0 k (S + 1) ∈ V_k k := hball_in_Vk (by
      have h1 := hΨclose ((S + 1 : ℝ) : ℂ) hS1_in_KL
      have hS1_eq : ((S + 1 : ℝ) : ℂ) = (S : ℂ) + 1 := by push_cast; rfl
      rw [hS1_eq] at h1
      rw [mem_closedBall, dist_comm]; exact h1.le)
    -- Show `Ψ_k0 k (S + 1) ∈ U_k k` by connecting along `t ∈ (0, S + 1]` to `f k ((1 - r_k e^{-t}) A_k) ∈ U_k k`!
    have hΨS1_Uk : Ψ_k0 k (S + 1) ∈ U_k k := by
      -- For small `t > 0`, `Ψ_k0 k t = f k ((1 - r_k e^{-t}) A_k) ∈ U_k k` (since `Ψ_k0 k 0 = b_k k = f k ((1 - r_k) A_k)` and `P_k` is locally injective at `b_k k`!)!
      have hleft := ((P k).hasStrictDerivAt (b_k k)).eventually_left_inverse (hP'bk_ne k)
      obtain ⟨δ_b, hδ_b, hb_inv⟩ := Metric.eventually_nhds_iff_ball.mp hleft
      have hΨc0 : ContinuousAt (fun t : ℝ => Ψ_k0 k (t : ℂ)) 0 :=
        ContinuousAt.comp (g := Ψ_k0 k) (f := fun t : ℝ => (t : ℂ))
          (hdiff.continuousOn.continuousAt ((isOpen_ball.union isOpen_ball).mem_nhds
            (by rw [Complex.ofReal_zero]; exact Or.inr (mem_ball_self (by norm_num)))))
          Complex.continuous_ofReal.continuousAt
      have hfc0 : ContinuousAt (fun t : ℝ => f k (((1 - r_k k * Real.exp (-t) : ℝ) : ℂ) * A_k k)) 0 := by
        have hwB : ((1 - r_k k : ℝ) : ℂ) * A_k k ∈ Metric.ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [(hrk_Ioo k).2]),
            (hsing k).1, mul_one]; linarith [(hrk_Ioo k).1]
        have h1 : ContinuousAt (fun t : ℝ => ((1 - r_k k * Real.exp (-t) : ℝ) : ℂ) * A_k k) 0 := by fun_prop
        exact ((hinv k).2.1.continuousOn.continuousAt (isOpen_ball.mem_nhds (by simpa using hwB))).comp (by simpa using h1)
      have hmem_Ψ : ∀ᶠ t : ℝ in 𝓝 0, Ψ_k0 k (t : ℂ) ∈ Metric.ball (b_k k) δ_b :=
        hΨc0.tendsto.eventually (by rw [Complex.ofReal_zero, h0eq]; exact Metric.ball_mem_nhds (b_k k) hδ_b)
      have hmem_f : ∀ᶠ t : ℝ in 𝓝 0, f k (((1 - r_k k * Real.exp (-t) : ℝ) : ℂ) * A_k k) ∈ Metric.ball (b_k k) δ_b :=
        hfc0.tendsto.eventually (by
          change Metric.ball (b_k k) δ_b ∈ 𝓝 (f k (((1 - r_k k * Real.exp (-0) : ℝ) : ℂ) * A_k k))
          rw [neg_zero, Real.exp_zero, mul_one]
          exact Metric.ball_mem_nhds (b_k k) hδ_b)
      have hmem_Ψ' : ∀ᶠ t : ℝ in 𝓝[>] 0, Ψ_k0 k (t : ℂ) ∈ Metric.ball (b_k k) δ_b := nhdsWithin_le_nhds hmem_Ψ
      have hmem_f' : ∀ᶠ t : ℝ in 𝓝[>] 0, f k (((1 - r_k k * Real.exp (-t) : ℝ) : ℂ) * A_k k) ∈ Metric.ball (b_k k) δ_b := nhdsWithin_le_nhds hmem_f
      obtain ⟨t₀, ⟨htΨ, htf⟩, ht0_pos, ht0_lt⟩ :=
        ((hmem_Ψ'.and hmem_f').and
          (Ioo_mem_nhdsGT (lt_min (by linarith : (0 : ℝ) < S + 1) (by norm_num : (0 : ℝ) < 1 / 8)))).exists
      have ht0_eq : Ψ_k0 k (t₀ : ℂ) = f k (((1 - r_k k * Real.exp (-t₀) : ℝ) : ℂ) * A_k k) := by
        have e1 := hb_inv _ htΨ
        have e2 := hb_inv _ htf
        have hP1 : (P k).eval (Ψ_k0 k (t₀ : ℂ)) = ((1 - r_k k * Real.exp (-t₀) : ℝ) : ℂ) * A_k k := by
          rw [hpeq (t₀ : ℂ) (Or.inr (by rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg ht0_pos.le]; exact (lt_of_lt_of_le ht0_lt (min_le_right _ _)).le)),
            ← Complex.ofReal_neg, ← Complex.ofReal_exp]; push_cast; ring
        have hP2 : (P k).eval (f k (((1 - r_k k * Real.exp (-t₀) : ℝ) : ℂ) * A_k k)) = ((1 - r_k k * Real.exp (-t₀) : ℝ) : ℂ) * A_k k :=
          (hinv k).2.2.2.1 _ (by
            rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by
              have : Real.exp (-t₀) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
              nlinarith [(hrk_Ioo k).1, (hrk_Ioo k).2]), (hsing k).1, mul_one]
            have : 0 < Real.exp (-t₀) := Real.exp_pos _; nlinarith [(hrk_Ioo k).1])
        rw [← e1, ← e2, hP1, hP2]
      have ht0_Uk : Ψ_k0 k (t₀ : ℂ) ∈ U_k k := by
        rw [ht0_eq]
        set α₀ : ℝ := 1 - r_k k * Real.exp (-t₀)
        have hα₀_Ioo : 1 - r_k k < α₀ ∧ α₀ < 1 := by
          have h1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht0_pos)
          have h2 := Real.exp_pos (-t₀)
          dsimp [α₀]; constructor <;> nlinarith [(hrk_Ioo k).1, (hrk_Ioo k).2]
        let γ : ℝ → ℂ := fun s => f k ((s : ℂ) * A_k k)
        have hγ_c : ContinuousOn γ (Set.Icc (min α₀ (1 - r_k k / 2)) (max α₀ (1 - r_k k / 2))) :=
          (hinv k).2.1.continuousOn.comp ((Complex.continuous_ofReal).mul continuous_const).continuousOn (fun s hs => by
            rw [mem_ball_zero_iff, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (le_trans (le_min (by linarith [(hrk_Ioo k).2]) (by linarith [(hrk_Ioo k).2])) hs.1),
              (hsing k).1, mul_one]
            exact lt_of_le_of_lt hs.2 (max_lt hα₀_Ioo.2 (by linarith [(hrk_Ioo k).1])))
        have hγ_pre : γ '' Set.Icc (min α₀ (1 - r_k k / 2)) (max α₀ (1 - r_k k / 2)) ⊆ (P k).eval ⁻¹' Metric.ball (A_k k) (r_k k) := by
          rintro _ ⟨s, hs, rfl⟩
          have hs_lo : 1 - r_k k < s := lt_of_lt_of_le (lt_min hα₀_Ioo.1 (by linarith [(hrk_Ioo k).1])) hs.1
          have hs_hi : s < 1 := lt_of_le_of_lt hs.2 (max_lt hα₀_Ioo.2 (by linarith [(hrk_Ioo k).1]))
          change (P k).eval (f k ((s : ℂ) * A_k k)) ∈ Metric.ball (A_k k) (r_k k)
          rw [(hinv k).2.2.2.1 _ (by rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [(hrk_Ioo k).2]), (hsing k).1, mul_one]; exact hs_hi),
            mem_ball, dist_eq_norm]
          have hsub : (s : ℂ) * A_k k - A_k k = -(((1 - s : ℝ) : ℂ) * A_k k) := by push_cast; ring
          rw [hsub, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), (hsing k).1, mul_one]; linarith
        exact ((convex_Icc _ _).isPreconnected.image γ hγ_c).subset_connectedComponentIn
          ⟨1 - r_k k / 2, ⟨min_le_right _ _, le_max_right _ _⟩, rfl⟩ hγ_pre ⟨α₀, ⟨min_le_left _ _, le_max_left _ _⟩, rfl⟩
      -- Connect `t₀` to `S + 1` via `t ↦ Ψ_k0 k t` inside `(P k)⁻¹' ball (A_k k) (r_k k)`!
      have ht0_le_S1 : t₀ ≤ S + 1 := (lt_of_lt_of_le ht0_lt (min_le_left _ _)).le
      have hseg_c : ContinuousOn (fun t : ℝ => Ψ_k0 k (t : ℂ)) (Set.Icc t₀ (S + 1)) :=
        hdiff.continuousOn.comp Complex.continuous_ofReal.continuousOn (fun t ht => Or.inl (by
          rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]))
      have hseg_pre : (fun t : ℝ => Ψ_k0 k (t : ℂ)) '' Set.Icc t₀ (S + 1) ⊆ (P k).eval ⁻¹' Metric.ball (A_k k) (r_k k) := by
        rintro _ ⟨t, ht, rfl⟩
        have ht_KL : (t : ℂ) ∈ Metric.closedBall ((S + 2 : ℝ) : ℂ) (S + 2) ∪ Metric.closedBall 0 (1 / 8) :=
          Or.inl (by rw [mem_closedBall, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith [ht.1, ht.2])
        rw [mem_preimage, mem_ball, dist_eq_norm]
        rw [hpeq (t : ℂ) ht_KL]
        have hsub : A_k k * (1 - (r_k k : ℂ) * Complex.exp (-(t : ℂ))) - A_k k =
            -A_k k * ((r_k k : ℂ) * Complex.exp (-(t : ℂ))) := by ring
        rw [hsub, norm_mul, norm_neg, (hsing k).1, one_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hrk_Ioo k).1.le,
          ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        have : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith [ht.1])
        nlinarith [(hrk_Ioo k).1]
      have heq_cc : U_k k = connectedComponentIn ((P k).eval ⁻¹' Metric.ball (A_k k) (r_k k)) (Ψ_k0 k (t₀ : ℂ)) :=
        connectedComponentIn_eq ht0_Uk
      rw [heq_cc]
      have hmem := ((convex_Icc t₀ (S + 1)).isPreconnected.image (fun t : ℝ => Ψ_k0 k (t : ℂ)) hseg_c).subset_connectedComponentIn
        ⟨t₀, ⟨le_rfl, ht0_le_S1⟩, rfl⟩ hseg_pre ⟨S + 1, ⟨ht0_le_S1, le_rfl⟩, rfl⟩
      dsimp only at hmem
      have hS1_eq : ((S + 1 : ℝ) : ℂ) = (S : ℂ) + 1 := by push_cast; rfl
      rwa [hS1_eq] at hmem
    -- Since `V_k k ⊆ (P k)⁻¹' ball (A_k k) (r_k k)` (as `δ < r_k k`) and `Ψ_k0 k (S + 1) ∈ V_k k ∩ U_k k`, `V_k k ⊆ U_k k`!
    have hVk_pre : V_k k ⊆ (P k).eval ⁻¹' Metric.ball (A_k k) (r_k k) :=
      (connectedComponentIn_subset _ _).trans (Set.preimage_mono (Metric.ball_subset_ball (Set.mem_Ioi.mp hrk_gt).le))
    have heq_cc : U_k k = connectedComponentIn ((P k).eval ⁻¹' Metric.ball (A_k k) (r_k k)) (Ψ_k0 k (S + 1)) :=
      connectedComponentIn_eq hΨS1_Uk
    rw [heq_cc]
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hΨS1_Vk hVk_pre
  -- Step 4: Main sharp lower bound `∀ x > S, ∀ L > x, ∀ ε > 0, ∀ᶠ k, (1 - x/(2L)) * (log(sinh(x-S)/(x-S)) / x) - ε ≤ ∑_{c ∈ K_k} 2 (ξ_k c).re`!
  have hsum_lower : ∀ x : ℝ, S < x → ∀ L : ℝ, x < L → ∀ ε > 0,
      ∀ᶠ k in atTop,
        (1 - x / (2 * L)) * (Real.log (Real.sinh (x - S) / (x - S)) / x) - ε ≤
        ((K_k k).map (fun c => 2 * (ξ_k k c).re)).sum := by
    intro x hxS L hLx ε hε
    have hx0 : 0 < x := lt_trans hS_pos hxS
    have hL0 : 0 < L := lt_trans hx0 hLx
    set y₀ : ℂ := Ψ (x : ℂ)
    have hy₀_Ω : y₀ ∈ convDomain P := hΨ_maps (by simp [hx0])
    have hx_mem_Ψ : (x : ℂ) ∈ {s : ℂ | 0 < s.re} ∪ Metric.ball (0 : ℂ) (1 / 2) := Or.inl (by simp [hx0])
    have hdFy₀_ne : deriv (convLimit P) y₀ ≠ 0 := fun h0 => by
      have hFd := (hF_diff.differentiableAt (hnoHoles.1.mem_nhds hy₀_Ω)).hasDerivAt
      have hΨd := (hΨ_diff.differentiableAt (((isOpen_lt continuous_const Complex.continuous_re).union isOpen_ball).mem_nhds hx_mem_Ψ)).hasDerivAt
      have hev : (fun s => convLimit P (Ψ s)) =ᶠ[𝓝 (x : ℂ)] (fun s => A * (1 - Complex.exp (-s))) :=
        Filter.eventually_of_mem ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp [hx0])) hΨ_F
      have h1 : HasDerivAt (fun s => A * (1 - Complex.exp (-s))) (A * Complex.exp (-(x : ℂ))) (x : ℂ) := by
        have hneg : HasDerivAt (fun u : ℂ => -u) (-1) (x : ℂ) := (hasDerivAt_id (x : ℂ)).neg
        have hce := (((Complex.hasDerivAt_exp (-(x : ℂ))).comp (x : ℂ) hneg).const_sub (1 : ℂ)).const_mul A
        rw [show A * -(Complex.exp (-(x : ℂ)) * (-1)) = A * Complex.exp (-(x : ℂ)) by ring] at hce
        exact hce.congr_of_eventuallyEq (Eventually.of_forall fun u => by simp [Function.comp_def])
      have heq := ((hFd.comp (x : ℂ) hΨd).congr_of_eventuallyEq hev.symm).unique h1
      rw [h0, zero_mul] at heq
      exact mul_ne_zero (norm_ne_zero_iff.mp (by rw [hA_S.1]; exact one_ne_zero)) (Complex.exp_ne_zero _) heq.symm
    have hdΨx_norm : ‖deriv Ψ (x : ℂ)‖ = Real.exp (-x) / ‖deriv (convLimit P) y₀‖ := by
      have hFd := (hF_diff.differentiableAt (hnoHoles.1.mem_nhds hy₀_Ω)).hasDerivAt
      have hΨd := (hΨ_diff.differentiableAt (((isOpen_lt continuous_const Complex.continuous_re).union isOpen_ball).mem_nhds hx_mem_Ψ)).hasDerivAt
      have hev : (fun s => convLimit P (Ψ s)) =ᶠ[𝓝 (x : ℂ)] (fun s => A * (1 - Complex.exp (-s))) :=
        Filter.eventually_of_mem ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp [hx0])) hΨ_F
      have h1 : HasDerivAt (fun s => A * (1 - Complex.exp (-s))) (A * Complex.exp (-(x : ℂ))) (x : ℂ) := by
        have hneg : HasDerivAt (fun u : ℂ => -u) (-1) (x : ℂ) := (hasDerivAt_id (x : ℂ)).neg
        have hce := (((Complex.hasDerivAt_exp (-(x : ℂ))).comp (x : ℂ) hneg).const_sub (1 : ℂ)).const_mul A
        rw [show A * -(Complex.exp (-(x : ℂ)) * (-1)) = A * Complex.exp (-(x : ℂ)) by ring] at hce
        exact hce.congr_of_eventuallyEq (Eventually.of_forall fun u => by simp [Function.comp_def])
      have heq := congrArg norm (((hFd.comp (x : ℂ) hΨd).congr_of_eventuallyEq hev.symm).unique h1)
      rw [norm_mul, norm_mul, hA_S.1, one_mul, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re] at heq
      exact eq_div_of_mul_eq (norm_ne_zero_iff.mpr hdFy₀_ne) (by linarith)
    -- Step 4a: Show `V_k k = connectedComponentIn ((P k)⁻¹' ball (A_k k) δ) y₀` eventually!
    have hVk_eq_y0 : ∀ᶠ k in atTop, V_k k = connectedComponentIn ((P k).eval ⁻¹' Metric.ball (A_k k) δ) y₀ := by
      let seg : Set ℂ := (fun t : ℝ => Ψ (t : ℂ)) '' Set.Icc (min (S + 1) x) (max (S + 1) x)
      have hseg_comp : IsCompact seg := (isCompact_Icc).image_of_continuousOn
        ((hΨ_diff.continuousOn.mono fun s hs => Or.inl hs).comp Complex.continuous_ofReal.continuousOn (fun t ht => by
          change 0 < ((t : ℂ)).re; simp; linarith [lt_min (show 0 < S + 1 by linarith) hx0, ht.1]))
      have hseg_sub : seg ⊆ convDomain P := by
        rintro _ ⟨t, ht, rfl⟩; exact hΨ_maps (by simp; linarith [lt_min (show 0 < S + 1 by linarith) hx0, ht.1])
      have hseg_max : ∀ z ∈ seg, ‖convLimit P z - A‖ ≤ Real.exp (-min (S + 1) x) := by
        rintro _ ⟨t, ht, rfl⟩
        rw [hΨ_F (t : ℂ) (by simp; linarith [lt_min (show 0 < S + 1 by linarith) hx0, ht.1])]
        have hsub : A * (1 - Complex.exp (-(t : ℂ))) - A = -A * Complex.exp (-(t : ℂ)) := by ring
        rw [hsub, norm_mul, norm_neg, hA_S.1, one_mul, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]
        exact Real.exp_le_exp.mpr (by linarith [ht.1])
      set gap_seg : ℝ := (δ - Real.exp (-min (S + 1) x)) / 2
      have hgap : 0 < gap_seg := by
        dsimp [gap_seg]
        rw [← hexp_negS]; linarith [Real.exp_lt_exp.mpr (show -min (S + 1) x < -S by linarith [lt_min (show S < S + 1 by linarith) hxS])]
      have hunif := (tendstoLocallyUniformlyOn_iff_forall_isCompact hnoHoles.1).mp hF_lim_Ω seg hseg_sub hseg_comp
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif (gap_seg / 2) (half_pos hgap),
        Filter.eventually_atTop.mpr ((Metric.tendsto_atTop.mp hAk_lim) (gap_seg / 2) (half_pos hgap))] with k hkP hkA
      have hseg_pre : seg ⊆ (P k).eval ⁻¹' Metric.ball (A_k k) δ := fun z hz => by
        rw [mem_preimage, mem_ball, dist_eq_norm]
        have h1 := hseg_max z hz
        have h2 : ‖convLimit P z - (P k).eval z‖ < gap_seg / 2 := by simpa [dist_eq_norm] using hkP z hz
        have h3 : ‖A_k k - A‖ < gap_seg / 2 := by simpa [dist_eq_norm] using hkA
        calc ‖(P k).eval z - A_k k‖
            = ‖((P k).eval z - convLimit P z) + (convLimit P z - A) + (A - A_k k)‖ := by ring_nf
          _ ≤ ‖((P k).eval z - convLimit P z) + (convLimit P z - A)‖ + ‖A - A_k k‖ := norm_add_le _ _
          _ ≤ ‖(P k).eval z - convLimit P z‖ + ‖convLimit P z - A‖ + ‖A - A_k k‖ := by linarith [norm_add_le ((P k).eval z - convLimit P z) (convLimit P z - A)]
          _ < δ := by rw [norm_sub_rev] at h2; rw [norm_sub_rev] at h3; dsimp [gap_seg] at *; linarith
      have hseg_conn : IsPreconnected seg :=
        (convex_Icc _ _).isPreconnected.image (fun t : ℝ => Ψ (t : ℂ))
          ((hΨ_diff.continuousOn.mono fun s hs => Or.inl hs).comp Complex.continuous_ofReal.continuousOn (fun t ht => by
            change 0 < ((t : ℂ)).re; simp; linarith [lt_min (show 0 < S + 1 by linarith) hx0, ht.1]))
      have hy0_in : y₀ ∈ V_k k := hseg_conn.subset_connectedComponentIn
        ⟨S + 1, ⟨min_le_left _ _, le_max_left _ _⟩, by push_cast; rfl⟩ hseg_pre ⟨x, ⟨min_le_right _ _, le_max_right _ _⟩, rfl⟩
      exact connectedComponentIn_eq hy0_in
    -- Step 4b: Carathéodory Kernel Theorem on `V_k` vs `T_S := Ψ '' {Re s > S}` at basepoint `y₀ = Ψ x`!
    let T_S : Set ℂ := Ψ '' {s : ℂ | S < s.re}
    -- Explicit biholomorphism `ψT : 𝔻 ≃ T_S` with `ψT 0 = y₀` and `deriv ψT 0 = RT := 2 * (x - S) * exp (-x) / ‖deriv F y₀‖`!
    set RT : ℝ := 2 * (x - S) * ‖deriv Ψ (x : ℂ)‖
    have hRT_pos : 0 < RT := by dsimp [RT]; rw [hdΨx_norm]; positivity
    have hdΨx_ne : deriv Ψ (x : ℂ) ≠ 0 := norm_pos_iff.mp (by rw [hdΨx_norm]; positivity)
    set u_rot : ℂ := star (deriv Ψ (x : ℂ)) / (‖deriv Ψ (x : ℂ)‖ : ℂ)
    have hu_rot_norm : ‖u_rot‖ = 1 := by
      dsimp [u_rot]; rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr hdΨx_ne)]
    let M_S : ℂ → ℂ := fun ζ => (x : ℂ) + ((2 * (x - S) : ℝ) : ℂ) * (u_rot * ζ) / (1 - u_rot * ζ)
    have hMS_den : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, 1 - u_rot * ζ ≠ 0 := fun ζ hζ h0 => by
      have : u_rot * ζ = 1 := (sub_eq_zero.mp h0).symm
      have hn := congrArg norm this; rw [norm_mul, hu_rot_norm, one_mul, norm_one] at hn
      exact (lt_irrefl 1) (hn ▸ mem_ball_zero_iff.mp hζ)
    have hMS_bij : BijOn M_S (Metric.ball 0 1) {s : ℂ | S < s.re} := by
      refine ⟨fun ζ hζ => ?_, fun ζ₁ hζ₁ ζ₂ hζ₂ heq => ?_, fun s hs => ?_⟩
      · change S < (M_S ζ).re
        have hrew : M_S ζ = (S : ℂ) + ((x - S : ℝ) : ℂ) * ((1 + u_rot * ζ) / (1 - u_rot * ζ)) := by
          dsimp [M_S]; field_simp [hMS_den ζ hζ]; push_cast; ring
        rw [hrew, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, cayley_poisson_re_eq (by simp : ‖(1 : ℂ)‖ = 1) (hMS_den ζ hζ)]
        have hlt : ‖u_rot * ζ‖ < 1 := by rw [norm_mul, hu_rot_norm, one_mul]; exact mem_ball_zero_iff.mp hζ
        have hnum : 0 < 1 - ‖u_rot * ζ‖ ^ 2 := by nlinarith [norm_nonneg (u_rot * ζ)]
        have hden : 0 < ‖1 - u_rot * ζ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (hMS_den ζ hζ))
        have hxS' : 0 < x - S := sub_pos.mpr hxS
        have : 0 < (x - S) * ((1 - ‖u_rot * ζ‖ ^ 2) / ‖1 - u_rot * ζ‖ ^ 2) := by positivity
        linarith
      · have h1 := add_left_cancel heq
        have h1' : ((2 * (x - S) : ℝ) : ℂ) * ((u_rot * ζ₁) / (1 - u_rot * ζ₁)) =
            ((2 * (x - S) : ℝ) : ℂ) * ((u_rot * ζ₂) / (1 - u_rot * ζ₂)) := by
          simpa [mul_div_assoc] using h1
        have h2 := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (by linarith : 2 * (x - S) ≠ 0)) h1'
        have h3 : (u_rot * ζ₁) * (1 - u_rot * ζ₂) = (u_rot * ζ₂) * (1 - u_rot * ζ₁) :=
          (div_eq_div_iff (hMS_den ζ₁ hζ₁) (hMS_den ζ₂ hζ₂)).mp h2
        have h4 : u_rot * ζ₁ = u_rot * ζ₂ := by linear_combination h3
        exact mul_left_cancel₀ (norm_ne_zero_iff.mp (by rw [hu_rot_norm]; exact one_ne_zero)) h4
      · -- Inverse `ζ = u_rot⁻¹ * (s - x) / (s + x - 2 S)`!
        have hs_re : S < s.re := hs
        have hden : s + ((x - 2 * S : ℝ) : ℂ) ≠ 0 := fun h0 => by
          have := congrArg Complex.re h0; simp at this; linarith
        let w : ℂ := (s - (x : ℂ)) / (s + ((x - 2 * S : ℝ) : ℂ))
        have hw_lt1 : ‖w‖ < 1 := by
          dsimp [w]; rw [norm_div, div_lt_one (norm_pos_iff.mpr hden)]
          have hsq : ‖s + ((x - 2 * S : ℝ) : ℂ)‖ ^ 2 - ‖s - (x : ℂ)‖ ^ 2 = 4 * (x - S) * (s.re - S) := by
            simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
              Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, add_zero, sub_zero]; ring
          have hpos : 0 < 4 * (x - S) * (s.re - S) := by nlinarith
          nlinarith [norm_nonneg (s + ((x - 2 * S : ℝ) : ℂ)), norm_nonneg (s - (x : ℂ))]
        refine ⟨u_rot⁻¹ * w, by rw [mem_ball_zero_iff, norm_mul, norm_inv, hu_rot_norm, inv_one, one_mul]; exact hw_lt1, ?_⟩
        dsimp [M_S]
        have huw : u_rot * (u_rot⁻¹ * w) = w := by
          rw [← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mp (by rw [hu_rot_norm]; exact one_ne_zero)), one_mul]
        rw [huw]
        have h1mw_eq : 1 - w = ((2 * (x - S) : ℝ) : ℂ) / (s + ((x - 2 * S : ℝ) : ℂ)) := by
          dsimp [w]; field_simp [hden]; push_cast; ring
        have h2xS_ne : ((2 * (x - S) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
        rw [h1mw_eq]; dsimp [w]; field_simp [hden, h2xS_ne]; push_cast; ring
    let ψT : ℂ → ℂ := fun ζ => Ψ (M_S ζ)
    have hMS_diff : DifferentiableOn ℂ M_S (Metric.ball 0 1) :=
      (differentiableOn_const _).add (((differentiableOn_const _).mul ((differentiableOn_const u_rot).mul differentiableOn_id)).div
        ((differentiableOn_const 1).sub ((differentiableOn_const u_rot).mul differentiableOn_id)) hMS_den)
    have hψT_diff : DifferentiableOn ℂ ψT (Metric.ball 0 1) :=
      hΨ_diff.comp hMS_diff (fun ζ hζ => Or.inl (lt_trans hS_pos (hMS_bij.mapsTo hζ)))
    have hψT_bij : BijOn ψT (Metric.ball 0 1) T_S := by
      refine ⟨fun ζ hζ => ⟨M_S ζ, hMS_bij.mapsTo hζ, rfl⟩,
        fun ζ₁ hζ₁ ζ₂ hζ₂ heq => hMS_bij.injOn hζ₁ hζ₂ (hΨ_inj (lt_trans hS_pos (hMS_bij.mapsTo hζ₁))
          (lt_trans hS_pos (hMS_bij.mapsTo hζ₂)) heq),
        fun z hz => by rcases hz with ⟨s, hs, rfl⟩; obtain ⟨ζ, hζ, rfl⟩ := hMS_bij.surjOn hs; exact ⟨ζ, hζ, rfl⟩⟩
    have hψT0 : ψT 0 = y₀ := by simp [ψT, M_S, y₀]
    have hdψT0 : deriv ψT 0 = (RT : ℂ) := by
      have hMd : HasDerivAt M_S (((2 * (x - S) : ℝ) : ℂ) * u_rot) 0 := by
        have hnum : HasDerivAt (fun ζ : ℂ => ((2 * (x - S) : ℝ) : ℂ) * (u_rot * ζ)) (((2 * (x - S) : ℝ) : ℂ) * u_rot) 0 := by
          simpa using ((hasDerivAt_id (0 : ℂ)).const_mul u_rot).const_mul ((2 * (x - S) : ℝ) : ℂ)
        have hden : HasDerivAt (fun ζ : ℂ => 1 - u_rot * ζ) (-u_rot) 0 := by
          simpa using ((hasDerivAt_id (0 : ℂ)).const_mul u_rot).const_sub (1 : ℂ)
        have hq := (hnum.div hden (by simp)).const_add (x : ℂ)
        convert hq using 1; simp
      have hM0 : M_S 0 = (x : ℂ) := by simp [M_S]
      have hΨd : HasDerivAt Ψ (deriv Ψ (x : ℂ)) (M_S 0) := by
        rw [hM0]; exact (hΨ_diff.differentiableAt (((isOpen_lt continuous_const Complex.continuous_re).union isOpen_ball).mem_nhds hx_mem_Ψ)).hasDerivAt
      have hcomp := hΨd.comp (0 : ℂ) hMd
      rw [show deriv ψT 0 = deriv Ψ (x : ℂ) * (((2 * (x - S) : ℝ) : ℂ) * u_rot) from hcomp.deriv]
      dsimp [u_rot, RT]
      have hprod : deriv Ψ (x : ℂ) * (starRingEnd ℂ) (deriv Ψ (x : ℂ)) = (‖deriv Ψ (x : ℂ)‖ ^ 2 : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
      have hnorm_ne : (‖deriv Ψ (x : ℂ)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hdΨx_ne)
      field_simp [hnorm_ne]; push_cast; linear_combination (2 * (x - S) : ℂ) * hprod
    have hTS_open : IsOpen T_S := by
      rw [Metric.isOpen_iff]; intro z hz
      obtain ⟨ζ, hζ, rfl⟩ := hψT_bij.surjOn hz
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_ball ζ hζ
      have hd_ne := deriv_ne_zero_of_injOn isOpen_ball hψT_diff hψT_bij.injOn ζ hζ
      have hk := koebe_quarter_general hr (hψT_diff.mono hball) (hψT_bij.injOn.mono hball)
      exact ⟨r * ‖deriv ψT ζ‖ / 4, by positivity, hk.trans ((image_mono hball).trans hψT_bij.mapsTo.image_subset)⟩
    -- Inverse `φT : T_S → 𝔻` of `ψT` (holomorphic since `ψT` is injective holomorphic on `ball 0 1`!)
    let φT : ℂ → ℂ := Function.invFunOn ψT (Metric.ball 0 1)
    have hφT_maps : MapsTo φT T_S (Metric.ball 0 1) := fun z hz => Function.invFunOn_mem (hψT_bij.surjOn hz)
    have hψTφT : ∀ z ∈ T_S, ψT (φT z) = z := fun z hz => hψT_bij.invOn_invFunOn.2 hz
    have hφTψT : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, φT (ψT ζ) = ζ := fun ζ hζ =>
      hψT_bij.injOn (hφT_maps (hψT_bij.mapsTo hζ)) hζ (hψTφT _ (hψT_bij.mapsTo hζ))
    have hφT_bij : BijOn φT T_S (Metric.ball 0 1) :=
      ⟨hφT_maps, fun z₁ hz₁ z₂ hz₂ heq => by rw [← hψTφT z₁ hz₁, ← hψTφT z₂ hz₂, heq],
        fun ζ hζ => ⟨ψT ζ, hψT_bij.mapsTo hζ, hφTψT ζ hζ⟩⟩
    have hφT_diff : DifferentiableOn ℂ φT T_S := by
      intro z hz
      set ζ := φT z
      have hζB : ζ ∈ Metric.ball (0 : ℂ) 1 := hφT_bij.mapsTo hz
      have hd_ne : deriv ψT ζ ≠ 0 := deriv_ne_zero_of_injOn isOpen_ball hψT_diff hψT_bij.injOn ζ hζB
      have hsd : HasStrictDerivAt ψT (deriv ψT ζ) ζ := (hψT_diff.analyticAt (isOpen_ball.mem_nhds hζB)).hasStrictDerivAt
      let hsf := hsd.hasStrictFDerivAt_equiv hd_ne
      let e := hsf.toOpenPartialHomeomorph ψT
      have hζ_src : ζ ∈ e.source := hsf.mem_toOpenPartialHomeomorph_source
      have hζz : ψT ζ = z := hψTφT z hz
      have hz_tgt : z ∈ e.target := by rw [← hζz]; exact e.map_source hζ_src
      have he_symm_z : e.symm z = ζ := by rw [← hζz]; exact e.left_inv hζ_src
      have hcont_symm : ContinuousAt e.symm z := (e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hz_tgt))
      have hev_inB : ∀ᶠ w in 𝓝 z, e.symm w ∈ Metric.ball (0 : ℂ) 1 :=
        hcont_symm.tendsto.eventually (by rw [he_symm_z]; exact isOpen_ball.mem_nhds hζB)
      have hev : φT =ᶠ[𝓝 z] e.symm := by
        filter_upwards [e.open_target.mem_nhds hz_tgt, hev_inB] with w hw1 hwB
        have h1 : ψT (e.symm w) = w := e.right_inv hw1
        calc φT w = φT (ψT (e.symm w)) := by rw [h1]
          _ = e.symm w := hφTψT _ hwB
      have hsymm_d : HasStrictDerivAt e.symm (deriv ψT ζ)⁻¹ z := by
        rw [← hζz]; exact hsd.to_localInverse hd_ne
      exact (hsymm_d.hasDerivAt.congr_of_eventuallyEq hev).differentiableAt.differentiableWithinAt
    -- Pick `r₀ > 0` with `closedBall y₀ r₀ ⊆ T_S`, so eventually `ball y₀ r₀ ⊆ V_k k`, `V_k k = cc(y₀)`, `V_k k ⊆ U_k k`!
    obtain ⟨r₀, hr₀, hcb_r0_TS⟩ : ∃ r₀ > 0, Metric.closedBall y₀ r₀ ⊆ T_S := by
      obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp hTS_open y₀ ⟨x, hxS, rfl⟩
      exact ⟨r / 2, half_pos hr, (closedBall_subset_ball (half_lt_self hr)).trans hb⟩
    have hTS_sub_Ω : T_S ⊆ convDomain P := by
      rintro _ ⟨s, hs, rfl⟩; exact hΨ_maps (lt_trans hS_pos hs)
    have hTS_lt_δ : ∀ z ∈ T_S, ‖convLimit P z - A‖ < δ := by
      rintro _ ⟨s, hs, rfl⟩
      rw [hΨ_F s (lt_trans hS_pos hs)]
      have hsub : A * (1 - Complex.exp (-s)) - A = -A * Complex.exp (-s) := by ring
      rw [hsub, norm_mul, norm_neg, hA_S.1, one_mul, Complex.norm_exp, Complex.neg_re, ← hexp_negS]
      exact Real.exp_lt_exp.mpr (by linarith [show S < s.re from hs])
    -- Uniformly bounded away from `δ` on compact `closedBall y₀ r₀`!
    obtain ⟨z_m0, hz_m0, hm0_max⟩ := (isCompact_closedBall y₀ r₀).exists_isMaxOn (nonempty_closedBall.mpr hr₀.le)
      (continuous_norm.comp_continuousOn ((hF_diff.continuousOn.mono (hcb_r0_TS.trans hTS_sub_Ω)).sub (continuousOn_const (c := A))))
    set gap0 : ℝ := (δ - ‖convLimit P z_m0 - A‖) / 2
    have hgap0 : 0 < gap0 := by dsimp [gap0]; linarith [hTS_lt_δ z_m0 (hcb_r0_TS hz_m0)]
    have hunif_r0 := (tendstoLocallyUniformlyOn_iff_forall_isCompact hnoHoles.1).mp hF_lim_Ω
      (Metric.closedBall y₀ r₀) (hcb_r0_TS.trans hTS_sub_Ω) (isCompact_closedBall y₀ r₀)
    have hev_base : ∀ᶠ k in atTop,
        V_k k = connectedComponentIn ((P k).eval ⁻¹' Metric.ball (A_k k) δ) y₀ ∧
        Metric.ball y₀ r₀ ⊆ V_k k ∧ V_k k ⊆ U_k k ∧ (0 : ℂ) ∉ V_k k := by
      filter_upwards [hVk_eq_y0, hVk_sub_Uk,
        Metric.tendstoUniformlyOn_iff.mp hunif_r0 (gap0 / 2) (half_pos hgap0),
        Filter.eventually_atTop.mpr ((Metric.tendsto_atTop.mp hAk_lim) (gap0 / 2) (half_pos hgap0))] with k heq hsub hkP hkA
      have hcb_pre : Metric.closedBall y₀ r₀ ⊆ (P k).eval ⁻¹' Metric.ball (A_k k) δ := fun z hz => by
        rw [mem_preimage, mem_ball, dist_eq_norm]
        have h1 : ‖convLimit P z - A‖ ≤ ‖convLimit P z_m0 - A‖ := hm0_max hz
        have h2 : ‖convLimit P z - (P k).eval z‖ < gap0 / 2 := by simpa [dist_eq_norm] using hkP z hz
        have h3 : ‖A_k k - A‖ < gap0 / 2 := by simpa [dist_eq_norm] using hkA
        calc ‖(P k).eval z - A_k k‖
            = ‖((P k).eval z - convLimit P z) + (convLimit P z - A) + (A - A_k k)‖ := by ring_nf
          _ ≤ ‖((P k).eval z - convLimit P z) + (convLimit P z - A)‖ + ‖A - A_k k‖ := norm_add_le _ _
          _ ≤ ‖(P k).eval z - convLimit P z‖ + ‖convLimit P z - A‖ + ‖A - A_k k‖ := by linarith [norm_add_le ((P k).eval z - convLimit P z) (convLimit P z - A)]
          _ < δ := by rw [norm_sub_rev] at h2; rw [norm_sub_rev] at h3; dsimp [gap0] at *; linarith
      have hball_V : Metric.ball y₀ r₀ ⊆ V_k k := by
        rw [heq]
        exact ball_subset_closedBall.trans ((convex_closedBall y₀ r₀).isPreconnected.subset_connectedComponentIn (mem_closedBall_self hr₀.le) hcb_pre)
      have h0_not : (0 : ℂ) ∉ V_k k := fun h0 => by
        have h1 : (P k).eval 0 ∈ Metric.ball (A_k k) δ :=
          connectedComponentIn_subset ((P k).eval ⁻¹' Metric.ball (A_k k) δ) _ h0
        rw [mem_ball, dist_eq_norm, (hnorm k).2.1, zero_sub, norm_neg, (hsing k).1] at h1; linarith
      exact ⟨heq, hball_V, hsub, h0_not⟩
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev_base
    -- Build rotated Riemann maps `ψ_V m : 𝔻 ≃ V_k (N₀ + m)`, `φ_V m : V_k (N₀ + m) ≃ 𝔻` with `ψ_V m 0 = y₀`, `deriv (ψ_V m) 0 = R m > 0`!
    have hex_rm : ∀ m : ℕ, ∃ (ψ φ : ℂ → ℂ) (R : ℝ), 0 < R ∧
        DifferentiableOn ℂ ψ (Metric.ball 0 1) ∧ DifferentiableOn ℂ φ (V_k (N₀ + m)) ∧
        BijOn ψ (Metric.ball 0 1) (V_k (N₀ + m)) ∧ BijOn φ (V_k (N₀ + m)) (Metric.ball 0 1) ∧
        (∀ ζ ∈ Metric.ball (0 : ℂ) 1, φ (ψ ζ) = ζ) ∧ (∀ z ∈ V_k (N₀ + m), ψ (φ z) = z) ∧
        ψ 0 = y₀ ∧ deriv ψ 0 = (R : ℂ) := by
      intro m
      have hm := hN₀ (N₀ + m) (Nat.le_add_right N₀ m)
      have hy0_pre : (P (N₀ + m)).eval y₀ ∈ Metric.ball (A_k (N₀ + m)) δ :=
        connectedComponentIn_subset ((P (N₀ + m)).eval ⁻¹' Metric.ball (A_k (N₀ + m)) δ) _ (hm.2.1 (mem_ball_self hr₀))
      have hnh : HasNoHoles (V_k (N₀ + m)) := by
        have hset : ((P (N₀ + m)).eval ⁻¹' Metric.ball (A_k (N₀ + m)) δ) = {z : ℂ | ‖(P (N₀ + m)).eval z - A_k (N₀ + m)‖ < δ} := by
          ext z; simp [mem_ball, dist_eq_norm]
        rw [hm.1, hset]
        exact hasNoHoles_polySublevel_component (P (N₀ + m)) (A_k (N₀ + m)) δ
          (by rw [(hnorm (N₀ + m)).1]; have := hd2 (N₀ + m); omega) (by simpa [mem_ball, dist_eq_norm] using hy0_pre)
      have hne_univ : V_k (N₀ + m) ≠ univ := fun h => hm.2.2.2 (h.symm ▸ mem_univ 0)
      obtain ⟨φ₀, ψ₀, hφ0d, hψ0d, hφ0b, hψ0b, hψφ0, hφψ0, hφ0y, _, _⟩ :=
        riemann_mapping_of_hasSqrt (isAnalyticallySimplyConnected_of_hasNoHoles hnh) hne_univ (hm.2.1 (mem_ball_self hr₀))
      have hψ0_0 : ψ₀ 0 = y₀ := by rw [← hφ0y, hψφ0 y₀ (hm.2.1 (mem_ball_self hr₀))]
      have hd0_ne : deriv ψ₀ 0 ≠ 0 := deriv_ne_zero_of_injOn isOpen_ball hψ0d hψ0b.injOn 0 (mem_ball_self zero_lt_one)
      set R : ℝ := ‖deriv ψ₀ 0‖
      have hR_pos : 0 < R := norm_pos_iff.mpr hd0_ne
      set lam : ℂ := star (deriv ψ₀ 0) / (R : ℂ)
      have hlam_norm : ‖lam‖ = 1 := by
        dsimp [lam, R]; rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), div_self hR_pos.ne']
      have hlam_ne : lam ≠ 0 := norm_ne_zero_iff.mp (by rw [hlam_norm]; exact one_ne_zero)
      let ψ : ℂ → ℂ := fun ζ => ψ₀ (lam * ζ)
      let φ : ℂ → ℂ := fun z => lam⁻¹ * φ₀ z
      refine ⟨ψ, φ, R, hR_pos,
        hψ0d.comp ((differentiableOn_const lam).mul differentiableOn_id) (fun ζ hζ => by
          rw [mem_ball_zero_iff, norm_mul, hlam_norm, one_mul]; exact mem_ball_zero_iff.mp hζ),
        (differentiableOn_const lam⁻¹).mul hφ0d,
        ⟨fun ζ hζ => hψ0b.mapsTo (by rw [mem_ball_zero_iff, norm_mul, hlam_norm, one_mul]; exact mem_ball_zero_iff.mp hζ),
         fun ζ₁ hζ₁ ζ₂ hζ₂ heq => mul_left_cancel₀ hlam_ne (hψ0b.injOn
           (by rw [mem_ball_zero_iff, norm_mul, hlam_norm, one_mul]; exact mem_ball_zero_iff.mp hζ₁)
           (by rw [mem_ball_zero_iff, norm_mul, hlam_norm, one_mul]; exact mem_ball_zero_iff.mp hζ₂) heq),
         fun z hz => by
           obtain ⟨w, hw, rfl⟩ := hψ0b.surjOn hz
           refine ⟨lam⁻¹ * w, by rw [mem_ball_zero_iff, norm_mul, norm_inv, hlam_norm, inv_one, one_mul]; exact mem_ball_zero_iff.mp hw, ?_⟩
           dsimp [ψ]; rw [← mul_assoc, mul_inv_cancel₀ hlam_ne, one_mul]⟩,
        ⟨fun z hz => by rw [mem_ball_zero_iff]; dsimp [φ]; rw [norm_mul, norm_inv, hlam_norm, inv_one, one_mul]; exact mem_ball_zero_iff.mp (hφ0b.mapsTo hz),
         fun z₁ hz₁ z₂ hz₂ heq => hφ0b.injOn hz₁ hz₂ (mul_left_cancel₀ (inv_ne_zero hlam_ne) heq),
         fun ζ hζ => by
           obtain ⟨z, hz, hφz⟩ := hφ0b.surjOn (show lam * ζ ∈ Metric.ball (0 : ℂ) 1 by
             rw [mem_ball_zero_iff, norm_mul, hlam_norm, one_mul]; exact mem_ball_zero_iff.mp hζ)
           exact ⟨z, hz, by dsimp [φ]; rw [hφz, ← mul_assoc, inv_mul_cancel₀ hlam_ne, one_mul]⟩⟩,
        fun ζ hζ => by dsimp [φ, ψ]; rw [hφψ0 _ (by rw [mem_ball_zero_iff, norm_mul, hlam_norm, one_mul]; exact mem_ball_zero_iff.mp hζ), ← mul_assoc, inv_mul_cancel₀ hlam_ne, one_mul],
        fun z hz => by dsimp [ψ, φ]; rw [← mul_assoc, mul_inv_cancel₀ hlam_ne, one_mul, hψφ0 z hz],
        by simp [ψ, hψ0_0], ?_⟩
      have hψ0_d : HasDerivAt ψ₀ (deriv ψ₀ 0) (lam * 0) := by
        rw [mul_zero]; exact (hψ0d.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasDerivAt
      have hmul_d : HasDerivAt (fun ζ : ℂ => lam * ζ) lam 0 := by simpa using (hasDerivAt_id (0 : ℂ)).const_mul lam
      have hcomp := hψ0_d.comp (0 : ℂ) hmul_d
      rw [show deriv ψ 0 = deriv ψ₀ 0 * lam from hcomp.deriv]
      dsimp [lam, R]
      have hprod : deriv ψ₀ 0 * (starRingEnd ℂ) (deriv ψ₀ 0) = (‖deriv ψ₀ 0‖ ^ 2 : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
      have hR_cne : (‖deriv ψ₀ 0‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR_pos.ne'
      field_simp [hR_cne]; exact hprod
    choose ψ_V φ_V R_V hRV_pos hψVd hφVd hψVb hφVb hφψV hψφV hψV0 hdψV0 using hex_rm
    -- Apply `caratheodory_conformal_radius_convergence` to `(V_k (N₀ + ·), T_S)`!
    have hRV_lim : Tendsto R_V atTop (𝓝 RT) := by
      apply caratheodory_conformal_radius_convergence hr₀ (fun m => V_k (N₀ + m)) T_S
        (fun m => by rw [(hN₀ (N₀ + m) (Nat.le_add_right N₀ m)).1]; exact (isOpen_ball.preimage (P (N₀ + m)).continuous).connectedComponentIn)
        hTS_open (fun m => (hN₀ (N₀ + m) (Nat.le_add_right N₀ m)).2.1)
        (fun m => (hN₀ (N₀ + m) (Nat.le_add_right N₀ m)).2.2.2)
        ψ_V φ_V R_V hRV_pos hψVd hφVd hψVb hφVb hφψV hψφV hψV0 hdψV0
        ψT φT RT hRT_pos hψT_diff hφT_diff hψT_bij hφT_bij hφTψT hψTφT hψT0 hdψT0
      · -- `hkernel_lo`: compact connected `K ⊆ T_S` with `y₀ ∈ K` eventually lies in `V_k (N₀ + m)`!
        intro K hKcomp hKconn hy0K hKsub
        obtain ⟨zM, hzMK, hzM⟩ := hKcomp.exists_isMaxOn ⟨y₀, hy0K⟩
          (continuous_norm.comp_continuousOn ((hF_diff.continuousOn.mono (hKsub.trans hTS_sub_Ω)).sub (continuousOn_const (c := A))))
        set gapK : ℝ := (δ - ‖convLimit P zM - A‖) / 2
        have hgapK : 0 < gapK := by dsimp [gapK]; linarith [hTS_lt_δ zM (hKsub hzMK)]
        have hunifK := (tendstoLocallyUniformlyOn_iff_forall_isCompact hnoHoles.1).mp hF_lim_Ω K (hKsub.trans hTS_sub_Ω) hKcomp
        have hshiftN0 : Tendsto (fun m => N₀ + m) atTop atTop :=
          (tendsto_add_atTop_nat N₀).congr (fun m => add_comm _ _)
        have hevP := hshiftN0.eventually (Metric.tendstoUniformlyOn_iff.mp hunifK (gapK / 2) (half_pos hgapK))
        have hevA := hshiftN0.eventually (Filter.eventually_atTop.mpr ((Metric.tendsto_atTop.mp hAk_lim) (gapK / 2) (half_pos hgapK)))
        filter_upwards [hevP, hevA] with m hmP hmA
        rw [(hN₀ (N₀ + m) (Nat.le_add_right N₀ m)).1]
        refine hKconn.isPreconnected.subset_connectedComponentIn hy0K (fun z hz => ?_)
        rw [mem_preimage, mem_ball, dist_eq_norm]
        have h1 : ‖convLimit P z - A‖ ≤ ‖convLimit P zM - A‖ := hzM hz
        have h2 : ‖convLimit P z - (P (N₀ + m)).eval z‖ < gapK / 2 := by simpa [dist_eq_norm] using hmP z hz
        have h3 : ‖A_k (N₀ + m) - A‖ < gapK / 2 := by simpa [dist_eq_norm] using hmA
        calc ‖(P (N₀ + m)).eval z - A_k (N₀ + m)‖
            = ‖((P (N₀ + m)).eval z - convLimit P z) + (convLimit P z - A) + (A - A_k (N₀ + m))‖ := by ring_nf
          _ ≤ ‖((P (N₀ + m)).eval z - convLimit P z) + (convLimit P z - A)‖ + ‖A - A_k (N₀ + m)‖ := norm_add_le _ _
          _ ≤ ‖(P (N₀ + m)).eval z - convLimit P z‖ + ‖convLimit P z - A‖ + ‖A - A_k (N₀ + m)‖ := by linarith [norm_add_le ((P (N₀ + m)).eval z - convLimit P z) (convLimit P z - A)]
          _ < δ := by rw [norm_sub_rev] at h2; rw [norm_sub_rev] at h3; dsimp [gapK] at *; linarith
      · -- `hkernel_hi`: locally uniform limit `g_lim` of `ψ_V (sub m)` maps `ball 0 1` into `T_S`!
        intro sub g_lim hsub hg_d hg_i hg_lim
        let idx : ℕ → ℕ := fun m => N₀ + sub m
        have hidx_strict : StrictMono idx := fun a b hab => Nat.add_lt_add_left (hsub hab) N₀
        have hg_0 : g_lim 0 = y₀ := tendsto_nhds_unique (hg_lim.tendsto_at (mem_ball_self zero_lt_one))
          (by simp_rw [hψV0]; exact tendsto_const_nhds)
        let W : Set ℂ := g_lim '' Metric.ball 0 1
        have hW_open : IsOpen W := by
          rw [Metric.isOpen_iff]; rintro _ ⟨ζ, hζ, rfl⟩
          obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp isOpen_ball ζ hζ
          have hd_ne := deriv_ne_zero_of_injOn isOpen_ball hg_d hg_i ζ hζ
          have hk := koebe_quarter_general hr (hg_d.mono hb) (hg_i.mono hb)
          exact ⟨r * ‖deriv g_lim ζ‖ / 4, by positivity, hk.trans ((image_mono hb).trans Subset.rfl)⟩
        have hW_conn : IsConnected W :=
          ⟨⟨y₀, 0, mem_ball_self zero_lt_one, hg_0⟩, (convex_ball 0 1).isPreconnected.image g_lim hg_d.continuousOn⟩
        -- Every `ζ₀ ∈ ball 0 1` has a ball `ball (g_lim ζ₀) ρ_z` eventually inside `V_k (idx m)` (by Koebe 1/4)!
        have hball_ev_V : ∀ ζ₀ ∈ Metric.ball (0 : ℂ) 1, ∃ ρ_z > 0, ∀ᶠ m in atTop, Metric.ball (g_lim ζ₀) ρ_z ⊆ V_k (idx m) := by
          intro ζ₀ hζ₀
          obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp isOpen_ball ζ₀ hζ₀
          have hd_ne := deriv_ne_zero_of_injOn isOpen_ball hg_d hg_i ζ₀ hζ₀
          have hderiv_lim := (hg_lim.deriv (Eventually.of_forall fun m => hψVd (sub m)) isOpen_ball).tendsto_at hζ₀
          set ρ_z : ℝ := r * ‖deriv g_lim ζ₀‖ / 16
          have hρz_pos : 0 < ρ_z := by dsimp [ρ_z]; positivity
          refine ⟨ρ_z, hρz_pos, ?_⟩
          filter_upwards [(hg_lim.tendsto_at hζ₀).eventually (Metric.ball_mem_nhds (g_lim ζ₀) hρz_pos),
            ((continuous_norm.tendsto _).comp hderiv_lim).eventually (Ioi_mem_nhds (half_lt_self (norm_pos_iff.mpr hd_ne)))] with m hm1 hm2
          have hk := koebe_quarter_general hr ((hψVd (sub m)).mono hb) ((hψVb (sub m)).injOn.mono hb)
          intro z hz
          have hz_in : z ∈ Metric.ball (ψ_V (sub m) ζ₀) (r * ‖deriv (ψ_V (sub m)) ζ₀‖ / 4) := by
            rw [mem_ball, dist_eq_norm]
            have h1 : ‖z - g_lim ζ₀‖ < ρ_z := by simpa [mem_ball, dist_eq_norm] using hz
            have h2 : ‖ψ_V (sub m) ζ₀ - g_lim ζ₀‖ < ρ_z := by simpa [mem_ball, dist_eq_norm] using hm1
            have h3 : ‖deriv g_lim ζ₀‖ / 2 < ‖deriv (ψ_V (sub m)) ζ₀‖ := hm2
            have htri : ‖z - ψ_V (sub m) ζ₀‖ ≤ ‖z - g_lim ζ₀‖ + ‖ψ_V (sub m) ζ₀ - g_lim ζ₀‖ := by
              calc ‖z - ψ_V (sub m) ζ₀‖ = ‖(z - g_lim ζ₀) - (ψ_V (sub m) ζ₀ - g_lim ζ₀)‖ := by ring_nf
                _ ≤ _ := norm_sub_le _ _
            dsimp [ρ_z] at *; nlinarith
          rcases hk hz_in with ⟨ζ, hζb, rfl⟩
          exact (hψVb (sub m)).mapsTo (hb hζb)
        -- Pull back `P (idx m)` along `g_lim`: `h_m ζ := (P (idx m)).eval (g_lim ζ)` is locally uniformly bounded by `1 + δ`!
        let h_m : ℕ → ℂ → ℂ := fun m ζ => (P (idx m)).eval (g_lim ζ)
        have hhm_diff : ∀ m, DifferentiableOn ℂ (h_m m) (Metric.ball 0 1) := fun m =>
          (P (idx m)).differentiable.differentiableOn.comp hg_d (mapsTo_univ _ _)
        have hhm_bdd : ∀ ρ : ℝ, 0 < ρ → ρ < 1 → ∃ M : ℝ, ∀ᶠ m in atTop, ∀ ζ ∈ Metric.closedBall (0 : ℂ) ρ, ‖h_m m ζ‖ ≤ M := by
          intro ρ _ hρ1
          refine ⟨1 + δ, ?_⟩
          have hex_u : ∀ ζ ∈ Metric.closedBall (0 : ℂ) ρ, ∃ r > 0, ∀ᶠ m in atTop, g_lim '' Metric.ball ζ r ⊆ V_k (idx m) := by
            intro ζ hζ
            obtain ⟨ρ_z, hρz, hev⟩ := hball_ev_V ζ (closedBall_subset_ball hρ1 hζ)
            obtain ⟨r, hr, hbr⟩ := Metric.continuousAt_iff.mp
              (hg_d.continuousOn.continuousAt (isOpen_ball.mem_nhds (closedBall_subset_ball hρ1 hζ))) ρ_z hρz
            refine ⟨r, hr, hev.mono fun m hm => ?_⟩
            rintro _ ⟨u, hu, rfl⟩; exact hm (by simpa [mem_ball] using hbr hu)
          choose r_u hr_u hrev using fun ζ : Metric.closedBall (0 : ℂ) ρ => hex_u ζ.1 ζ.2
          have hcov : Metric.closedBall (0 : ℂ) ρ ⊆ ⋃ ζ : Metric.closedBall (0 : ℂ) ρ, Metric.ball ζ.1 (r_u ζ) := fun ζ hζ =>
            mem_iUnion.mpr ⟨⟨ζ, hζ⟩, mem_ball_self (hr_u ⟨ζ, hζ⟩)⟩
          obtain ⟨F, hF⟩ := (isCompact_closedBall (0 : ℂ) ρ).elim_finite_subcover (fun ζ : Metric.closedBall (0 : ℂ) ρ => Metric.ball ζ.1 (r_u ζ))
            (fun _ => isOpen_ball) hcov
          have hev_all : ∀ᶠ m in atTop, ∀ ζ ∈ F, g_lim '' Metric.ball ζ.1 (r_u ζ) ⊆ V_k (idx m) :=
            Filter.eventually_all_finset F |>.mpr fun ζ _ => hrev ζ
          filter_upwards [hev_all] with m hm ζ hζ
          rcases mem_iUnion₂.mp (hF hζ) with ⟨ζ₀, hζ₀F, hζb⟩
          have hmemV : g_lim ζ ∈ V_k (idx m) := hm ζ₀ hζ₀F ⟨ζ, hζb, rfl⟩
          have hlt_ball : (P (idx m)).eval (g_lim ζ) ∈ Metric.ball (A_k (idx m)) δ :=
            connectedComponentIn_subset ((P (idx m)).eval ⁻¹' Metric.ball (A_k (idx m)) δ) _ hmemV
          have hlt : ‖(P (idx m)).eval (g_lim ζ) - A_k (idx m)‖ < δ := by simpa [mem_ball, dist_eq_norm] using hlt_ball
          have htri : ‖(P (idx m)).eval (g_lim ζ)‖ ≤ ‖(P (idx m)).eval (g_lim ζ) - A_k (idx m)‖ + ‖A_k (idx m)‖ := by
            calc _ = ‖((P (idx m)).eval (g_lim ζ) - A_k (idx m)) + A_k (idx m)‖ := by ring_nf
              _ ≤ _ := norm_add_le _ _
          rw [(hsing (idx m)).1] at htri; dsimp [h_m]; linarith
        -- Every subsequence of `h_m` has a further subsequence converging to the SAME holomorphic `H_W` (determined on `g_lim⁻¹(ball y₀ r₀)` by `F ∘ g_lim`!),
        -- hence the FULL sequence `h_m → H_W` locally uniformly on `ball 0 1`!
        obtain ⟨τ₀, H_W, hτ₀_mono, hHW_diff, hHW_lim0⟩ := montel_ball_subseq h_m hhm_diff hhm_bdd
        have hHW_eq_near0 : ∀ (H' : ℂ → ℂ) (τ : ℕ → ℕ), StrictMono τ → DifferentiableOn ℂ H' (Metric.ball 0 1) →
            TendstoLocallyUniformlyOn (fun k => h_m (τ k)) H' atTop (Metric.ball 0 1) →
            Set.EqOn H' H_W (Metric.ball 0 1) := by
          intro H' τ hτ hH'd hH'lim
          -- Pick small `r1 ∈ (0, 1)` so `g_lim '' ball 0 r1 ⊆ ball y₀ r₀ ⊆ convDomain P`!
          obtain ⟨r1, hr1_pos, hr1_lt, hr1_maps⟩ : ∃ r1 : ℝ, 0 < r1 ∧ r1 < 1 ∧ MapsTo g_lim (Metric.ball 0 r1) (Metric.ball y₀ r₀) := by
            obtain ⟨r, hr, hb⟩ := Metric.continuousAt_iff.mp
              (hg_d.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))) r₀ hr₀
            exact ⟨min r (1 / 2), lt_min hr (by norm_num), lt_of_le_of_lt (min_le_right _ _) (by norm_num),
              fun ζ hζ => by simpa [mem_ball, hg_0] using hb (lt_of_lt_of_le (mem_ball.mp hζ) (min_le_left _ _))⟩
          have heq_ball : ∀ ζ ∈ Metric.ball (0 : ℂ) r1, H' ζ = convLimit P (g_lim ζ) ∧ H_W ζ = convLimit P (g_lim ζ) := fun ζ hζ => by
            have hmemΩ : g_lim ζ ∈ convDomain P := hTS_sub_Ω (hcb_r0_TS (ball_subset_closedBall (hr1_maps hζ)))
            have hlimF := hF_lim_Ω.tendsto_at hmemΩ
            exact ⟨tendsto_nhds_unique (hH'lim.tendsto_at (Metric.ball_subset_ball hr1_lt.le hζ)) (hlimF.comp (hidx_strict.comp hτ).tendsto_atTop),
                   tendsto_nhds_unique (hHW_lim0.tendsto_at (Metric.ball_subset_ball hr1_lt.le hζ)) (hlimF.comp (hidx_strict.comp hτ₀_mono).tendsto_atTop)⟩
          exact (hH'd.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq (hHW_diff.analyticOnNhd isOpen_ball)
            (convex_ball 0 1).isPreconnected (mem_ball_self zero_lt_one)
            (Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hr1_pos)) fun ζ hζ => (heq_ball ζ hζ).1.trans (heq_ball ζ hζ).2.symm)
        have hhm_full_lim : TendstoLocallyUniformlyOn h_m H_W atTop (Metric.ball 0 1) := by
          rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
          intro K hKB hKcomp
          rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
          by_contra hnot; rw [Filter.not_eventually] at hnot
          have hbad : ∀ n : ℕ, ∃ m ≥ n, ∃ ζ ∈ K, ε ≤ dist (H_W ζ) (h_m m ζ) := fun n => by
            obtain ⟨m, hmn, hm⟩ := Filter.frequently_atTop.mp hnot n; push_neg at hm; exact ⟨m, hmn, hm⟩
          let bad : ℕ → ℕ := Nat.rec (hbad 0).choose (fun _ prev => (hbad (prev + 1)).choose)
          have hbad_s : StrictMono bad := strictMono_nat_of_lt_succ fun n => by
            change bad n < (hbad (bad n + 1)).choose; have := (hbad (bad n + 1)).choose_spec.1; omega
          obtain ⟨τ, H', hτ_mono, hH'd, hH'lim⟩ := montel_ball_subseq (fun m => h_m (bad m)) (fun m => hhm_diff (bad m))
            (fun ρ hρ0 hρ1 => let ⟨M, hM⟩ := hhm_bdd ρ hρ0 hρ1; ⟨M, hbad_s.tendsto_atTop.eventually hM⟩)
          have hH'eq := hHW_eq_near0 H' (bad ∘ τ) (hbad_s.comp hτ_mono) hH'd hH'lim
          have hunif := Metric.tendstoUniformlyOn_iff.mp ((tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hH'lim K hKB hKcomp) ε hε
          obtain ⟨M, hM⟩ := hunif.exists
          have hbadM : ∃ ζ ∈ K, ε ≤ dist (H_W ζ) (h_m (bad (τ M)) ζ) := by
            cases h : τ M with
            | zero => exact (hbad 0).choose_spec.2
            | succ k => exact (hbad (bad k + 1)).choose_spec.2
          obtain ⟨ζ, hζK, hge⟩ := hbadM
          have hlt := hM ζ hζK
          rw [hH'eq (hKB hζK)] at hlt
          exact not_lt_of_ge hge hlt
        -- Transfer local uniform convergence of `h_m = P(idx m) ∘ g_lim` on `ball 0 1` to `P(idx m)` on `W`, so `W ⊆ convDomain (P ∘ idx)`!
        let P_sub : ℕ → ℂ[X] := P ∘ idx
        have hW_sub_open : W ⊆ convOpen P_sub := by
          rintro z ⟨ζ, hζ, rfl⟩
          have hd_ne := deriv_ne_zero_of_injOn isOpen_ball hg_d hg_i ζ hζ
          have hsd : HasStrictDerivAt g_lim (deriv g_lim ζ) ζ := (hg_d.analyticAt (isOpen_ball.mem_nhds hζ)).hasStrictDerivAt
          let hsf := hsd.hasStrictFDerivAt_equiv hd_ne
          let e := hsf.toOpenPartialHomeomorph g_lim
          have hζ_src : ζ ∈ e.source := hsf.mem_toOpenPartialHomeomorph_source
          have hgz_tgt : g_lim ζ ∈ e.target := e.map_source hζ_src
          have he_symm : e.symm (g_lim ζ) = ζ := e.left_inv hζ_src
          have hcont_symm : ContinuousAt e.symm (g_lim ζ) := e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hgz_tgt)
          obtain ⟨r1, hr1, hbr1⟩ := Metric.isOpen_iff.mp e.open_target (g_lim ζ) hgz_tgt
          obtain ⟨r2, hr2, hbr2⟩ := Metric.continuousAt_iff.mp hcont_symm ((1 - ‖ζ‖) / 2) (by linarith [mem_ball_zero_iff.mp hζ])
          let r_w : ℝ := min (r1 / 2) (r2 / 2)
          have hrw_pos : 0 < r_w := lt_min (half_pos hr1) (half_pos hr2)
          have hcb_tgt : Metric.closedBall (g_lim ζ) r_w ⊆ e.target :=
            (closedBall_subset_ball (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr1))).trans hbr1
          have hsymm_img_sub : e.symm '' Metric.closedBall (g_lim ζ) r_w ⊆ Metric.ball (0 : ℂ) 1 := by
            rintro _ ⟨w, hw, rfl⟩
            have h1 : dist (e.symm w) ζ < (1 - ‖ζ‖) / 2 := by
              have h1' : dist (e.symm w) (e.symm (g_lim ζ)) < (1 - ‖ζ‖) / 2 :=
                hbr2 (lt_of_le_of_lt (mem_closedBall.mp hw) (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr2)))
              rwa [he_symm] at h1'
            rw [mem_ball_zero_iff]; rw [dist_eq_norm] at h1
            have htri : ‖e.symm w‖ ≤ ‖e.symm w - ζ‖ + ‖ζ‖ := by calc _ = ‖(e.symm w - ζ) + ζ‖ := by ring_nf
              _ ≤ _ := norm_add_le _ _
            linarith [mem_ball_zero_iff.mp hζ]
          have hsymm_img_comp : IsCompact (e.symm '' Metric.closedBall (g_lim ζ) r_w) :=
            (isCompact_closedBall _ _).image_of_continuousOn (e.continuousOn_symm.mono hcb_tgt)
          have hunif_img := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hhm_full_lim _ hsymm_img_sub hsymm_img_comp
          have hunif_ball : TendstoUniformlyOn (fun m w => (P_sub m).eval w) (fun w => H_W (e.symm w)) atTop (Metric.ball (g_lim ζ) r_w) := by
            rw [Metric.tendstoUniformlyOn_iff] at hunif_img ⊢
            intro ε hε
            filter_upwards [hunif_img ε hε] with m hm w hw
            have h1 := hm (e.symm w) ⟨w, ball_subset_closedBall hw, rfl⟩
            have hr_inv : g_lim (e.symm w) = w := e.right_inv (hcb_tgt (ball_subset_closedBall hw))
            simpa [P_sub, h_m, hr_inv] using h1
          exact ⟨r_w / 2, half_pos hrw_pos, fun w => H_W (e.symm w), hunif_ball.mono (closedBall_subset_ball (half_lt_self hrw_pos))⟩
        -- Apply `prop_4_4_covering_and_tract` to `P_sub` (`f ∘ idx → g` still!) to get `Ψ_sub = Ψ` and `F_sub` on `convDomain P_sub`!
        obtain ⟨A_sub, hAsub_S, hsub_nh, hsub_0, _, hFsub_diff, _, hdFsub0, _,
          Ψ_sub, hΨsub_diff, hΨsub_maps, hΨsub_inj, hΨsub_F, hΨsub_real, _, _⟩ :=
          prop_4_4_covering_and_tract (d ∘ idx) P_sub (f ∘ idx) g J hJ (fun m => hd2 _)
            (hd_inf.comp hidx_strict.tendsto_atTop) (fun m => hnorm _) (fun m => hinv _)
            (fun m => hD_le _) (fun u hu x hx => let ⟨t, ht, htu⟩ := hflim u hu x hx; ⟨t, ht, hidx_strict.tendsto_atTop.eventually htu⟩)
        have hAsub_eq : A_sub = A := (hA'_uniq A_sub hAsub_S).trans hA_eq_A'.symm
        subst A_sub
        have hΨsub_eq : ∀ s : ℂ, 0 < s.re → Ψ_sub s = Ψ s := by
          have hfreq : ∃ᶠ s in 𝓝[≠] (1 : ℂ), Ψ_sub s = Ψ s := by
            rw [Filter.frequently_iff]; intro U hU
            obtain ⟨r, hr, hb⟩ := Metric.mem_nhdsWithin_iff.mp hU
            let t : ℝ := 1 + min (r / 2) (1 / 2)
            refine ⟨(t : ℂ), hb ⟨by
              rw [mem_ball, dist_eq_norm, show (t : ℂ) - 1 = ((min (r / 2) (1 / 2) : ℝ) : ℂ) by dsimp [t]; push_cast; ring,
                Complex.norm_real, Real.norm_of_nonneg (le_min (half_pos hr).le (by norm_num))]
              exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr), fun h0 => by
                have := Complex.ofReal_injective (show (t : ℂ) = ((1 : ℝ) : ℂ) by simpa using h0)
                dsimp [t] at this; linarith [lt_min (half_pos hr) (by norm_num : (0 : ℝ) < 1 / 2)]⟩, ?_⟩
            rw [hΨsub_real t (by dsimp [t]; positivity), hΨ_real t (by dsimp [t]; positivity)]
          exact ((hΨsub_diff.mono subset_union_left).analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)).eqOn_of_preconnected_of_frequently_eq
            ((hΨ_diff.mono subset_union_left).analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re))
            (convex_halfSpace_re_gt 0).isPreconnected (by simp) hfreq
        have hy0_sub : y₀ ∈ convDomain P_sub := by
          rw [show y₀ = Ψ_sub (x : ℂ) from (hΨsub_eq (x : ℂ) (by simp [hx0])).symm]
          exact hΨsub_maps (by simp [hx0])
        have hW_sub_dom : W ⊆ convDomain P_sub := by
          have heq_cc : convDomain P_sub = connectedComponentIn (convOpen P_sub) y₀ := connectedComponentIn_eq hy0_sub
          rw [heq_cc]
          exact hW_conn.isPreconnected.subset_connectedComponentIn ⟨0, mem_ball_self zero_lt_one, hg_0⟩ hW_sub_open
        -- On `W`, `‖convLimit P_sub z - A‖ < δ`!
        have hW_le_δ : ∀ z ∈ W, ‖convLimit P_sub z - A‖ ≤ δ := by
          rintro _ ⟨ζ, hζ, rfl⟩
          obtain ⟨ρ_z, hρz, hev⟩ := hball_ev_V ζ hζ
          have hlim_P : Tendsto (fun m => ‖(P_sub m).eval (g_lim ζ) - A_k (idx m)‖) atTop (𝓝 ‖convLimit P_sub (g_lim ζ) - A‖) :=
            ((continuous_norm.tendsto _).comp (((tendstoLocallyUniformlyOn_convOpen P_sub).tendsto_at
              (connectedComponentIn_subset (convOpen P_sub) 0 (hW_sub_dom ⟨ζ, hζ, rfl⟩))).sub (hAk_lim.comp hidx_strict.tendsto_atTop)))
          refine le_of_tendsto hlim_P (hev.mono fun m hm => ?_)
          have hball : (P_sub m).eval (g_lim ζ) ∈ Metric.ball (A_k (idx m)) δ :=
            connectedComponentIn_subset ((P_sub m).eval ⁻¹' Metric.ball (A_k (idx m)) δ) _ (hm (mem_ball_self hρz))
          exact (by simpa [mem_ball, dist_eq_norm] using hball : ‖(P_sub m).eval (g_lim ζ) - A_k (idx m)‖ < δ).le
        have hW_lt_δ : ∀ z ∈ W, ‖convLimit P_sub z - A‖ < δ := by
          intro z hz
          rcases lt_or_eq_of_le (hW_le_δ z hz) with hlt | heq
          · exact hlt
          · exfalso
            have hmax : IsMaxOn (fun w => ‖convLimit P_sub w - A‖) W z := fun w hw => by
              change ‖convLimit P_sub w - A‖ ≤ ‖convLimit P_sub z - A‖
              rw [heq]; exact hW_le_δ w hw
            have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hW_conn.isPreconnected hW_open
              ((hFsub_diff.mono hW_sub_dom).sub (differentiableOn_const A)) hz hmax
            have h1 := hconst ⟨0, mem_ball_self zero_lt_one, hg_0⟩
            have h2 : ‖convLimit P_sub y₀ - A‖ = ‖convLimit P_sub z - A‖ := congrArg norm h1
            rw [heq] at h2
            have hy0_F : convLimit P_sub y₀ = convLimit P y₀ := by
              rw [show y₀ = Ψ_sub (x : ℂ) from (hΨsub_eq (x : ℂ) (by simp [hx0])).symm, hΨsub_F (x : ℂ) (by simp [hx0]),
                show Ψ_sub (x : ℂ) = Ψ (x : ℂ) from hΨsub_eq (x : ℂ) (by simp [hx0]), hΨ_F (x : ℂ) (by simp [hx0])]
            rw [hy0_F] at h2
            exact (lt_irrefl δ) (h2 ▸ hTS_lt_δ y₀ ⟨x, hxS, rfl⟩)
        -- 2-case clopen proof: `W ∩ T_S` is closed in `W`, hence `W ⊆ T_S`!
        have hW_cl : W ∩ closure (W ∩ T_S) ⊆ W ∩ T_S := by
          rintro z₀ ⟨hz₀W, hz₀cl⟩
          refine ⟨hz₀W, ?_⟩
          have hFz₀_nz : convLimit P_sub z₀ ≠ 0 := fun h0 => by
            have hlt := hW_lt_δ z₀ hz₀W; rw [h0, zero_sub, norm_neg, hA_S.1] at hlt; linarith
          have hcrit_bd_sub : ∀ m, ∀ c : ℂ, (P_sub m).derivative.eval c = 0 →
              ‖(P_sub m).eval c‖ ≤ J * ‖c‖ / ((d ∘ idx) m : ℝ) := by
            intro m c hc
            dsimp only [P_sub, Function.comp_apply] at hc ⊢
            have hP'ne : (P (idx m)).derivative ≠ 0 := fun h0 => by
              have := congrArg (fun q : ℂ[X] => q.eval 0) h0; simp [(hnorm (idx m)).2.2] at this
            have hc_ne : c ≠ 0 := fun h0 => by rw [h0, (hnorm (idx m)).2.2] at hc; exact one_ne_zero hc
            have hfin : (secantRatios (P (idx m)) 0).Finite := by
              have hsub : criticalPoints (P (idx m)) ⊆ ((P (idx m)).derivative.roots.toFinset : Set ℂ) := fun x hx =>
                Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP'ne).mpr hx))
              exact (((P (idx m)).derivative.roots.toFinset).finite_toSet.subset hsub).image _
            have hsec : secantRatio (P (idx m)) 0 c ≤ dualSmaleD0 (P (idx m)) := le_csSup hfin.bddAbove ⟨c, hc, rfl⟩
            simp only [secantRatio, (hnorm (idx m)).2.1, (hnorm (idx m)).2.2, sub_zero, mul_one, norm_div] at hsec
            have h1 : ‖(P (idx m)).eval c‖ ≤ dualSmaleD0 (P (idx m)) * ‖c‖ := (div_le_iff₀ (norm_pos_iff.mpr hc_ne)).mp hsec
            have hd_pos : (0 : ℝ) < (d (idx m) : ℝ) := Nat.cast_pos.mpr (by have := hd2 (idx m); omega)
            rw [le_div_iff₀ hd_pos]
            have h2 := mul_le_mul_of_nonneg_right (hD_le (idx m)) (norm_nonneg c)
            nlinarith
          have hdFz₀_ne : deriv (convLimit P_sub) z₀ ≠ 0 := fun h0 =>
            hFz₀_nz (crit_value_zero_on_convDomain P_sub (d ∘ idx) J
              (connectedComponentIn_subset (convOpen P_sub) 0 hsub_0) hdFsub0
              (hd_inf.comp hidx_strict.tendsto_atTop) hcrit_bd_sub (hW_sub_dom hz₀W) h0)
          have hsdF : HasStrictDerivAt (convLimit P_sub) (deriv (convLimit P_sub) z₀) z₀ :=
            (hFsub_diff.analyticAt (hsub_nh.1.mem_nhds (hW_sub_dom hz₀W))).hasStrictDerivAt
          let hsfF := hsdF.hasStrictFDerivAt_equiv hdFz₀_ne
          let eF := hsfF.toOpenPartialHomeomorph (convLimit P_sub)
          have hz₀_src : z₀ ∈ eF.source := hsfF.mem_toOpenPartialHomeomorph_source
          have hFz₀_tgt : convLimit P_sub z₀ ∈ eF.target := eF.map_source hz₀_src
          by_cases hFz₀_A : convLimit P_sub z₀ = A
          · -- Case 2 (`F_sub z₀ = A`): `Ψ` is `2 π i`-periodic on a right half-plane `H_η`, contradicting `hΨ_inj`!
            exfalso
            have heF_symm_A : eF.symm A = z₀ := by rw [← hFz₀_A]; exact eF.left_inv hz₀_src
            have heF_cont : ContinuousAt eF.symm A := eF.continuousOn_symm.continuousAt (eF.open_target.mem_nhds (hFz₀_A ▸ hFz₀_tgt))
            obtain ⟨r_z, hr_z, hbr_z⟩ := Metric.isOpen_iff.mp (hW_open.inter eF.open_source) z₀ ⟨hz₀W, hz₀_src⟩
            obtain ⟨η1, hη1, hη1_sub⟩ := Metric.isOpen_iff.mp eF.open_target A (hFz₀_A ▸ hFz₀_tgt)
            obtain ⟨η2, hη2, hη2_sub⟩ := Metric.continuousAt_iff.mp heF_cont r_z hr_z
            set η' : ℝ := min (min η1 η2) (δ / 2)
            have hη'0 : 0 < η' := lt_min (lt_min hη1 hη2) (half_pos hδ0)
            have hη'_lt_δ : η' < δ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ0)
            have hball_tgt : Metric.ball A η' ⊆ eF.target :=
              (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))).trans hη1_sub
            have hsymm_maps : MapsTo eF.symm (Metric.ball A η') (W ∩ eF.source) := fun w hw =>
              hbr_z (by
                rw [mem_ball, ← heF_symm_A]
                exact hη2_sub (lt_of_lt_of_le (mem_ball.mp hw) ((min_le_left _ _).trans (min_le_right _ _))))
            have hsymm_diff : DifferentiableOn ℂ eF.symm (Metric.ball A η') := by
              intro w hw
              set u := eF.symm w
              have hu_in : u ∈ W ∩ eF.source := hsymm_maps hw
              have hFu : convLimit P_sub u = w := eF.right_inv (hball_tgt hw)
              have hdu_ne : deriv (convLimit P_sub) u ≠ 0 :=
                deriv_ne_zero_of_injOn (hW_open.inter eF.open_source)
                  (hFsub_diff.mono (Set.inter_subset_left.trans hW_sub_dom)) (eF.injOn.mono Set.inter_subset_right) u hu_in
              have hsdu : HasStrictDerivAt (convLimit P_sub) (deriv (convLimit P_sub) u) u :=
                (hFsub_diff.analyticAt (hsub_nh.1.mem_nhds (hW_sub_dom hu_in.1))).hasStrictDerivAt
              let hsfu := hsdu.hasStrictFDerivAt_equiv hdu_ne
              let eu := hsfu.toOpenPartialHomeomorph (convLimit P_sub)
              have hu_eu : u ∈ eu.source := hsfu.mem_toOpenPartialHomeomorph_source
              have hw_eu : w ∈ eu.target := by rw [← hFu]; exact eu.map_source hu_eu
              have hev_u : eF.symm =ᶠ[𝓝 w] eu.symm := by
                have hc := eF.continuousOn_symm.continuousAt (eF.open_target.mem_nhds (hball_tgt hw))
                filter_upwards [eu.open_target.mem_nhds hw_eu, isOpen_ball.mem_nhds hw,
                  hc.tendsto.eventually (eu.open_source.mem_nhds hu_eu)] with v hv_eu hv_B hv_src
                have h1 : convLimit P_sub (eF.symm v) = v := eF.right_inv (hball_tgt hv_B)
                have h2 : convLimit P_sub (eu.symm v) = v := eu.right_inv hv_eu
                exact eu.injOn hv_src (eu.map_target hv_eu) (h1.trans h2.symm)
              have hloc := hsdu.to_localInverse hdu_ne
              rw [hFu] at hloc
              exact (hloc.hasDerivAt.congr_of_eventuallyEq hev_u).differentiableAt.differentiableWithinAt
            obtain ⟨ρ1, hρ1, hbr1⟩ := Metric.isOpen_iff.mp eF.open_source z₀ hz₀_src
            obtain ⟨ρ2, hρ2, hbr2⟩ := Metric.continuousAt_iff.mp
              (hFsub_diff.continuousOn.continuousAt (hsub_nh.1.mem_nhds (hW_sub_dom hz₀W))) η' hη'0
            obtain ⟨z₁, ⟨_, hz₁TS⟩, hz₁_dist⟩ := Metric.mem_closure_iff.mp hz₀cl (min ρ1 ρ2) (lt_min hρ1 hρ2)
            have hz₁_src : z₁ ∈ eF.source := hbr1 (by rw [mem_ball, dist_comm]; exact lt_of_lt_of_le hz₁_dist (min_le_left _ _))
            have hFz₁_B : convLimit P_sub z₁ ∈ Metric.ball A η' := by
              rw [mem_ball, ← hFz₀_A]; exact hbr2 (by rw [dist_comm]; exact lt_of_lt_of_le hz₁_dist (min_le_right _ _))
            rcases hz₁TS with ⟨s₁, hs₁S, rfl⟩
            have hFz₁_eq : convLimit P_sub (Ψ s₁) = A * (1 - Complex.exp (-s₁)) := by
              rw [← hΨsub_eq s₁ (lt_trans hS_pos hs₁S), hΨsub_F s₁ (lt_trans hS_pos hs₁S)]
            have hs₁_re : Real.log (1 / η') < s₁.re := by
              rw [mem_ball, dist_eq_norm, hFz₁_eq] at hFz₁_B
              have hsub : A * (1 - Complex.exp (-s₁)) - A = -A * Complex.exp (-s₁) := by ring
              rw [hsub, norm_mul, norm_neg, hA_S.1, one_mul, Complex.norm_exp, Complex.neg_re] at hFz₁_B
              have h1 := Real.log_lt_log (Real.exp_pos _) hFz₁_B
              rw [Real.log_exp] at h1
              have h2 : Real.log (1 / η') = -Real.log η' := by rw [one_div, Real.log_inv]
              linarith
            let H_η : Set ℂ := {s : ℂ | Real.log (1 / η') < s.re}
            have hHη_open : IsOpen H_η := isOpen_lt continuous_const Complex.continuous_re
            have hHη_pos : ∀ s ∈ H_η, 0 < s.re := fun s hs => by
              have hlog_ge : S < Real.log (1 / η') := Real.log_lt_log (by positivity) (one_div_lt_one_div_of_lt hη'0 hη'_lt_δ)
              linarith [show Real.log (1 / η') < s.re from hs]
            have hK_maps_B : MapsTo (fun s : ℂ => A * (1 - Complex.exp (-s))) H_η (Metric.ball A η') := fun s hs => by
              rw [mem_ball, dist_eq_norm]
              have hsub : A * (1 - Complex.exp (-s)) - A = -A * Complex.exp (-s) := by ring
              rw [hsub, norm_mul, norm_neg, hA_S.1, one_mul, Complex.norm_exp, Complex.neg_re]
              have h1 : Real.exp (-s.re) < Real.exp (-Real.log (1 / η')) := Real.exp_lt_exp.mpr (by linarith [show Real.log (1 / η') < s.re from hs])
              have h2 : Real.exp (-Real.log (1 / η')) = η' := by rw [Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]
              linarith
            let K_map : ℂ → ℂ := fun s => eF.symm (A * (1 - Complex.exp (-s)))
            have hK_diff : DifferentiableOn ℂ K_map H_η :=
              hsymm_diff.comp ((differentiableOn_const A).mul ((differentiableOn_const 1).sub differentiableOn_id.neg.cexp)) hK_maps_B
            have hΨ_Hη_diff : DifferentiableOn ℂ Ψ H_η := hΨ_diff.mono (fun s hs => Or.inl (hHη_pos s hs))
            have hev_eq : Ψ =ᶠ[𝓝 s₁] K_map := by
              have hΨc := (hΨ_Hη_diff.continuousOn.continuousAt (hHη_open.mem_nhds hs₁_re)).tendsto
              filter_upwards [hHη_open.mem_nhds hs₁_re, hΨc.eventually (eF.open_source.mem_nhds hz₁_src)] with s hsH hs_src
              have h1 : convLimit P_sub (Ψ s) = A * (1 - Complex.exp (-s)) := by
                rw [← hΨsub_eq s (hHη_pos s hsH), hΨsub_F s (hHη_pos s hsH)]
              have h2 : convLimit P_sub (K_map s) = A * (1 - Complex.exp (-s)) := eF.right_inv (hball_tgt (hK_maps_B hsH))
              exact eF.injOn hs_src (hsymm_maps (hK_maps_B hsH)).2 (h1.trans h2.symm)
            have hEq_all : Set.EqOn Ψ K_map H_η :=
              (hΨ_Hη_diff.analyticOnNhd hHη_open).eqOn_of_preconnected_of_eventuallyEq
                (hK_diff.analyticOnNhd hHη_open) (convex_halfSpace_re_gt _).isPreconnected hs₁_re hev_eq
            -- Plug in `s₁` and `s₁ + 2 π i ∈ H_η`: `Ψ (s₁ + 2 π i) = Ψ s₁`, contradicting `hΨ_inj`!
            set s₂ : ℂ := s₁ + ((2 * Real.pi : ℝ) : ℂ) * Complex.I
            have hs₂_Hη : s₂ ∈ H_η := by
              change Real.log (1 / η') < s₂.re
              have hre : s₂.re = s₁.re := by simp [s₂]
              rw [hre]; exact hs₁_re
            have hper : Complex.exp (-s₂) = Complex.exp (-s₁) := by
              have hrew : -s₂ = -s₁ + -(2 * (Real.pi : ℂ) * Complex.I) := by dsimp [s₂]; push_cast; ring
              rw [hrew, Complex.exp_add, show Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I)) = 1 by
                rw [Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one], mul_one]
            have hΨ_eq : Ψ s₂ = Ψ s₁ := by rw [hEq_all hs₂_Hη, hEq_all hs₁_re]; dsimp [K_map]; rw [hper]
            have hs₂_eq_s₁ : s₂ = s₁ := hΨ_inj (hHη_pos s₂ hs₂_Hη) (hHη_pos s₁ hs₁_re) hΨ_eq
            have h0 : ((2 * Real.pi : ℝ) : ℂ) * Complex.I = 0 := by linear_combination hs₂_eq_s₁
            have := congrArg Complex.im h0; simp [Complex.mul_im, Real.pi_ne_zero] at this
          · -- Case 1 (`F_sub z₀ ≠ A`): construct local holomorphic log branch `L_log` on `ball W₀ r_w`, giving `z₀ ∈ T_S`!
            set W₀ : ℂ := convLimit P_sub z₀
            have hW0_pos : 0 < ‖W₀ - A‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hFz₀_A)
            have hW0_lt : ‖W₀ - A‖ < δ := hW_lt_δ z₀ hz₀W
            set r_w : ℝ := min (‖W₀ - A‖ / 2) ((δ - ‖W₀ - A‖) / 2)
            have hrw_pos : 0 < r_w := lt_min (half_pos hW0_pos) (by linarith)
            have hrw_avoid : ∀ w ∈ Metric.ball W₀ r_w, w ≠ A ∧ ‖w - A‖ < δ := fun w hw => by
              have h1 : ‖w - W₀‖ < r_w := by simpa [mem_ball, dist_eq_norm] using hw
              have hlt1 : ‖w - W₀‖ < ‖W₀ - A‖ / 2 := lt_of_lt_of_le h1 (min_le_left _ _)
              have hlt2 : ‖w - W₀‖ < (δ - ‖W₀ - A‖) / 2 := lt_of_lt_of_le h1 (min_le_right _ _)
              refine ⟨fun hEq => by rw [hEq, norm_sub_rev] at hlt1; linarith, ?_⟩
              calc ‖w - A‖ = ‖(w - W₀) + (W₀ - A)‖ := by ring_nf
                _ ≤ ‖w - W₀‖ + ‖W₀ - A‖ := norm_add_le _ _
                _ < δ := by linarith
            obtain ⟨ρ1, hρ1, hbr1⟩ := Metric.isOpen_iff.mp (hW_open.inter eF.open_source) z₀ ⟨hz₀W, hz₀_src⟩
            obtain ⟨ρ2, hρ2, hbr2⟩ := Metric.continuousAt_iff.mp
              (hFsub_diff.continuousOn.continuousAt (hsub_nh.1.mem_nhds (hW_sub_dom hz₀W))) r_w hrw_pos
            set ρ : ℝ := min ρ1 ρ2
            have hρ_pos : 0 < ρ := lt_min hρ1 hρ2
            obtain ⟨z₁, ⟨_, hz₁TS⟩, hz₁_dist⟩ := Metric.mem_closure_iff.mp hz₀cl ρ hρ_pos
            have hz₁_B : z₁ ∈ Metric.ball z₀ ρ := by rw [mem_ball, dist_comm]; exact hz₁_dist
            have hFz₁_B : convLimit P_sub z₁ ∈ Metric.ball W₀ r_w :=
              hbr2 (lt_of_lt_of_le (mem_ball.mp hz₁_B) (min_le_right _ _))
            rcases hz₁TS with ⟨s₁, hs₁S, rfl⟩
            have hFz₁_eq : convLimit P_sub (Ψ s₁) = A * (1 - Complex.exp (-s₁)) := by
              rw [← hΨsub_eq s₁ (lt_trans hS_pos hs₁S), hΨsub_F s₁ (lt_trans hS_pos hs₁S)]
            have hA_ne : A ≠ 0 := norm_ne_zero_iff.mp (by rw [hA_S.1]; exact one_ne_zero)
            have hexp_s1 : Complex.exp (-s₁) = (A - convLimit P_sub (Ψ s₁)) / A := by
              rw [hFz₁_eq]; field_simp [hA_ne]; ring
            obtain ⟨L_neg, hLneg_d, hLneg_z1, hLneg_exp⟩ :=
              exists_holomorphic_log_on_ball hrw_pos hFz₁_B (g := fun w => (A - w) / A)
                (((differentiableOn_const A).sub differentiableOn_id).div_const A)
                (fun w hw => div_ne_zero (sub_ne_zero.mpr (hrw_avoid w hw).1.symm) hA_ne) hexp_s1
            let L_log : ℂ → ℂ := fun w => -L_neg w
            have hLlog_re : ∀ w ∈ Metric.ball W₀ r_w, S < (L_log w).re := fun w hw => by
              have hexp : Real.exp (-(L_log w).re) = ‖w - A‖ := by
                have h1 := congrArg norm (hLneg_exp w hw)
                rw [Complex.norm_exp, norm_div, hA_S.1, div_one, norm_sub_rev] at h1
                simpa [L_log] using h1
              have hlt : Real.exp (-(L_log w).re) < Real.exp (-S) := by rw [hexp, hexp_negS]; exact (hrw_avoid w hw).2
              linarith [Real.exp_lt_exp.mp hlt]
            let H : ℂ → ℂ := fun z => Ψ (L_log (convLimit P_sub z))
            have hF_maps_rw : MapsTo (convLimit P_sub) (Metric.ball z₀ ρ) (Metric.ball W₀ r_w) := fun z hz =>
              hbr2 (lt_of_lt_of_le (mem_ball.mp hz) (min_le_right _ _))
            have hH_diff : DifferentiableOn ℂ H (Metric.ball z₀ ρ) :=
              hΨ_diff.comp (hLneg_d.neg.comp (hFsub_diff.mono ((Metric.ball_subset_ball (min_le_left _ _)).trans (hbr1.trans (Set.inter_subset_left.trans hW_sub_dom)))) hF_maps_rw)
                (fun z hz => Or.inl (lt_trans hS_pos (hLlog_re _ (hF_maps_rw hz))))
            have hH_z1 : H (Ψ s₁) = Ψ s₁ := by dsimp [H, L_log]; rw [hLneg_z1, neg_neg]
            have hev_H : H =ᶠ[𝓝 (Ψ s₁)] id := by
              have hHc := (hH_diff.continuousOn.continuousAt (isOpen_ball.mem_nhds hz₁_B)).tendsto
              filter_upwards [isOpen_ball.mem_nhds hz₁_B,
                hHc.eventually (by rw [hH_z1]; exact eF.open_source.mem_nhds (hbr1 (Metric.ball_subset_ball (min_le_left _ _) hz₁_B)).2)] with z hzB hz_src
              have hFH : convLimit P_sub (H z) = convLimit P_sub z := by
                dsimp [H]
                rw [← hΨsub_eq _ (lt_trans hS_pos (hLlog_re _ (hF_maps_rw hzB))),
                  hΨsub_F _ (lt_trans hS_pos (hLlog_re _ (hF_maps_rw hzB)))]
                dsimp [L_log]; rw [neg_neg, hLneg_exp _ (hF_maps_rw hzB)]; field_simp [hA_ne]; ring
              exact eF.injOn hz_src (hbr1 (Metric.ball_subset_ball (min_le_left _ _) hzB)).2 hFH
            have hH_id : Set.EqOn H id (Metric.ball z₀ ρ) :=
              (hH_diff.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_id
                (convex_ball z₀ ρ).isPreconnected hz₁_B hev_H
            have hz0_eq : z₀ = Ψ (L_log W₀) := (hH_id (mem_ball_self hρ_pos)).symm
            exact ⟨L_log W₀, hLlog_re W₀ (mem_ball_self hrw_pos), hz0_eq.symm⟩
        -- Clopen connectivity on `W`: `W ⊆ T_S`!
        have hW_sub_TS : W ⊆ T_S := by
          intro z hzW
          by_contra hznot
          have hcov : W ⊆ (W ∩ T_S) ∪ (W \ closure (W ∩ T_S)) := fun w hw => by
            by_cases hcl : w ∈ closure (W ∩ T_S)
            · exact Or.inl (hW_cl ⟨hw, hcl⟩)
            · exact Or.inr ⟨hw, hcl⟩
          have hz_notcl : z ∉ closure (W ∩ T_S) := fun hcl => hznot (hW_cl ⟨hzW, hcl⟩).2
          obtain ⟨w, _, hw1, _, hw2⟩ := hW_conn.isPreconnected (W ∩ T_S) (W \ closure (W ∩ T_S))
            (hW_open.inter hTS_open) (hW_open.sdiff isClosed_closure) hcov
            ⟨y₀, ⟨0, mem_ball_self zero_lt_one, hg_0⟩, ⟨0, mem_ball_self zero_lt_one, hg_0⟩, ⟨x, hxS, rfl⟩⟩
            ⟨z, hzW, hzW, hz_notcl⟩
          exact hw2 (subset_closure hw1)
        exact fun ζ hζ => hW_sub_TS ⟨ζ, hζ, rfl⟩
    -- Step 4c: Transfer `Ψ` on `closedBall (L : ℂ) L` via `transfer_tract_tangent_disc`, apply Blaschke at `Ψ_k x`,
    -- and apply Harnack on `ball (L : ℂ) L`!
    obtain ⟨Ψ_k, hΨk_diff, hΨk_eq, hΨk_0, hΨk_lim⟩ :=
      transfer_tract_tangent_disc P f A_k r_k g A Ψ hL0
        hnoHoles h0_dom hg_maps hg_inv hg_diff hg0 hΨ_diff hΨ_maps hΨ_F hΨ_real hΨ0 hA_S.1
        hinv hflim hAk_lim (fun k => (hsing k).1) hrk_lim hrk_Ioo
    -- `Ψ_k (N₀ + m) x → y₀`, `φ_V m (Ψ_k (N₀ + m) x) → 0`, `‖deriv (φ_V m) (Ψ_k (N₀ + m) x)‖ → RT⁻¹`,
    -- so `β_m → (x - S) / Real.sinh (x - S)`, hence `liminf u_{N₀+m}(Ψ_k (N₀ + m) x) ≥ log(sinh(x-S)/(x-S))`!
    have hx_KL : (x : ℂ) ∈ Metric.closedBall (L : ℂ) L ∪ Metric.closedBall (0 : ℂ) (1 / 8) :=
      Or.inl (by rw [mem_closedBall, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith)
    have hΨkx_lim : Tendsto (fun m => Ψ_k (N₀ + m) (x : ℂ)) atTop (𝓝 y₀) :=
      (hΨk_lim.tendsto_at hx_KL).comp ((tendsto_add_atTop_nat N₀).congr (fun m => add_comm _ _))
    -- Cauchy bounds on `φ_V m` over `ball y₀ (r₀ / 2)`: `‖deriv (φ_V m) z‖ ≤ 5 / r₀` and `‖deriv (deriv (φ_V m)) z‖ ≤ 25 / r₀²`!
    have hφV_lip : ∀ m, ∀ z ∈ Metric.ball y₀ (r₀ / 2), ‖φ_V m z‖ ≤ (5 / r₀) * ‖z - y₀‖ ∧
        ‖deriv (φ_V m) z - ((R_V m : ℂ))⁻¹‖ ≤ (25 / r₀ ^ 2) * ‖z - y₀‖ := by
      intro m z hz
      have hφ_sub : Metric.ball y₀ r₀ ⊆ V_k (N₀ + m) := (hN₀ (N₀ + m) (Nat.le_add_right N₀ m)).2.1
      have hφ_d : DifferentiableOn ℂ (φ_V m) (Metric.ball y₀ r₀) := (hφVd m).mono hφ_sub
      have hφ_bd : ∀ w ∈ Metric.ball y₀ r₀, ‖φ_V m w‖ ≤ 1 := fun w hw => (mem_ball_zero_iff.mp ((hφVb m).mapsTo (hφ_sub hw))).le
      have hd1_bd : ∀ w ∈ Metric.closedBall y₀ (7 * r₀ / 10), ‖deriv (φ_V m) w‖ ≤ 5 / r₀ := fun w hw => by
        have hsub : Metric.closedBall w (r₀ / 5) ⊆ Metric.ball y₀ r₀ := fun u hu => by
          rw [mem_ball, dist_eq_norm]
          have h1 : ‖u - w‖ ≤ r₀ / 5 := by simpa [mem_closedBall, dist_eq_norm] using hu
          have h2 : ‖w - y₀‖ ≤ 7 * r₀ / 10 := by simpa [mem_closedBall, dist_eq_norm] using hw
          calc ‖u - y₀‖ = ‖(u - w) + (w - y₀)‖ := by ring_nf
            _ ≤ ‖u - w‖ + ‖w - y₀‖ := norm_add_le _ _
            _ < r₀ := by linarith
        have h1 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (show 0 < r₀ / 5 by positivity)
          ⟨hφ_d.mono (ball_subset_closedBall.trans hsub),
            (hφ_d.continuousOn.mono hsub).mono closure_ball_subset_closedBall⟩
          (fun u hu => hφ_bd u (hsub (sphere_subset_closedBall hu)))
        have hrew : (1 : ℝ) / (r₀ / 5) = 5 / r₀ := by field_simp [hr₀.ne']
        rwa [hrew] at h1
      have hd2_bd : ∀ w ∈ Metric.closedBall y₀ (r₀ / 2), ‖deriv (deriv (φ_V m)) w‖ ≤ 25 / r₀ ^ 2 := fun w hw => by
        have hsub : Metric.closedBall w (r₀ / 5) ⊆ Metric.closedBall y₀ (7 * r₀ / 10) := fun u hu => by
          rw [mem_closedBall, dist_eq_norm]
          have h1 : ‖u - w‖ ≤ r₀ / 5 := by simpa [mem_closedBall, dist_eq_norm] using hu
          have h2 : ‖w - y₀‖ ≤ r₀ / 2 := by simpa [mem_closedBall, dist_eq_norm] using hw
          calc ‖u - y₀‖ = ‖(u - w) + (w - y₀)‖ := by ring_nf
            _ ≤ ‖u - w‖ + ‖w - y₀‖ := norm_add_le _ _
            _ ≤ 7 * r₀ / 10 := by linarith
        have hsub_open : Metric.closedBall w (r₀ / 5) ⊆ Metric.ball y₀ r₀ :=
          hsub.trans (closedBall_subset_ball (by linarith))
        have h1 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (show 0 < r₀ / 5 by positivity)
          ⟨(hφ_d.analyticOnNhd isOpen_ball).deriv.differentiableOn.mono (ball_subset_closedBall.trans hsub_open),
            ((hφ_d.analyticOnNhd isOpen_ball).deriv.continuousOn.mono hsub_open).mono closure_ball_subset_closedBall⟩
          (fun u hu => hd1_bd u (hsub (sphere_subset_closedBall hu)))
        have hrew : (5 / r₀) / (r₀ / 5) = 25 / r₀ ^ 2 := by field_simp [hr₀.ne']; ring
        rwa [hrew] at h1
      have hφy0 : φ_V m y₀ = 0 := by rw [← hψV0 m, hφψV m 0 (mem_ball_self zero_lt_one)]
      have hdφy0 : deriv (φ_V m) y₀ = ((R_V m : ℂ))⁻¹ := by
        have hψd := ((hψVd m).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasDerivAt
        rw [hdψV0 m] at hψd
        have hφd := (hφ_d.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr₀))).hasDerivAt
        have hcomp := (hψV0 m ▸ hφd).comp (0 : ℂ) hψd
        have hev : (fun ζ => φ_V m (ψ_V m ζ)) =ᶠ[𝓝 (0 : ℂ)] id :=
          Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) (hφψV m)
        exact eq_inv_of_mul_eq_one_left (by simpa [Function.comp_def, hψV0 m] using (hcomp.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_id (0 : ℂ)))
      have hseg : ∀ t ∈ Set.uIcc (0 : ℝ) 1, y₀ + (t : ℂ) * (z - y₀) ∈ Metric.closedBall y₀ (r₀ / 2) := fun t ht => by
        rw [Set.uIcc_of_le zero_le_one] at ht
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
        nlinarith [mem_ball.mp hz |> fun h => by rwa [dist_eq_norm] at h, norm_nonneg (z - y₀), ht.2]
      constructor
      · have hder : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
            HasDerivAt (fun s : ℝ => φ_V m (y₀ + (s : ℂ) * (z - y₀)))
              (deriv (φ_V m) (y₀ + (t : ℂ) * (z - y₀)) * (z - y₀)) t := fun t ht => by
          have h1 := (hφ_d.differentiableAt (isOpen_ball.mem_nhds (closedBall_subset_ball (half_lt_self hr₀) (hseg t ht)))).hasDerivAt
          have h2 : HasDerivAt (fun s : ℝ => y₀ + (s : ℂ) * (z - y₀)) (z - y₀) t := by
            simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (z - y₀)).const_add y₀
          simpa [Function.comp_def] using h1.comp t h2
        have hcont : ContinuousOn (fun t : ℝ => deriv (φ_V m) (y₀ + (t : ℂ) * (z - y₀)) * (z - y₀)) (Set.Icc 0 1) :=
          (((hφ_d.analyticOnNhd isOpen_ball).deriv.continuousOn.mono (closedBall_subset_ball (half_lt_self hr₀))).comp
            (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
            (fun t ht => hseg t (by rw [Set.uIcc_of_le zero_le_one]; exact ht))).mul continuousOn_const
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hcont.intervalIntegrable_of_Icc zero_le_one)
        simp only [Complex.ofReal_one, one_mul, add_sub_cancel, Complex.ofReal_zero, zero_mul, add_zero, hφy0, sub_zero] at hftc
        rw [← hftc]
        have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
          (f := fun t : ℝ => deriv (φ_V m) (y₀ + (t : ℂ) * (z - y₀)) * (z - y₀))
          (a := (0 : ℝ)) (b := 1) (C := (5 / r₀) * ‖z - y₀‖)
          (fun t ht => by
            rw [Set.uIoc_of_le zero_le_one] at ht; rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (hd1_bd _ (Metric.closedBall_subset_closedBall (by linarith)
              (hseg t (by rw [Set.uIcc_of_le zero_le_one]; exact ⟨ht.1.le, ht.2⟩)))) (norm_nonneg _))
        simpa using hbd
      · have hder : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
            HasDerivAt (fun s : ℝ => deriv (φ_V m) (y₀ + (s : ℂ) * (z - y₀)))
              (deriv (deriv (φ_V m)) (y₀ + (t : ℂ) * (z - y₀)) * (z - y₀)) t := fun t ht => by
          have h1 := ((hφ_d.analyticOnNhd isOpen_ball).deriv _ (closedBall_subset_ball (half_lt_self hr₀) (hseg t ht))).differentiableAt.hasDerivAt
          have h2 : HasDerivAt (fun s : ℝ => y₀ + (s : ℂ) * (z - y₀)) (z - y₀) t := by
            simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (z - y₀)).const_add y₀
          simpa [Function.comp_def] using h1.comp t h2
        have hcont : ContinuousOn (fun t : ℝ => deriv (deriv (φ_V m)) (y₀ + (t : ℂ) * (z - y₀)) * (z - y₀)) (Set.Icc 0 1) :=
          (((hφ_d.analyticOnNhd isOpen_ball).deriv.deriv.continuousOn.mono (closedBall_subset_ball (half_lt_self hr₀))).comp
            (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
            (fun t ht => hseg t (by rw [Set.uIcc_of_le zero_le_one]; exact ht))).mul continuousOn_const
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hcont.intervalIntegrable_of_Icc zero_le_one)
        simp only [Complex.ofReal_one, one_mul, add_sub_cancel, Complex.ofReal_zero, zero_mul, add_zero, hdφy0] at hftc
        rw [← hftc]
        have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
          (f := fun t : ℝ => deriv (deriv (φ_V m)) (y₀ + (t : ℂ) * (z - y₀)) * (z - y₀))
          (a := (0 : ℝ)) (b := 1) (C := (25 / r₀ ^ 2) * ‖z - y₀‖)
          (fun t ht => by
            rw [Set.uIoc_of_le zero_le_one] at ht; rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (hd2_bd _ (hseg t (by rw [Set.uIcc_of_le zero_le_one]; exact ⟨ht.1.le, ht.2⟩))) (norm_nonneg _))
        simpa using hbd
    -- Compute the 4 limits feeding into `β_m`:
    have hφ_to0 : Tendsto (fun m => ‖φ_V m (Ψ_k (N₀ + m) (x : ℂ))‖) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
        (by simpa [mul_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp hΨkx_lim).const_mul (5 / r₀))
      filter_upwards [hΨkx_lim.eventually (Metric.ball_mem_nhds y₀ (half_pos hr₀))] with m hm
      exact (hφV_lip m _ hm).1
    have hdφ_toRT : Tendsto (fun m => ‖deriv (φ_V m) (Ψ_k (N₀ + m) (x : ℂ))‖) atTop (𝓝 RT⁻¹) := by
      have hRinv : Tendsto (fun m => ((R_V m : ℂ))⁻¹) atTop (𝓝 ((RT : ℂ))⁻¹) :=
        ((Complex.continuous_ofReal.tendsto RT).comp hRV_lim).inv₀ (Complex.ofReal_ne_zero.mpr hRT_pos.ne')
      have hdiff0 : Tendsto (fun m => deriv (φ_V m) (Ψ_k (N₀ + m) (x : ℂ)) - ((R_V m : ℂ))⁻¹) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
          (by simpa [mul_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp hΨkx_lim).const_mul (25 / r₀ ^ 2))
        filter_upwards [hΨkx_lim.eventually (Metric.ball_mem_nhds y₀ (half_pos hr₀))] with m hm
        exact (hφV_lip m _ hm).2
      have hcomb : Tendsto (fun m => deriv (φ_V m) (Ψ_k (N₀ + m) (x : ℂ))) atTop (𝓝 ((RT : ℂ))⁻¹) := by
        have := hdiff0.add hRinv; rw [zero_add] at this
        exact this.congr fun m => sub_add_cancel _ _
      simpa [Function.comp_def, norm_inv, Complex.norm_real, Real.norm_of_nonneg hRT_pos.le] using (continuous_norm.tendsto _).comp hcomb
    have hP'_toF' : Tendsto (fun m => ‖(P (N₀ + m)).derivative.eval (Ψ_k (N₀ + m) (x : ℂ))‖) atTop (𝓝 ‖deriv (convLimit P) y₀‖) := by
      have hunif' : TendstoUniformlyOn (fun m z => (P (N₀ + m)).derivative.eval z) (deriv (convLimit P)) atTop (Metric.closedBall y₀ r₀) := by
        have hunif0 := (tendstoLocallyUniformlyOn_iff_forall_isCompact hnoHoles.1).mp hF'_lim_Ω
          (Metric.closedBall y₀ r₀) (hcb_r0_TS.trans hTS_sub_Ω) (isCompact_closedBall y₀ r₀)
        rw [Metric.tendstoUniformlyOn_iff] at hunif0 ⊢
        intro ε hε
        exact ((tendsto_add_atTop_nat N₀).congr (fun m => add_comm _ _)).eventually (hunif0 ε hε)
      have hlim_c : Tendsto (fun m => (P (N₀ + m)).derivative.eval (Ψ_k (N₀ + m) (x : ℂ))) atTop (𝓝 (deriv (convLimit P) y₀)) := by
        rw [Metric.tendsto_atTop]; intro η hη
        obtain ⟨δc, hδc, hbc⟩ := Metric.continuousAt_iff.mp
          ((hF_diff.analyticOnNhd hnoHoles.1).deriv.continuousOn.continuousAt (hnoHoles.1.mem_nhds hy₀_Ω)) (η / 2) (half_pos hη)
        obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
          ((hΨkx_lim.eventually (Metric.ball_mem_nhds y₀ (lt_min hδc hr₀))).and (Metric.tendstoUniformlyOn_iff.mp hunif' (η / 2) (half_pos hη)))
        refine ⟨M, fun m hm => ?_⟩
        rcases hM m hm with ⟨hy, hP'⟩
        have h1 : ‖deriv (convLimit P) (Ψ_k (N₀ + m) (x : ℂ)) - (P (N₀ + m)).derivative.eval (Ψ_k (N₀ + m) (x : ℂ))‖ < η / 2 := by
          simpa [dist_eq_norm] using hP' _ (ball_subset_closedBall (Metric.ball_subset_ball (min_le_right _ _) hy))
        have h2 : ‖deriv (convLimit P) (Ψ_k (N₀ + m) (x : ℂ)) - deriv (convLimit P) y₀‖ < η / 2 := by
          simpa [dist_eq_norm] using hbc (Metric.ball_subset_ball (min_le_left _ _) hy)
        rw [dist_eq_norm]
        calc ‖(P (N₀ + m)).derivative.eval (Ψ_k (N₀ + m) (x : ℂ)) - deriv (convLimit P) y₀‖
            = ‖((P (N₀ + m)).derivative.eval (Ψ_k (N₀ + m) (x : ℂ)) - deriv (convLimit P) (Ψ_k (N₀ + m) (x : ℂ))) +
                (deriv (convLimit P) (Ψ_k (N₀ + m) (x : ℂ)) - deriv (convLimit P) y₀)‖ := by ring_nf
          _ ≤ _ := norm_add_le _ _
          _ < η := by rw [norm_sub_rev] at h1; linarith
      exact (continuous_norm.tendsto _).comp hlim_c
    -- Target value `‖((P (N₀ + m)).eval (Ψ_k (N₀ + m) x) - A_k (N₀ + m)) / δ‖ = r_k (N₀ + m) * exp (-(x - S)) → exp (-(x - S))`!
    let β_m : ℕ → ℝ := fun m =>
      (1 - ‖φ_V m (Ψ_k (N₀ + m) (x : ℂ))‖ ^ 2) * ‖(P (N₀ + m)).derivative.eval (Ψ_k (N₀ + m) (x : ℂ))‖ /
        (δ * ‖deriv (φ_V m) (Ψ_k (N₀ + m) (x : ℂ))‖ *
          (1 - ‖((P (N₀ + m)).eval (Ψ_k (N₀ + m) (x : ℂ)) - A_k (N₀ + m)) / (δ : ℂ)‖ ^ 2))
    have hval_lim : Tendsto (fun m => ‖((P (N₀ + m)).eval (Ψ_k (N₀ + m) (x : ℂ)) - A_k (N₀ + m)) / (δ : ℂ)‖) atTop
        (𝓝 (Real.exp (-(x - S)))) := by
      have hshiftN0 : Tendsto (fun m => N₀ + m) atTop atTop :=
        (tendsto_add_atTop_nat N₀).congr (fun m => add_comm _ _)
      have h1 : Tendsto (fun m => r_k (N₀ + m) * Real.exp (-(x - S))) atTop (𝓝 (1 * Real.exp (-(x - S)))) :=
        (hrk_lim.comp hshiftN0).mul tendsto_const_nhds
      rw [one_mul] at h1
      refine h1.congr' ?_
      filter_upwards [hshiftN0.eventually hΨk_eq] with m hm
      rw [hm (x : ℂ) hx_KL]
      have hsub : A_k (N₀ + m) * (1 - (r_k (N₀ + m) : ℂ) * Complex.exp (-(x : ℂ))) - A_k (N₀ + m) =
          -A_k (N₀ + m) * ((r_k (N₀ + m) : ℂ) * Complex.exp (-(x : ℂ))) := by ring
      rw [hsub, norm_div, norm_mul, norm_neg, (hsing (N₀ + m)).1, one_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (hrk_Ioo (N₀ + m)).1.le, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re,
        Complex.norm_real, Real.norm_of_nonneg hδ0.le, ← hexp_negS]
      have hexp_div : Real.exp (-x) / Real.exp (-S) = Real.exp (-(x - S)) := by
        rw [← Real.exp_sub]; congr 1; ring
      rw [mul_div_assoc, hexp_div]
    have hβ_lim : Tendsto β_m atTop (𝓝 ((x - S) / Real.sinh (x - S))) := by
      have hnum : Tendsto (fun m => (1 - ‖φ_V m (Ψ_k (N₀ + m) (x : ℂ))‖ ^ 2) *
          ‖(P (N₀ + m)).derivative.eval (Ψ_k (N₀ + m) (x : ℂ))‖) atTop (𝓝 ((1 - 0 ^ 2) * ‖deriv (convLimit P) y₀‖)) :=
        (tendsto_const_nhds.sub (hφ_to0.pow 2)).mul hP'_toF'
      have hden : Tendsto (fun m => δ * ‖deriv (φ_V m) (Ψ_k (N₀ + m) (x : ℂ))‖ *
          (1 - ‖((P (N₀ + m)).eval (Ψ_k (N₀ + m) (x : ℂ)) - A_k (N₀ + m)) / (δ : ℂ)‖ ^ 2)) atTop
          (𝓝 (δ * RT⁻¹ * (1 - Real.exp (-(x - S)) ^ 2))) :=
        (tendsto_const_nhds.mul hdφ_toRT).mul (tendsto_const_nhds.sub (hval_lim.pow 2))
      have h1me_pos : 0 < 1 - Real.exp (-(x - S)) ^ 2 := by
        have hlt : Real.exp (-(x - S)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
        nlinarith [Real.exp_pos (-(x - S))]
      have hden_ne : δ * RT⁻¹ * (1 - Real.exp (-(x - S)) ^ 2) ≠ 0 :=
        mul_ne_zero (mul_ne_zero hδ0.ne' (inv_ne_zero hRT_pos.ne')) h1me_pos.ne'
      have hq := hnum.div hden hden_ne
      have htarget : (1 - 0 ^ 2) * ‖deriv (convLimit P) y₀‖ / (δ * RT⁻¹ * (1 - Real.exp (-(x - S)) ^ 2)) =
          (x - S) / Real.sinh (x - S) := by
        rw [← (hyperbolic_deriv_exp_halfplane S).1 x hxS]
        dsimp [RT]; rw [hdΨx_norm, ← hexp_negS]
        have hF'_ne : ‖deriv (convLimit P) y₀‖ ≠ 0 := norm_ne_zero_iff.mpr hdFy₀_ne
        have hexp_div : Real.exp (-x) / Real.exp (-S) = Real.exp (-(x - S)) := by
          rw [← Real.exp_sub]; congr 1; ring
        have h1 : Real.exp (-x) = Real.exp (-S) * Real.exp (-(x - S)) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [h1]
        field_simp [hF'_ne, (Real.exp_pos (-S)).ne', h1me_pos.ne', (sub_pos.mpr hxS).ne']
        ring
      rwa [htarget] at hq
    have hlogβ_lim : Tendsto (fun m => -Real.log (β_m m)) atTop (𝓝 (Real.log (Real.sinh (x - S) / (x - S)))) := by
      have hpos_lim : 0 < (x - S) / Real.sinh (x - S) :=
        div_pos (sub_pos.mpr hxS) (Real.sinh_pos_iff.mpr (sub_pos.mpr hxS))
      have h1 : Tendsto (fun m => -Real.log (β_m m)) atTop (𝓝 (-Real.log ((x - S) / Real.sinh (x - S)))) :=
        ((Real.continuousAt_log hpos_lim.ne').tendsto.comp hβ_lim).neg
      have hrew : -Real.log ((x - S) / Real.sinh (x - S)) = Real.log (Real.sinh (x - S) / (x - S)) := by
        rw [Real.log_div (sub_pos.mpr hxS).ne' (Real.sinh_pos_iff.mpr (sub_pos.mpr hxS)).ne',
          Real.log_div (Real.sinh_pos_iff.mpr (sub_pos.mpr hxS)).ne' (sub_pos.mpr hxS).ne']; ring
      rwa [hrew] at h1
    -- For all large `k = N₀ + m`:
    -- (i) `Ψ_k k '' ball (L : ℂ) L ⊆ U_k k \ K_k k` (bounded image while `c ∈ K_k` has `‖c‖ ≥ ((1-δ)/J) d_k → ∞`);
    -- (ii) `u_k (Ψ_k k s)` lifts to holomorphic `H_k` on `ball (L : ℂ) L`, so Harnack gives
    --      `(1 - x / (2 L)) * (u_k (Ψ_k k x) / x) ≤ ∑_{c ∈ K_k} 2 (ξ_k c).re`;
    -- (iii) Blaschke gives `-Real.log (β_m m) ≤ u_k (Ψ_k k x)`!
    -- Bound `Ψ '' closedBall (L : ℂ) L`:
    obtain ⟨sB, _, hsB⟩ := (isCompact_closedBall (L : ℂ) L).exists_isMaxOn (nonempty_closedBall.mpr hL0.le)
      (continuous_norm.comp_continuousOn (hΨ_diff.continuousOn.mono fun s hs => by
        by_cases hre : 0 < s.re
        · exact Or.inl hre
        · push_neg at hre
          have hsq : (s.re - L) ^ 2 + s.im ^ 2 ≤ L ^ 2 := by
            have h1 : ‖s - (L : ℂ)‖ ≤ L := by simpa [mem_closedBall, dist_eq_norm] using hs
            have h2 : ‖s - (L : ℂ)‖ ^ 2 ≤ L ^ 2 := by nlinarith [norm_nonneg (s - (L : ℂ))]
            rwa [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
              Complex.ofReal_re, Complex.ofReal_im, sub_zero, ← sq, ← sq] at h2
          have hs0 : s = 0 := by apply Complex.ext <;> simp <;> nlinarith
          exact Or.inr (by rw [hs0]; exact mem_ball_self (by norm_num))))
    let M_L : ℝ := ‖Ψ sB‖ + 1
    have hML_pos : 0 < M_L := by dsimp [M_L]; linarith [norm_nonneg (Ψ sB)]
    have hcrit_far : ∀ᶠ k in atTop, ∀ c ∈ K_k k, M_L < ‖c‖ := by
      filter_upwards [hd_inf.eventually (Filter.eventually_gt_atTop (J * M_L / (1 - δ)))] with k hk c hc
      have hc_crit : (P k).derivative.eval c = 0 := by
        have hP'_ne : (P k).derivative ≠ 0 := fun h0 => by
          have := congrArg (fun q : ℂ[X] => q.eval 0) h0; simp [(hnorm k).2.2] at this
        exact (Polynomial.mem_roots hP'_ne).mp (Multiset.mem_filter.mp hc).1
      have hc_V : c ∈ V_k k := (Multiset.mem_filter.mp hc).2
      have hPc_ge : 1 - δ < ‖(P k).eval c‖ := by
        have hball : (P k).eval c ∈ Metric.ball (A_k k) δ :=
          connectedComponentIn_subset ((P k).eval ⁻¹' Metric.ball (A_k k) δ) _ hc_V
        have h1 : ‖(P k).eval c - A_k k‖ < δ := by simpa [mem_ball, dist_eq_norm] using hball
        have htri := norm_sub_norm_le (A_k k) ((P k).eval c)
        rw [(hsing k).1, norm_sub_rev] at htri; linarith
      have hc_pos : 0 < ‖c‖ := lt_of_lt_of_le (by norm_num) (first_inverse_crit_ge_quarter (hnorm k) (hinv k) hc_crit)
      have hsec : ‖(P k).eval c‖ / ‖c‖ ≤ dualSmaleD0 (P k) := by
        have := (dualSmaleD_attained (d k) (hd2 k) (P k) (hnorm k).1 0 (by rw [(hnorm k).2.2]; exact one_ne_zero)).2.2.2.2 c hc_crit
        simpa [secantRatio, (hnorm k).2.1, (hnorm k).2.2, dualSmaleD0] using this
      have h1 : ‖(P k).eval c‖ ≤ dualSmaleD0 (P k) * ‖c‖ := (div_le_iff₀ hc_pos).mp hsec
      have hd_p : (0 : ℝ) < (d k : ℝ) := Nat.cast_pos.mpr (by have := hd2 k; omega)
      have h2 : (d k : ℝ) * (1 - δ) < J * ‖c‖ := by nlinarith [hD_le k]
      have h3 : J * M_L < (d k : ℝ) * (1 - δ) := (div_lt_iff₀ (by linarith : 0 < 1 - δ)).mp hk
      nlinarith
    -- Assemble at shifted index `m` (`k = N₀ + m`)!
    have hε_scaled : 0 < ε * x / (1 - x / (2 * L)) := by
      have h1mx : 0 < 1 - x / (2 * L) := by rw [sub_pos, div_lt_one (by positivity)]; linarith
      positivity
    have hev_m : ∀ᶠ m in atTop,
        (1 - x / (2 * L)) * (Real.log (Real.sinh (x - S) / (x - S)) / x) - ε ≤
        ((K_k (N₀ + m)).map (fun c => 2 * (ξ_k (N₀ + m) c).re)).sum := by
      have hshiftN0 : Tendsto (fun m => N₀ + m) atTop atTop :=
        (tendsto_add_atTop_nat N₀).congr (fun m => add_comm _ _)
      filter_upwards [
        hshiftN0.eventually hΨk_diff,
        hshiftN0.eventually hΨk_eq,
        hshiftN0.eventually hΨk_0,
        hshiftN0.eventually (Metric.tendstoUniformlyOn_iff.mp hΨk_lim 1 zero_lt_one),
        hshiftN0.eventually hcrit_far,
        hΨkx_lim.eventually (Metric.ball_mem_nhds y₀ hr₀),
        hP'_toF'.eventually (Ioi_mem_nhds (half_lt_self (norm_pos_iff.mpr hdFy₀_ne))),
        (Metric.tendsto_atTop.mp hlogβ_lim) (ε * x / (1 - x / (2 * L))) hε_scaled |> Filter.eventually_atTop.mpr] with
          m hdiff hpeq h0eq hΨbd hcfar hΨx_r0 hP'x_pos hlog_close
      let k := N₀ + m
      have hbase := hN₀ k (Nat.le_add_right N₀ m)
      -- (1) `Ψ_k k '' ball (L : ℂ) L ⊆ U_k k`!
      have hΨ_maps_Uk : MapsTo (Ψ_k k) (Metric.ball (L : ℂ) L) (U_k k) := by
        have hpre : Ψ_k k '' Metric.ball (L : ℂ) L ⊆ (P k).eval ⁻¹' Metric.ball (A_k k) (r_k k) := by
          rintro _ ⟨s, hs, rfl⟩
          rw [mem_preimage, mem_ball, dist_eq_norm]
          rw [hpeq s (Or.inl (ball_subset_closedBall hs))]
          have hsub : A_k k * (1 - (r_k k : ℂ) * Complex.exp (-s)) - A_k k =
              -A_k k * ((r_k k : ℂ) * Complex.exp (-s)) := by ring
          have hs_re : 0 < s.re := by
            have h1 : ‖s - (L : ℂ)‖ < L := by simpa [mem_ball, dist_eq_norm] using hs
            have h2 : ‖s - (L : ℂ)‖ ^ 2 < L ^ 2 := by nlinarith [norm_nonneg (s - (L : ℂ))]
            rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
              Complex.ofReal_re, Complex.ofReal_im, sub_zero] at h2
            nlinarith [sq_nonneg s.re, sq_nonneg s.im]
          rw [hsub, norm_mul, norm_neg, (hsing k).1, one_mul, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (hrk_Ioo k).1.le, Complex.norm_exp, Complex.neg_re]
          have : Real.exp (-s.re) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
          nlinarith [(hrk_Ioo k).1]
        have hconn : IsPreconnected (Ψ_k k '' Metric.ball (L : ℂ) L) :=
          (convex_ball (L : ℂ) L).isPreconnected.image (Ψ_k k) (hdiff.continuousOn.mono subset_union_left)
        have hx_in_B : (x : ℂ) ∈ Metric.ball (L : ℂ) L := by
          rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]; constructor <;> linarith
        have hΨx_Uk : Ψ_k k (x : ℂ) ∈ U_k k := hbase.2.2.1 (hbase.2.1 hΨx_r0)
        have heq_cc : U_k k = connectedComponentIn ((P k).eval ⁻¹' Metric.ball (A_k k) (r_k k)) (Ψ_k k (x : ℂ)) :=
          connectedComponentIn_eq hΨx_Uk
        intro s hs
        rw [heq_cc]
        exact hconn.subset_connectedComponentIn ⟨(x : ℂ), hx_in_B, rfl⟩ hpre ⟨s, hs, rfl⟩
      -- (2) `Ψ_k k s ∉ K_k k` for all `s ∈ ball (L : ℂ) L`!
      have hΨ_avoids_K : ∀ s ∈ Metric.ball (L : ℂ) L, ∀ c ∈ K_k k, Ψ_k k s ≠ c := fun s hs c hc hEq => by
        have h1 : ‖Ψ s - Ψ_k k s‖ < 1 := by simpa [dist_eq_norm] using hΨbd s (Or.inl (ball_subset_closedBall hs))
        have h2 : ‖Ψ s‖ ≤ ‖Ψ sB‖ := hsB (ball_subset_closedBall hs)
        have htri : ‖Ψ_k k s‖ ≤ ‖Ψ s‖ + ‖Ψ s - Ψ_k k s‖ := by
          calc ‖Ψ_k k s‖ = ‖Ψ s - (Ψ s - Ψ_k k s)‖ := by ring_nf
            _ ≤ _ := norm_sub_le _ _
        rw [hEq] at h1 htri; have h3 := hcfar c hc; dsimp [M_L] at h3; linarith
      -- (3) Blaschke lower bound `-Real.log (β_m m) ≤ u_k (Ψ_k k x)`!
      let u_k : ℂ → ℝ := fun z =>
        ((K_k k).map (fun c => -Real.log ‖(ξ_k k z - ξ_k k c) / (ξ_k k z + star (ξ_k k c))‖)).sum
      have hblaschke : -Real.log (β_m m) ≤ u_k (Ψ_k k (x : ℂ)) := by
        have hy0_ball : (P k).eval y₀ ∈ Metric.ball (A_k k) δ :=
          connectedComponentIn_subset ((P k).eval ⁻¹' Metric.ball (A_k k) δ) _ (hbase.2.1 (mem_ball_self hr₀))
        have hy0_pre : ‖(P k).eval y₀ - A_k k‖ < δ := by simpa [mem_ball, dist_eq_norm] using hy0_ball
        have hbl := blaschke_hyperbolic_deriv_le_green_sum (hd2 k) (hnorm k) hδ0 hy0_pre
          (by rw [← hbase.1]; exact hbase.2.2.1) (hξk_diff k) (hξk_bij k).injOn (fun z hz => (hξk_bij k).mapsTo hz)
          (by rw [← hbase.1]; exact hφVd m) (hψVd m) (by rw [← hbase.1]; exact hφVb m) (by rw [← hbase.1]; exact hψVb m)
          (by rw [← hbase.1]; exact hψφV m) (hφψV m) (by rw [← hbase.1]; exact hbase.2.1 hΨx_r0)
          (norm_pos_iff.mp (lt_trans (half_pos (norm_pos_iff.mpr hdFy₀_ne)) hP'x_pos))
        simpa [u_k, β_m, K_k, k, hbase.1] using hbl
      -- (4) Construct holomorphic lift `H_k` of `u_k ∘ Ψ_k k` on `ball (L : ℂ) L`, extended linearly on `Re s ≤ 0`,
      --     and apply `harnack_tangent_disc_origin`!
      have hex_log_c : ∀ c ∈ K_k k, ∃ L_c : ℂ → ℂ, DifferentiableOn ℂ L_c (Metric.ball (L : ℂ) L) ∧
          ∀ s ∈ Metric.ball (L : ℂ) L, (L_c s).re = -Real.log ‖(ξ_k k (Ψ_k k s) - ξ_k k c) / (ξ_k k (Ψ_k k s) + star (ξ_k k c))‖ := by
        intro c hc
        have hcU : c ∈ U_k k := hbase.2.2.1 (Multiset.mem_filter.mp hc).2
        let φ_c : ℂ → ℂ := fun s => (ξ_k k (Ψ_k k s) - ξ_k k c) / (ξ_k k (Ψ_k k s) + star (ξ_k k c))
        have hden_nz : ∀ s ∈ Metric.ball (L : ℂ) L, ξ_k k (Ψ_k k s) + star (ξ_k k c) ≠ 0 := fun s hs h0 => by
          have := congrArg Complex.re h0; simp at this
          linarith [show 0 < (ξ_k k (Ψ_k k s)).re from (hξk_bij k).mapsTo (hΨ_maps_Uk hs),
            show 0 < (ξ_k k c).re from (hξk_bij k).mapsTo hcU]
        have hφc_nz : ∀ s ∈ Metric.ball (L : ℂ) L, φ_c s ≠ 0 := fun s hs =>
          div_ne_zero (sub_ne_zero.mpr fun h0 =>
            hΨ_avoids_K s hs c hc ((hξk_bij k).injOn (hΨ_maps_Uk hs) hcU h0)) (hden_nz s hs)
        have hφc_d : DifferentiableOn ℂ φ_c (Metric.ball (L : ℂ) L) :=
          (((hξk_diff k).comp (hdiff.mono subset_union_left) hΨ_maps_Uk).sub (differentiableOn_const _)).div
            (((hξk_diff k).comp (hdiff.mono subset_union_left) hΨ_maps_Uk).add (differentiableOn_const _)) hden_nz
        obtain ⟨L₀, hL0_d, _, hL0_exp⟩ := exists_holomorphic_log_on_ball hL0 (mem_ball_self hL0) hφc_d hφc_nz
          (Complex.exp_log (hφc_nz (L : ℂ) (mem_ball_self hL0)))
        refine ⟨fun s => -L₀ s, hL0_d.neg, fun s hs => ?_⟩
        have h1 := congrArg norm (hL0_exp s hs)
        rw [Complex.norm_exp] at h1
        rw [Complex.neg_re, ← h1, Real.log_exp]
      -- Pick a list representing `K_k k` to build the finite sum `H_raw : ℂ → ℂ`!
      obtain ⟨lK, hlK⟩ := Quotient.exists_rep (K_k k)
      have hlK_mem : ∀ c ∈ lK, c ∈ K_k k := fun c hc => by rw [← hlK]; exact Multiset.mem_coe.mpr hc
      let L_of : ℂ → ℂ → ℂ := fun c s => if hc : c ∈ K_k k then (hex_log_c c hc).choose s else 0
      set h'0 : ℝ := ((K_k k).map (fun c => 2 * (ξ_k k c).re)).sum
      let H_ext : ℂ → ℂ := fun s => if 0 < s.re then (lK.map (fun c => L_of c s)).sum else (h'0 : ℂ) * s
      have hB_re_pos : ∀ s ∈ Metric.ball (L : ℂ) L, 0 < s.re := fun s hs => by
        have h1 : ‖s - (L : ℂ)‖ < L := by simpa [mem_ball, dist_eq_norm] using hs
        have h2 : ‖s - (L : ℂ)‖ ^ 2 < L ^ 2 := by nlinarith [norm_nonneg (s - (L : ℂ))]
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
          Complex.ofReal_re, Complex.ofReal_im, sub_zero] at h2
        nlinarith [sq_nonneg s.re, sq_nonneg s.im]
      have hH_diff : DifferentiableOn ℂ H_ext (Metric.ball (L : ℂ) L) := by
        have hsum_d : DifferentiableOn ℂ (fun s => (lK.map (fun c => L_of c s)).sum) (Metric.ball (L : ℂ) L) := by
          clear hlK
          induction lK with
          | nil => simpa using differentiableOn_const (0 : ℂ)
          | cons c cs ih =>
            have hcK : c ∈ K_k k := hlK_mem c List.mem_cons_self
            have h1 : DifferentiableOn ℂ (L_of c) (Metric.ball (L : ℂ) L) := by
              dsimp [L_of]; simp only [dif_pos hcK]; exact (hex_log_c c hcK).choose_spec.1
            change DifferentiableOn ℂ (fun s => L_of c s + (cs.map (fun c => L_of c s)).sum) (Metric.ball (L : ℂ) L)
            exact h1.add (ih (fun c' hc' => hlK_mem c' (List.mem_cons_of_mem c hc')))
        exact hsum_d.congr (fun s hs => if_pos (hB_re_pos s hs))
      have hH_re : ∀ s ∈ Metric.ball (L : ℂ) L, (H_ext s).re = u_k (Ψ_k k s) := fun s hs => by
        dsimp [H_ext]; rw [if_pos (hB_re_pos s hs)]
        have hsum_re : ∀ (l : List ℂ), (∀ c ∈ l, c ∈ K_k k) →
            ((l.map (fun c => L_of c s)).sum).re =
              (l.map (fun c => -Real.log ‖(ξ_k k (Ψ_k k s) - ξ_k k c) / (ξ_k k (Ψ_k k s) + star (ξ_k k c))‖)).sum := by
          intro l hl
          induction l with
          | nil => simp
          | cons c cs ih =>
            have hcK := hl c List.mem_cons_self
            simp only [List.map_cons, List.sum_cons, Complex.add_re, ih (fun c' hc' => hl c' (List.mem_cons_of_mem c hc'))]
            congr 1; dsimp [L_of]; rw [dif_pos hcK]; exact (hex_log_c c hcK).choose_spec.2 s hs
        rw [hsum_re lK hlK_mem]
        dsimp [u_k]; rw [← hlK]; rfl
      -- (4) Harnack bound `(1 - x / (2 * L)) * (u_k (Ψ_k k x) / x) ≤ h'0`:
      --     trivial when `K_k k = 0`, and via `harnack_tangent_disc_origin` when `K_k k ≠ 0`!
      have hharnack : (1 - x / (2 * L)) * (u_k (Ψ_k k (x : ℂ)) / x) ≤ h'0 := by
        by_cases hK0 : K_k k = 0
        · simp [u_k, h'0, hK0]
        · have hH_pos : ∀ s ∈ Metric.ball (L : ℂ) L, 0 < (H_ext s).re := by
            intro s hs; rw [hH_re s hs]
            have hterm_pos : ∀ c ∈ K_k k,
                0 < -Real.log ‖(ξ_k k (Ψ_k k s) - ξ_k k c) / (ξ_k k (Ψ_k k s) + star (ξ_k k c))‖ := by
              intro c hc
              have hcU : c ∈ U_k k := hbase.2.2.1 (Multiset.mem_filter.mp hc).2
              have ha_re : 0 < (ξ_k k (Ψ_k k s)).re := (hξk_bij k).mapsTo (hΨ_maps_Uk hs)
              have hb_re : 0 < (ξ_k k c).re := (hξk_bij k).mapsTo hcU
              have hden_ne : ξ_k k (Ψ_k k s) + star (ξ_k k c) ≠ 0 := fun h0 => by
                have := congrArg Complex.re h0; simp at this; linarith
              have hnum_ne : ξ_k k (Ψ_k k s) - ξ_k k c ≠ 0 := sub_ne_zero.mpr fun h0 =>
                hΨ_avoids_K s hs c hc ((hξk_bij k).injOn (hΨ_maps_Uk hs) hcU h0)
              have hlt1 : ‖(ξ_k k (Ψ_k k s) - ξ_k k c) / (ξ_k k (Ψ_k k s) + star (ξ_k k c))‖ < 1 := by
                rw [norm_div, div_lt_one (norm_pos_iff.mpr hden_ne)]
                have hsq : ‖ξ_k k (Ψ_k k s) + star (ξ_k k c)‖ ^ 2 - ‖ξ_k k (Ψ_k k s) - ξ_k k c‖ ^ 2 =
                    4 * (ξ_k k (Ψ_k k s)).re * (ξ_k k c).re := by
                  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
                    Complex.sub_re, Complex.sub_im, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
                nlinarith [norm_nonneg (ξ_k k (Ψ_k k s) + star (ξ_k k c)), norm_nonneg (ξ_k k (Ψ_k k s) - ξ_k k c)]
              exact neg_pos.mpr (Real.log_neg (norm_pos_iff.mpr (div_ne_zero hnum_ne hden_ne)) hlt1)
            obtain ⟨c₀, hc₀⟩ := Multiset.exists_mem_of_ne_zero hK0
            obtain ⟨M', hM'⟩ := Multiset.exists_cons_of_mem hc₀
            dsimp [u_k]; rw [hM', Multiset.map_cons, Multiset.sum_cons]
            have h1 := hterm_pos c₀ hc₀
            have h2 : 0 ≤ (M'.map (fun c => -Real.log ‖(ξ_k k (Ψ_k k s) - ξ_k k c) / (ξ_k k (Ψ_k k s) + star (ξ_k k c))‖)).sum :=
              Multiset.sum_nonneg fun y hy => by
                rcases Multiset.mem_map.mp hy with ⟨c, hcM, rfl⟩
                exact (hterm_pos c (by rw [hM']; exact Multiset.mem_cons_of_mem hcM)).le
            simp only [Complex.star_def] at h1 h2; linarith
          have hH0_re : (H_ext 0).re = 0 := by simp [H_ext]
          -- Verify two-sided `HasDerivAt (fun t : ℝ => (H_ext (t : ℂ)).re) h'0 0` via `tendsto_rhp_green_div_t`!
          have hH_deriv0 : HasDerivAt (fun t : ℝ => (H_ext (t : ℂ)).re) h'0 0 := by
            -- Along `t > 0`, `t * ξ_k k (Ψ_k k t) → 1`!
            have hW_rhp : ∀ᶠ (t : ℝ) in 𝓝[>] (0 : ℝ), 0 < (ξ_k k (Ψ_k k (t : ℂ))).re := by
              filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 2 * L by positivity)] with t ht
              have htB : (t : ℂ) ∈ Metric.ball (L : ℂ) L := by
                rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
                constructor <;> linarith [ht.1, ht.2]
              exact (hξk_bij k).mapsTo (hΨ_maps_Uk htB)
            have hW_asymp : Tendsto (fun t : ℝ => (t : ℂ) * ξ_k k (Ψ_k k (t : ℂ))) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
              have hΨt_tend : Tendsto (fun t : ℝ => Ψ_k k (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝[U_k k] (b_k k)) := by
                rw [tendsto_nhdsWithin_iff]; refine ⟨?_, ?_⟩
                · have hc : ContinuousAt (fun t : ℝ => Ψ_k k (t : ℂ)) 0 :=
                    ContinuousAt.comp (g := Ψ_k k) (f := fun t : ℝ => (t : ℂ))
                      (hdiff.continuousOn.continuousAt ((isOpen_ball.union isOpen_ball).mem_nhds
                        (by rw [Complex.ofReal_zero]; exact Or.inr (mem_ball_self (by norm_num)))))
                      Complex.continuous_ofReal.continuousAt
                  have h0 : Ψ_k k ((0 : ℝ) : ℂ) = b_k k := by rw [Complex.ofReal_zero]; exact h0eq
                  exact (h0 ▸ hc.tendsto).mono_left nhdsWithin_le_nhds
                · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 2 * L by positivity)] with t ht
                  exact hΨ_maps_Uk (by rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]; constructor <;> linarith [ht.1, ht.2])
              have hrat := (hξk_asymp k).comp hΨt_tend
              have hlim_exp : Tendsto (fun t : ℝ => (t : ℂ) * (1 / (1 - Complex.exp (-(t : ℂ))) - (1 / 2 : ℂ))) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
                have hslope : Tendsto (fun t : ℝ => (1 - Complex.exp (-(t : ℂ))) / (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
                  have hd : HasDerivAt (fun t : ℝ => 1 - Complex.exp (-(t : ℂ))) (1 : ℂ) 0 := by
                    have h0 : HasDerivAt (fun t : ℝ => -(t : ℂ)) (-1 : ℂ) (0 : ℝ) := by
                      have h := (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const (-1 : ℂ)
                      simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] at h
                      exact h.congr_of_eventuallyEq (Eventually.of_forall fun t => by ring)
                    have h1 := ((Complex.hasDerivAt_exp (-(0 : ℂ))).comp (0 : ℝ) h0).const_sub (1 : ℂ)
                    rw [show -(Complex.exp (-(0 : ℂ)) * (-1 : ℂ)) = (1 : ℂ) by simp] at h1
                    exact h1.congr_of_eventuallyEq (Eventually.of_forall fun t => by simp [Function.comp_def])
                  have h2 := (hasDerivAt_iff_tendsto_slope_zero.mp hd).mono_left (nhdsWithin_mono 0 fun t ht => ne_of_gt ht)
                  refine h2.congr' ?_
                  filter_upwards [self_mem_nhdsWithin] with t ht
                  simp [slope_def_field, div_eq_inv_mul, Complex.real_smul]
                have h1 := (hslope.inv₀ one_ne_zero).sub (by simpa using ((Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds).mul (tendsto_const_nhds (x := (1 / 2 : ℂ))))
                rw [inv_one, sub_zero] at h1
                refine h1.congr' ?_
                filter_upwards [self_mem_nhdsWithin] with t ht
                have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Set.mem_Ioi.mp ht).ne'
                have h1me_ne : 1 - Complex.exp (-(t : ℂ)) ≠ 0 := fun h0 => by
                  have h1 : Complex.exp (-(t : ℂ)) = 1 := (sub_eq_zero.mp h0).symm
                  have hn := congrArg norm h1
                  rw [Complex.norm_exp, Complex.neg_re, Complex.ofReal_re, norm_one] at hn
                  linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Set.mem_Ioi.mp ht))]
                field_simp [ht_ne, h1me_ne]
              have hdiv := hlim_exp.div hrat one_ne_zero
              rw [div_one] at hdiv
              refine hdiv.congr' ?_
              filter_upwards [Ioo_mem_nhdsGT (lt_min (show (0 : ℝ) < 2 * L by positivity) (by norm_num : (0 : ℝ) < 1 / 8))] with t ht
              have htB : (t : ℂ) ∈ Metric.ball (L : ℂ) L := by
                rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
                constructor <;> linarith [ht.1, lt_of_lt_of_le ht.2 (min_le_left _ _)]
              have hP_val : (P k).eval (Ψ_k k (t : ℂ)) = A_k k * (1 - (r_k k : ℂ) * Complex.exp (-(t : ℂ))) :=
                hpeq (t : ℂ) (Or.inl (ball_subset_closedBall htB))
              have hP_b : (P k).eval (b_k k) = A_k k * (1 - (r_k k : ℂ)) := by
                have h0 : b_k k = Ψ_k k 0 := h0eq.symm
                rw [h0, hpeq 0 (Or.inr (mem_closedBall_self (by norm_num))), neg_zero, Complex.exp_zero, mul_one]
              have hsub_P : (P k).eval (Ψ_k k (t : ℂ)) - (P k).eval (b_k k) = (r_k k : ℂ) * A_k k * (1 - Complex.exp (-(t : ℂ))) := by
                rw [hP_val, hP_b]; ring
              have h1me_ne : 1 - Complex.exp (-(t : ℂ)) ≠ 0 := fun h0 => by
                have h1 := congrArg norm (sub_eq_zero.mp h0).symm
                rw [Complex.norm_exp, Complex.neg_re, Complex.ofReal_re, norm_one] at h1
                linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht.1)]
              have hrA_ne : (r_k k : ℂ) * A_k k ≠ 0 :=
                mul_ne_zero (Complex.ofReal_ne_zero.mpr (hrk_Ioo k).1.ne') (norm_ne_zero_iff.mp (by rw [(hsing k).1]; exact one_ne_zero))
              have hquot : ((r_k k : ℂ) * A_k k) / ((P k).eval (Ψ_k k (t : ℂ)) - (P k).eval (b_k k)) = 1 / (1 - Complex.exp (-(t : ℂ))) := by
                rw [hsub_P]; field_simp [hrA_ne, h1me_ne]; exact div_self hrA_ne
              have hξ_ne : ξ_k k (Ψ_k k (t : ℂ)) ≠ 0 := fun h0 => by
                have hre : 0 < (ξ_k k (Ψ_k k (t : ℂ))).re := (hξk_bij k).mapsTo (hΨ_maps_Uk htB)
                rw [h0, Complex.zero_re] at hre; exact lt_irrefl 0 hre
              have hfac_ne : (1 / (1 - Complex.exp (-(t : ℂ))) - (1 / 2 : ℂ)) ≠ 0 := fun h0 => by
                have h1 : 1 / (1 - Complex.exp (-(t : ℂ))) = (1 / 2 : ℂ) := sub_eq_zero.mp h0
                have h2 : 1 - Complex.exp (-(t : ℂ)) = 2 := by
                  have := (div_eq_iff h1me_ne).mp h1; linear_combination -2 * this
                have h3 : Complex.exp (-(t : ℂ)) = -1 := by linear_combination -h2
                have h4 := congrArg Complex.re h3
                rw [Complex.exp_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im, neg_zero, Real.cos_zero, mul_one] at h4
                simp at h4
                linarith [Real.exp_pos (-t)]
              have h2m_ne : (2 : ℂ) - (1 - Complex.exp (-(t : ℂ))) ≠ 0 := fun h0 => hfac_ne (by
                rw [div_sub_div _ _ h1me_ne two_ne_zero]
                rw [show (1 : ℂ) * 2 - (1 - Complex.exp (-(t : ℂ))) * 1 = 2 - (1 - Complex.exp (-(t : ℂ))) by ring, h0, zero_div])
              simp only [Pi.div_apply, Function.comp_apply, hquot]
              field_simp [hξ_ne, hfac_ne, h2m_ne]
            have hright : Tendsto (fun t : ℝ => ((H_ext (t : ℂ)).re - (H_ext 0).re) / t) (𝓝[>] (0 : ℝ)) (𝓝 h'0) := by
              have hsum_lim : ∀ (l : List ℂ), (∀ c ∈ l, c ∈ K_k k) →
                  Tendsto (fun t : ℝ => (l.map (fun c => -Real.log ‖(ξ_k k (Ψ_k k (t : ℂ)) - ξ_k k c) / (ξ_k k (Ψ_k k (t : ℂ)) + star (ξ_k k c))‖)).sum / t)
                    (𝓝[>] (0 : ℝ)) (𝓝 (l.map (fun c => 2 * (ξ_k k c).re)).sum) := by
                intro l hl
                induction l with
                | nil => simp [tendsto_const_nhds]
                | cons c cs ih =>
                  have hcU : c ∈ U_k k := hbase.2.2.1 (Multiset.mem_filter.mp (hl c List.mem_cons_self)).2
                  have h1 := tendsto_rhp_green_div_t ((hξk_bij k).mapsTo hcU) hW_rhp hW_asymp
                  have h2 := ih (fun c' hc' => hl c' (List.mem_cons_of_mem c hc'))
                  simpa [add_div] using h1.add h2
              have htot := hsum_lim lK hlK_mem
              have hh'0_eq : (lK.map (fun c => 2 * (ξ_k k c).re)).sum = h'0 := by dsimp [h'0]; rw [← hlK]; rfl
              rw [hh'0_eq] at htot
              refine htot.congr' ?_
              filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 2 * L by positivity)] with t ht
              have htB : (t : ℂ) ∈ Metric.ball (L : ℂ) L := by
                rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
                constructor <;> linarith [ht.1, ht.2]
              rw [hH0_re, sub_zero, hH_re (t : ℂ) htB]; dsimp [u_k]; rw [← hlK]; rfl
            have hleft : Tendsto (fun t : ℝ => ((H_ext (t : ℂ)).re - (H_ext 0).re) / t) (𝓝[<] (0 : ℝ)) (𝓝 h'0) := by
              refine tendsto_const_nhds.congr' ?_
              filter_upwards [self_mem_nhdsWithin] with t ht
              have htle : ¬ (0 < t) := not_lt.mpr (Set.mem_Iio.mp ht).le
              rw [hH0_re, sub_zero]; dsimp [H_ext]; rw [if_neg htle]
              simp [mul_div_cancel_right₀ _ (Set.mem_Iio.mp ht).ne]
            rw [hasDerivAt_iff_tendsto_slope_zero]
            have hcomb : Tendsto (fun t : ℝ => ((H_ext (t : ℂ)).re - (H_ext 0).re) / t) (𝓝[≠] (0 : ℝ)) (𝓝 h'0) := by
              have hu : (Set.Iio (0 : ℝ) ∪ Set.Ioi (0 : ℝ)) = ({0}ᶜ : Set ℝ) := by
                ext t; simp only [Set.mem_union, Set.mem_Iio, Set.mem_Ioi, Set.mem_compl_iff, Set.mem_singleton_iff]
                exact ne_iff_lt_or_gt.symm
              have hsup : 𝓝[≠] (0 : ℝ) = 𝓝[<] (0 : ℝ) ⊔ 𝓝[>] (0 : ℝ) := by
                rw [← nhdsWithin_union, hu]
              rw [hsup]; exact tendsto_sup.mpr ⟨hleft, hright⟩
            refine hcomb.congr' ?_
            filter_upwards [self_mem_nhdsWithin] with t ht
            simp [slope_def_field, div_eq_inv_mul, smul_eq_mul]
          have hh := harnack_tangent_disc_origin hL0 hx0 (by linarith) hH_diff hH_pos hH0_re hH_deriv0
          rwa [hH_re (x : ℂ) (by rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]; constructor <;> linarith)] at hh
      -- Combine `hharnack`, `hblaschke`, and `hlog_close`!
      have h1mx_pos : 0 < 1 - x / (2 * L) := by rw [sub_pos, div_lt_one (by positivity)]; linarith
      have hclose : Real.log (Real.sinh (x - S) / (x - S)) - ε * x / (1 - x / (2 * L)) < -Real.log (β_m m) := by
        have h1 : |-Real.log (β_m m) - Real.log (Real.sinh (x - S) / (x - S))| < ε * x / (1 - x / (2 * L)) := by
          simpa [Real.dist_eq] using hlog_close
        linarith [(abs_lt.mp h1).1]
      have hstep : (1 - x / (2 * L)) * (Real.log (Real.sinh (x - S) / (x - S)) / x) - ε =
          (1 - x / (2 * L)) * ((Real.log (Real.sinh (x - S) / (x - S)) - ε * x / (1 - x / (2 * L))) / x) := by
        have h2Lx : 2 * L - x ≠ 0 := by linarith
        field_simp [hx0.ne', h1mx_pos.ne', h2Lx]
      have hle1 : (1 - x / (2 * L)) * ((Real.log (Real.sinh (x - S) / (x - S)) - ε * x / (1 - x / (2 * L))) / x) ≤
          (1 - x / (2 * L)) * (u_k (Ψ_k k (x : ℂ)) / x) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hclose.le.trans hblaschke) hx0.le) h1mx_pos.le
      have hfinal := (hstep.le.trans hle1).trans hharnack
      simpa [h'0, k] using hfinal
    -- Shift back from `m` to `k`:
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hev_m
    refine Filter.eventually_atTop.mpr ⟨N₀ + M, fun k hk => ?_⟩
    have h1 := hM (k - N₀) (by omega)
    rwa [show N₀ + (k - N₀) = k by omega] at h1
  -- Step 5: Let `L → ∞` then `x → ∞` in `hsum_lower` to get `∀ ε > 0, ∀ᶠ k, 1 - ε ≤ ∑_{c ∈ K_k} 2 (ξ_k c).re`!
  have hsum_ge1 : ∀ ε > 0, ∀ᶠ k in atTop, 1 - ε ≤ ((K_k k).map (fun c => 2 * (ξ_k k c).re)).sum := by
    intro ε hε
    obtain ⟨x, hxS, hx_close⟩ : ∃ x > S, 1 - ε / 3 ≤ Real.log (Real.sinh (x - S) / (x - S)) / x := by
      have hlim := (hyperbolic_deriv_exp_halfplane S).2
      obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp ((hlim.eventually (Ioi_mem_nhds (by linarith : 1 - ε / 3 < 1))).and
        (Filter.eventually_gt_atTop (S + 1)))
      exact ⟨X, by linarith [(hX X le_rfl).2], (hX X le_rfl).1.le⟩
    have hx0 : 0 < x := lt_trans hS_pos hxS
    -- Pick `L > x` so `(x / (2 L)) * |log(sinh(x-S)/(x-S)) / x| ≤ ε / 3`!
    set val : ℝ := Real.log (Real.sinh (x - S) / (x - S)) / x
    set L : ℝ := max (x + 1) (3 * x * (|val| + 1) / (2 * ε))
    have hLx : x < L := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hL_ge : 3 * x * (|val| + 1) / (2 * ε) ≤ L := le_max_right _ _
    have hL0 : 0 < L := lt_trans hx0 hLx
    filter_upwards [hsum_lower x hxS L hLx (ε / 3) (by positivity)] with k hk
    have hdrop : (x / (2 * L)) * |val| ≤ ε / 3 := by
      have h1 : 3 * x * (|val| + 1) ≤ L * (2 * ε) := (div_le_iff₀ (by positivity)).mp hL_ge
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [abs_nonneg val]
    have hval_le : val ≤ |val| := le_abs_self val
    have h1 : 1 - ε ≤ (1 - x / (2 * L)) * val - ε / 3 := by
      have hpos_x2L : 0 ≤ x / (2 * L) := by positivity
      nlinarith
    exact h1.trans hk
  -- Assemble ALL conclusions of `thm_1_2_subseq_sharp_lower`!
  refine ⟨A, Ψ, ξ_k, hA_S, hAk_lim, hnoHoles, h0_dom, hg_maps, hF_diff, hF0, hdF0, hlift,
    hΨ_diff, hΨ_maps, hΨ_inj, hΨ_F, hΨ_real, hΨ0, hdΨ0, ?_, ?_, ?_⟩
  · filter_upwards [hVk_sub_Uk] with k hsub
    exact ⟨hUk_noHoles k, hξk_diff k, hξk_bij k, hsub, hξk_asymp k, hξk_bd k⟩
  · -- Conclusion (4): `liminf (∑ 2 (ξ_k c).re) * (‖P_k'(b_k)‖ / r_k) ≥ 1`!
    intro ε hε
    have hratio : Tendsto (fun k => ‖(P k).derivative.eval (b_k k)‖ / r_k k) atTop (𝓝 1) := by
      have hn : Tendsto (fun k => ‖(P k).derivative.eval (b_k k)‖) atTop (𝓝 1) := by
        simpa [Function.comp_def, norm_one] using (continuous_norm.tendsto 1).comp hP'bk_lim
      have hd := hn.div hrk_lim one_ne_zero
      rw [div_one] at hd; exact hd
    set η : ℝ := min (ε / 4) (1 / 4)
    have hη0 : 0 < η := lt_min (by positivity) (by norm_num)
    filter_upwards [hsum_ge1 η hη0, hratio.eventually (Ioi_mem_nhds (by linarith : 1 - η < 1))] with k hsum hrat
    have hsum_nn : 0 ≤ ((K_k k).map (fun c => 2 * (ξ_k k c).re)).sum := by linarith [min_le_right (ε / 4) (1 / 4)]
    have h1 : (1 - η) * (1 - η) ≤ ((K_k k).map (fun c => 2 * (ξ_k k c).re)).sum * (‖(P k).derivative.eval (b_k k)‖ / r_k k) :=
      mul_le_mul hsum hrat.le (by linarith [min_le_right (ε / 4) (1 / 4)]) hsum_nn
    have h2 : 1 - ε ≤ (1 - η) * (1 - η) := by nlinarith [min_le_left (ε / 4) (1 / 4), sq_nonneg η]
    exact h2.trans h1
  · -- Conclusion (5): `liminf (d_k - 1)⁻¹ * ∑_{c ∈ K_k} ‖c / d_k‖⁻¹ ^ 2 ≥ 1`!
    intro ε hε
    set η : ℝ := min (ε / 8) (1 / 8)
    have hη0 : 0 < η := lt_min (by positivity) (by norm_num)
    have hratio_sq : Tendsto (fun k => (r_k k / ‖(P k).derivative.eval (b_k k)‖) ^ 2) atTop (𝓝 1) := by
      have hn : Tendsto (fun k => ‖(P k).derivative.eval (b_k k)‖) atTop (𝓝 1) := by
        simpa [Function.comp_def, norm_one] using (continuous_norm.tendsto 1).comp hP'bk_lim
      simpa using (hrk_lim.div hn one_ne_zero).pow 2
    have hd_ratio : Tendsto (fun k => ((d k - 1 : ℕ) : ℝ) / (d k : ℝ)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun k => 1 - (d k : ℝ)⁻¹) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp hd_inf)
      rw [sub_zero] at h1
      refine h1.congr fun k => ?_
      have hd_p : (0 : ℝ) < (d k : ℝ) := Nat.cast_pos.mpr (by have := hd2 k; omega)
      rw [Nat.cast_sub (by have := hd2 k; omega), Nat.cast_one]; field_simp [hd_p.ne']
    filter_upwards [hsum_ge1 η hη0, hVk_sub_Uk,
      hratio_sq.eventually (Iio_mem_nhds (by linarith : (1 : ℝ) < 1 + η)),
      hd_ratio.eventually (Ioi_mem_nhds (by linarith : 1 - η < 1)),
      hbk_lim.eventually (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one),
      hd_inf.eventually (Filter.eventually_gt_atTop (J / ((1 - δ) * η)))] with k hsum hsub hrat_lt hdr_gt hbk1 hd_big
    have hd_pos : (0 : ℝ) < (d k : ℝ) := Nat.cast_pos.mpr (by have := hd2 k; omega)
    have hn_pos : (0 : ℝ) < ((d k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by have := hd2 k; omega)
    -- Every `c ∈ K_k k` satisfies `‖c‖ > 1 / η`, so `‖c - b_k k‖ ≥ (1 - η) ‖c‖`!
    have hterm_le : ∀ c ∈ K_k k,
        2 * (ξ_k k c).re ≤
          ((r_k k / ‖(P k).derivative.eval (b_k k)‖) ^ 2 / (1 - η) ^ 2) *
          ((d k : ℝ)⁻¹ * (‖c / (d k : ℂ)‖⁻¹ ^ 2)) := by
      intro c hc
      have hcU : c ∈ U_k k := hsub (Multiset.mem_filter.mp hc).2
      have hbd := hξk_bd k c hcU
      have hc_crit : (P k).derivative.eval c = 0 := by
        have hP'_ne : (P k).derivative ≠ 0 := fun h0 => by
          have := congrArg (fun q : ℂ[X] => q.eval 0) h0; simp [(hnorm k).2.2] at this
        exact (Polynomial.mem_roots hP'_ne).mp (Multiset.mem_filter.mp hc).1
      have hPc_ge : 1 - δ < ‖(P k).eval c‖ := by
        have hball : (P k).eval c ∈ Metric.ball (A_k k) δ :=
          connectedComponentIn_subset ((P k).eval ⁻¹' Metric.ball (A_k k) δ) _ (Multiset.mem_filter.mp hc).2
        have h1 : ‖(P k).eval c - A_k k‖ < δ := by simpa [mem_ball, dist_eq_norm] using hball
        have htri := norm_sub_norm_le (A_k k) ((P k).eval c)
        rw [(hsing k).1, norm_sub_rev] at htri; linarith
      have hc_pos : 0 < ‖c‖ := lt_of_lt_of_le (by norm_num) (first_inverse_crit_ge_quarter (hnorm k) (hinv k) hc_crit)
      have hsec : ‖(P k).eval c‖ / ‖c‖ ≤ dualSmaleD0 (P k) := by
        have := (dualSmaleD_attained (d k) (hd2 k) (P k) (hnorm k).1 0 (by rw [(hnorm k).2.2]; exact one_ne_zero)).2.2.2.2 c hc_crit
        simpa [secantRatio, (hnorm k).2.1, (hnorm k).2.2, dualSmaleD0] using this
      have hc_big : 1 / η < ‖c‖ := by
        have h1 : ‖(P k).eval c‖ ≤ dualSmaleD0 (P k) * ‖c‖ := (div_le_iff₀ hc_pos).mp hsec
        have hd_p : (0 : ℝ) < (d k : ℝ) := Nat.cast_pos.mpr (by have := hd2 k; omega)
        have h2 : (d k : ℝ) * (1 - δ) < J * ‖c‖ := by nlinarith [hD_le k]
        have h3 : J / η < (d k : ℝ) * (1 - δ) := by
          have := (div_lt_iff₀ (mul_pos (by linarith) hη0)).mp hd_big
          rw [div_lt_iff₀ hη0]; linarith
        rw [div_lt_iff₀ hη0]
        have h4 : J < J * ‖c‖ * η := by
          have := (div_lt_iff₀ hη0).mp h3; nlinarith
        nlinarith
      have hcb_ge : (1 - η) * ‖c‖ ≤ ‖c - b_k k‖ := by
        have hbk_lt1 : ‖b_k k‖ < 1 := mem_ball_zero_iff.mp hbk1
        have htri := norm_sub_norm_le c (b_k k)
        have h1 : 1 < ‖c‖ * η := (div_lt_iff₀ hη0).mp hc_big
        linarith
      have h1mη_pos : 0 < 1 - η := by linarith [min_le_right (ε / 8) (1 / 8)]
      have hcb_pos : 0 < ‖c - b_k k‖ := by nlinarith
      have hsq_le : ((1 - η) * ‖c‖) ^ 2 ≤ ‖c - b_k k‖ ^ 2 := pow_le_pow_left₀ (by positivity) hcb_ge 2
      have hinv_le : 1 / ‖c - b_k k‖ ^ 2 ≤ 1 / ((1 - η) ^ 2 * ‖c‖ ^ 2) := by
        rw [mul_pow] at hsq_le; exact one_div_le_one_div_of_le (by positivity) hsq_le
      have hrew_c : (d k : ℝ) * (1 / ‖c‖ ^ 2) = (d k : ℝ)⁻¹ * (‖c / (d k : ℂ)‖⁻¹ ^ 2) := by
        rw [norm_div, Complex.norm_natCast, inv_div, div_pow]; field_simp [hd_pos.ne', hc_pos.ne']
      calc 2 * (ξ_k k c).re
          ≤ (d k : ℝ) * (r_k k / ‖(P k).derivative.eval (b_k k)‖) ^ 2 * (1 / ‖c - b_k k‖ ^ 2) := by
            simpa [mul_div_assoc, div_eq_mul_inv] using hbd
        _ ≤ (d k : ℝ) * (r_k k / ‖(P k).derivative.eval (b_k k)‖) ^ 2 * (1 / ((1 - η) ^ 2 * ‖c‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hinv_le (by positivity)
        _ = ((r_k k / ‖(P k).derivative.eval (b_k k)‖) ^ 2 / (1 - η) ^ 2) * ((d k : ℝ) * (1 / ‖c‖ ^ 2)) := by
            rw [one_div, mul_inv]; ring
        _ = _ := by rw [hrew_c]
    -- Sum `hterm_le` over `K_k k`!
    have hsum_le : ((K_k k).map (fun c => 2 * (ξ_k k c).re)).sum ≤
        ((r_k k / ‖(P k).derivative.eval (b_k k)‖) ^ 2 / (1 - η) ^ 2) *
        (((d k - 1 : ℕ) : ℝ) / (d k : ℝ)) *
        ((((d k - 1 : ℕ) : ℝ)⁻¹) * ((K_k k).map (fun c => ‖c / (d k : ℂ)‖⁻¹ ^ 2)).sum) := by
      have hstep1 : ((K_k k).map (fun c => 2 * (ξ_k k c).re)).sum ≤
          ((K_k k).map (fun c =>
            ((r_k k / ‖(P k).derivative.eval (b_k k)‖) ^ 2 / (1 - η) ^ 2) *
            ((d k : ℝ)⁻¹ * (‖c / (d k : ℂ)‖⁻¹ ^ 2)))).sum :=
        Multiset.sum_map_le_sum_map _ _ hterm_le
      have hconst_pull : ∀ (M : Multiset ℂ) (a : ℝ), (M.map (fun c => a * (‖c / (d k : ℂ)‖⁻¹ ^ 2))).sum =
          a * (M.map (fun c => ‖c / (d k : ℂ)‖⁻¹ ^ 2)).sum := fun M a => by
        induction M using Multiset.induction_on with
        | empty => simp
        | cons x s ih => simp only [Multiset.map_cons, Multiset.sum_cons, ih, mul_add]
      have hrew : ((K_k k).map (fun c => ((r_k k / ‖(P k).derivative.eval (b_k k)‖) ^ 2 / (1 - η) ^ 2) *
            ((d k : ℝ)⁻¹ * (‖c / (d k : ℂ)‖⁻¹ ^ 2)))).sum =
          (((r_k k / ‖(P k).derivative.eval (b_k k)‖) ^ 2 / (1 - η) ^ 2) * (d k : ℝ)⁻¹) *
            ((K_k k).map (fun c => ‖c / (d k : ℂ)‖⁻¹ ^ 2)).sum := by
        rw [← hconst_pull]; congr 1; apply Multiset.map_congr rfl; intro c _; ring
      rw [hrew] at hstep1
      have hrew2 : (((r_k k / ‖(P k).derivative.eval (b_k k)‖) ^ 2 / (1 - η) ^ 2) * (d k : ℝ)⁻¹) =
          ((r_k k / ‖(P k).derivative.eval (b_k k)‖) ^ 2 / (1 - η) ^ 2) * (((d k - 1 : ℕ) : ℝ) / (d k : ℝ)) *
          ((d k - 1 : ℕ) : ℝ)⁻¹ := by
        field_simp [hd_pos.ne', hn_pos.ne']
      rw [hrew2, mul_assoc] at hstep1; exact hstep1
    set S_val : ℝ := (((d k - 1 : ℕ) : ℝ)⁻¹) * ((K_k k).map (fun c => ‖c / (d k : ℂ)‖⁻¹ ^ 2)).sum
    have hS_nn : 0 ≤ S_val := mul_nonneg (inv_nonneg.mpr hn_pos.le) (Multiset.sum_nonneg fun y hy => by
      rcases Multiset.mem_map.mp hy with ⟨_, _, rfl⟩; exact sq_nonneg _)
    have h1mη_pos : 0 < 1 - η := by linarith [min_le_right (ε / 8) (1 / 8)]
    have hfac_le : ((r_k k / ‖(P k).derivative.eval (b_k k)‖) ^ 2 / (1 - η) ^ 2) * (((d k - 1 : ℕ) : ℝ) / (d k : ℝ)) ≤
        (1 + η) / (1 - η) ^ 2 := by
      have h_le1 : ((d k - 1 : ℕ) : ℝ) / (d k : ℝ) ≤ 1 := by
        rw [div_le_one hd_pos]; exact_mod_cast Nat.sub_le (d k) 1
      have h1 : (r_k k / ‖(P k).derivative.eval (b_k k)‖) ^ 2 / (1 - η) ^ 2 ≤ (1 + η) / (1 - η) ^ 2 :=
        div_le_div_of_nonneg_right hrat_lt.le (sq_nonneg _)
      have h2 := mul_le_mul_of_nonneg_left h_le1 (show 0 ≤ (r_k k / ‖(P k).derivative.eval (b_k k)‖) ^ 2 / (1 - η) ^ 2 by positivity)
      linarith
    have hcomb : 1 - η ≤ ((1 + η) / (1 - η) ^ 2) * S_val :=
      hsum.trans (hsum_le.trans (mul_le_mul_of_nonneg_right hfac_le hS_nn))
    have hnum_le : (1 - ε) * ((1 + η) / (1 - η) ^ 2) ≤ 1 - η := by
      rw [← mul_div_assoc, div_le_iff₀ (sq_pos_of_pos h1mη_pos)]
      have hη1 : η ≤ ε / 8 := min_le_left _ _
      have hη2 : η ≤ 1 / 8 := min_le_right _ _
      nlinarith [sq_nonneg η]
    have hfac_pos : 0 < (1 + η) / (1 - η) ^ 2 := by positivity
    nlinarith

/-- **Uniform Compact Support Box in First Inverse Units (from Proposition 3.1):**
    For every normalized degree-`d` polynomial (`d ≥ 2`) in first inverse units (`ρ = 1`) with
    `d * D(P) ≤ J` (`J ≥ 1`), every critical copy `c ∈ criticalCopies P` lies in the uniform
    compact box `‖c / d‖ ≤ C_J` and `‖P(c)‖ ≤ J * C_J`! -/
lemma first_inverse_uniform_box {J : ℝ} (hJ : 1 ≤ J) :
    ∃ C_box : ℝ, 0 < C_box ∧
      ∀ (d : ℕ), 2 ≤ d → ∀ (P : ℂ[X]), IsNormalized d P →
        (∃ f, IsFirstInverseBranch P f 1) → (d : ℝ) * dualSmaleD0 P ≤ J →
        ∀ c ∈ criticalCopies P, ‖c / (d : ℂ)‖ ≤ C_box ∧ ‖P.eval c‖ ≤ C_box := by
  let C_R : ℝ := 4 * (4 * (2 * J)) ^ (25 * J ^ 2)
  have hCR_pos : 0 < C_R := by dsimp [C_R]; positivity
  refine ⟨J * C_R, by positivity, fun d hd P hP ⟨f, hinv⟩ hD_le c hc => ?_⟩
  obtain ⟨f', ρ', v', c₁', hinv', _, _, hratio_lo, _⟩ :=
    prop_3_1_lemniscate_scale_given_conformal section2_conformal_height_fact d hd P hP
  -- Uniqueness of first inverse radius (`ρ' = 1`)!
  have hρ'_eq : ρ' = 1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hinv'.2.2.2.2 1 f hlt hinv.2.1 hinv.2.2.1 hinv.2.2.2.1
    · exact hinv.2.2.2.2 ρ' f' hgt hinv'.2.1 hinv'.2.2.1 hinv'.2.2.2.1
  rw [hρ'_eq, mul_one] at hratio_lo
  set X : ℝ := (d : ℝ) * dualSmaleD0 P
  set K : ℝ := 4 * (2 * X) ^ (1 / ((d - 1 : ℕ) : ℝ))
  have hX_pos : 0 < X := by
    have hlin := thm_1_3_linear_bound_unconditional d hd P hP.1 0 (by rw [hP.2.2]; exact one_ne_zero)
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    dsimp [X, dualSmaleD0] at *; rw [div_lt_iff₀ (by positivity)] at hlin; linarith
  have hK_le : K ≤ 4 * (2 * J) := by
    dsimp [K]
    have h2X_le : 2 * X ≤ 2 * J := by linarith
    have hexp_le1 : 1 / ((d - 1 : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one (Nat.cast_pos.mpr (by omega))]; exact_mod_cast (show 1 ≤ d - 1 by omega)
    have hexp_nn : 0 ≤ 1 / ((d - 1 : ℕ) : ℝ) := by positivity
    have h1 : (2 * X) ^ (1 / ((d - 1 : ℕ) : ℝ)) ≤ (2 * J) ^ (1 / ((d - 1 : ℕ) : ℝ)) :=
      Real.rpow_le_rpow (by positivity) h2X_le hexp_nn
    have h2 : (2 * J) ^ (1 / ((d - 1 : ℕ) : ℝ)) ≤ (2 * J) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_le1
    rw [Real.rpow_one] at h2; linarith
  have hK_ge1 : 1 ≤ K := by
    dsimp [K]
    have h2X_ge : 4 / 5 ≤ 2 * X := by
      have hlin := thm_1_3_linear_bound_unconditional d hd P hP.1 0 (by rw [hP.2.2]; exact one_ne_zero)
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
      dsimp [X, dualSmaleD0] at *; rw [div_lt_iff₀ (by positivity)] at hlin; linarith
    have h1 : (4 / 5 : ℝ) ^ (1 : ℝ) ≤ (2 * X) ^ (1 / ((d - 1 : ℕ) : ℝ)) := by
      have hexp_le1 : 1 / ((d - 1 : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one (Nat.cast_pos.mpr (by omega))]; exact_mod_cast (show 1 ≤ d - 1 by omega)
      by_cases h2X1 : 1 ≤ 2 * X
      · calc (4 / 5 : ℝ) ^ (1 : ℝ) = 4 / 5 := Real.rpow_one _
          _ ≤ 1 := by norm_num
          _ ≤ (2 * X) ^ (1 / ((d - 1 : ℕ) : ℝ)) := Real.one_le_rpow h2X1 (by positivity)
      · push_neg at h2X1
        calc (4 / 5 : ℝ) ^ (1 : ℝ) ≤ (2 * X) ^ (1 : ℝ) := by rw [Real.rpow_one, Real.rpow_one]; linarith
          _ ≤ (2 * X) ^ (1 / ((d - 1 : ℕ) : ℝ)) := Real.rpow_le_rpow_of_exponent_ge (by positivity) h2X1.le hexp_le1
    rw [Real.rpow_one] at h1; linarith
  have hKpow_le : K ^ (25 * X ^ 2) ≤ (4 * (2 * J)) ^ (25 * J ^ 2) := by
    calc K ^ (25 * X ^ 2) ≤ (4 * (2 * J)) ^ (25 * X ^ 2) := Real.rpow_le_rpow (by linarith) hK_le (by positivity)
      _ ≤ (4 * (2 * J)) ^ (25 * J ^ 2) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith)
  have hR_pos : 0 < maxCritRadius P := by
    have hP'_ne : P.derivative ≠ 0 := fun h0 => by
      have := congrArg (fun q : ℂ[X] => q.eval 0) h0; simp [hP.2.2] at this
    have hc_crit : c ∈ criticalPoints P := (Polynomial.mem_roots hP'_ne).mp hc
    have hc_pos : 0 < ‖c‖ := lt_of_lt_of_le (by norm_num) (first_inverse_crit_ge_quarter hP hinv hc_crit)
    have hfin : (criticalPoints P).Finite := (dualSmaleD_attained d hd P hP.1 0 (by rw [hP.2.2]; exact one_ne_zero)).1
    exact lt_of_lt_of_le hc_pos (le_csSup (hfin.image _).bddAbove ⟨c, hc_crit, rfl⟩)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hR_div_d : maxCritRadius P / (d : ℝ) ≤ C_R := by
    have h1 : 1 / C_R ≤ (d : ℝ) / maxCritRadius P :=
      (one_div_le_one_div_of_le (by positivity) (by dsimp [C_R]; linarith)).trans hratio_lo
    rw [div_le_div_iff₀ hCR_pos hR_pos] at h1
    rw [div_le_iff₀ hd_pos]; linarith
  have hP'_ne : P.derivative ≠ 0 := fun h0 => by
    have := congrArg (fun q : ℂ[X] => q.eval 0) h0; simp [hP.2.2] at this
  have hc_crit : c ∈ criticalPoints P := (Polynomial.mem_roots hP'_ne).mp hc
  have hfin : (criticalPoints P).Finite := (dualSmaleD_attained d hd P hP.1 0 (by rw [hP.2.2]; exact one_ne_zero)).1
  have hc_le_R : ‖c‖ ≤ maxCritRadius P := le_csSup (hfin.image _).bddAbove ⟨c, hc_crit, rfl⟩
  have hcd_le : ‖c / (d : ℂ)‖ ≤ C_R := by
    rw [norm_div, Complex.norm_natCast]; exact (div_le_div_of_nonneg_right hc_le_R hd_pos.le).trans hR_div_d
  have hPc_le : ‖P.eval c‖ ≤ J * C_R := by
    have hc_pos : 0 < ‖c‖ := lt_of_lt_of_le (by norm_num) (first_inverse_crit_ge_quarter hP hinv hc_crit)
    have hsec : ‖P.eval c‖ / ‖c‖ ≤ dualSmaleD0 P := by
      have := (dualSmaleD_attained d hd P hP.1 0 (by rw [hP.2.2]; exact one_ne_zero)).2.2.2.2 c hc_crit
      simpa [secantRatio, hP.2.1, hP.2.2, dualSmaleD0] using this
    have h1 : ‖P.eval c‖ ≤ dualSmaleD0 P * ‖c‖ := (div_le_iff₀ hc_pos).mp hsec
    have h2 : ‖c‖ ≤ C_R * (d : ℝ) :=
      (div_le_iff₀ hd_pos).mp (by rw [← Complex.norm_natCast, ← norm_div]; exact hcd_le)
    nlinarith [norm_nonneg c]
  exact ⟨hcd_le.trans (by nlinarith), hPc_le⟩

/-- **Theorem 1.2 Part 1 & Part 2(b) Subsequence Concentration (`thm_1_2_subseq_q_ge_one_and_support_T_A`):**
    Along any normalized first-inverse-unit sequence `P_k` (`d_k → ∞`, `d_k * D(P_k) → q`),
    with `f_k → g` locally uniformly on `𝔻`, first singular targets `A_k → A`, and empirical
    joint law converging weakly to `μ` on continuous bounded functions:
    1. **`1 ≤ q`**;
    2. When `q = 1`: **`μ` vanishes on every continuous bounded `φ` that is `≥ 0` on the compact
       box `K_box` and vanishes on `𝕋 × {A}`**! -/
theorem thm_1_2_subseq_q_ge_one_and_support_T_A
    (d : ℕ → ℕ) (P : ℕ → ℂ[X]) (f : ℕ → ℂ → ℂ) (A_k c_k : ℕ → ℂ) (g : ℂ → ℂ) (A : ℂ) (q : ℝ)
    (hd2 : ∀ k, 2 ≤ d k) (hd_inf : Tendsto (fun k => (d k : ℝ)) atTop atTop)
    (hnorm : ∀ k, IsNormalized (d k) (P k))
    (hinv : ∀ k, IsFirstInverseBranch (P k) (f k) 1)
    (hsing : ∀ k, IsFirstSingularTarget (P k) (f k) 1 (A_k k) (c_k k))
    (hD_lim : Tendsto (fun k => (d k : ℝ) * dualSmaleD0 (P k)) atTop (𝓝 q))
    (hflim : TendstoLocallyUniformlyOn f g atTop (Metric.ball 0 1))
    (hAk_lim : Tendsto A_k atTop (𝓝 A))
    (μ : (ℂ × ℂ → ℝ) → ℝ)
    (hweak : ∀ φ : ℂ × ℂ → ℝ, Continuous φ → (∃ M : ℝ, ∀ p, |φ p| ≤ M) →
      Tendsto (fun k =>
        (((d k - 1 : ℕ) : ℝ)⁻¹) *
          ((criticalCopies (P k)).map (fun c => φ (c / (d k : ℂ), (P k).eval c))).sum)
        atTop (𝓝 (μ φ))) :
    1 ≤ q ∧
    ∃ C_box : ℝ, 0 < C_box ∧
      (∀ᶠ k in atTop, ∀ c ∈ criticalCopies (P k), ‖c / (d k : ℂ)‖ ≤ C_box ∧ ‖(P k).eval c‖ ≤ C_box) ∧
      (q = 1 → ∀ φ : ℂ × ℂ → ℝ, Continuous φ → (∃ M : ℝ, ∀ p, |φ p| ≤ M) →
        (∀ p ∈ Metric.closedBall (0 : ℂ) C_box ×ˢ Metric.closedBall (0 : ℂ) C_box, 0 ≤ φ p) →
        (∀ u : ℂ, ‖u‖ = 1 → φ (u, A) = 0) → μ φ = 0) := by
  have hq_pos : 0 < q := by
    have hge : ∀ k, 2 / 5 ≤ (d k : ℝ) * dualSmaleD0 (P k) := fun k => by
      have hlin := thm_1_3_linear_bound_unconditional (d k) (hd2 k) (P k) (hnorm k).1 0 (by rw [(hnorm k).2.2]; exact one_ne_zero)
      have hd_p : (0 : ℝ) < (d k : ℝ) := Nat.cast_pos.mpr (by have := hd2 k; omega)
      dsimp [dualSmaleD0] at *; rw [div_lt_iff₀ (by positivity)] at hlin; linarith
    have := ge_of_tendsto hD_lim (Eventually.of_forall hge); linarith
  have hA_norm : ‖A‖ = 1 := by
    have h1 : Tendsto (fun k => (1 : ℝ)) atTop (𝓝 ‖A‖) :=
      ((continuous_norm.tendsto A).comp hAk_lim).congr fun k => (hsing k).1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  set J : ℝ := max q 1 + 1
  have hJ : 1 ≤ J := by dsimp [J]; linarith [le_max_right q 1]
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp (hD_lim.eventually (Iio_mem_nhds (show q < J by dsimp [J]; linarith [le_max_left q 1])))
  obtain ⟨C_box, hCbox_pos, hbox⟩ := first_inverse_uniform_box hJ
  have hev_box : ∀ᶠ k in atTop, ∀ c ∈ criticalCopies (P k), ‖c / (d k : ℂ)‖ ≤ C_box ∧ ‖(P k).eval c‖ ≤ C_box :=
    Filter.eventually_atTop.mpr ⟨N0, fun k hk => hbox (d k) (hd2 k) (P k) (hnorm k) ⟨f k, hinv k⟩ (hN0 k hk).le⟩
  -- Build a bounded-truncated functional `μ_b φ := μ (fun p => φ (clamp p))` so we can apply `weak_limit_q_ge_one_and_support_T_A`
  -- on the compact cone `K_cone := {p ∈ closedBall 0 C_box ×ˢ closedBall 0 C_box | ‖p.2‖ ≤ q * ‖p.1‖}`!
  let clamp1 : ℂ → ℂ := fun z => if ‖z‖ ≤ C_box then z else ((C_box / ‖z‖ : ℝ) : ℂ) * z
  have hclamp_cont : Continuous clamp1 := by
    -- Write `clamp1 z = (min 1 (C_box / max ‖z‖ C_box)) * z`!
    have heq : clamp1 = fun z : ℂ => ((C_box / max ‖z‖ C_box : ℝ) : ℂ) * z := by
      ext z; dsimp [clamp1]
      by_cases h : ‖z‖ ≤ C_box
      · rw [if_pos h, max_eq_right h, div_self hCbox_pos.ne', Complex.ofReal_one, one_mul]
      · push_neg at h; rw [if_neg (not_le.mpr h), max_eq_left h.le]
    rw [heq]
    exact (Complex.continuous_ofReal.comp (continuous_const.div (continuous_norm.max continuous_const)
      (fun z => (lt_of_lt_of_le hCbox_pos (le_max_right ‖z‖ C_box)).ne'))).mul continuous_id
  have hclamp_id : ∀ z ∈ Metric.closedBall (0 : ℂ) C_box, clamp1 z = z := fun z hz => by
    dsimp [clamp1]; exact if_pos (mem_closedBall_zero_iff.mp hz)
  have hclamp_in : ∀ z : ℂ, clamp1 z ∈ Metric.closedBall (0 : ℂ) C_box := fun z => by
    rw [mem_closedBall_zero_iff]; dsimp [clamp1]
    split_ifs with h
    · exact h
    · push_neg at h
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ (lt_trans hCbox_pos h).ne']
  let K_box : Set (ℂ × ℂ) := Metric.closedBall (0 : ℂ) C_box ×ˢ Metric.closedBall (0 : ℂ) C_box
  have hKbox_comp : IsCompact K_box := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  let K_cone : Set (ℂ × ℂ) := {p ∈ K_box | ‖p.2‖ ≤ q * ‖p.1‖}
  have hKcone_comp : IsCompact K_cone :=
    hKbox_comp.of_isClosed_subset (hKbox_comp.isClosed.inter (isClosed_le (continuous_norm.comp continuous_snd)
      (continuous_const.mul (continuous_norm.comp continuous_fst)))) (fun _ hp => hp.1)
  let clamp : ℂ × ℂ → ℂ × ℂ := fun p => (clamp1 p.1, clamp1 p.2)
  let μ_b : (ℂ × ℂ → ℝ) → ℝ := fun φ => μ (fun p => φ (clamp p))
  have hclamp_bdd : ∀ φ : ℂ × ℂ → ℝ, Continuous φ → ∃ M : ℝ, ∀ p, |φ (clamp p)| ≤ M := fun φ hφ => by
    obtain ⟨pM, _, hpM⟩ := hKbox_comp.exists_isMaxOn ⟨(0, 0), mem_closedBall_self hCbox_pos.le, mem_closedBall_self hCbox_pos.le⟩
      (continuous_abs.comp hφ).continuousOn
    exact ⟨|φ pM|, fun p => hpM ⟨hclamp_in p.1, hclamp_in p.2⟩⟩
  have hμb_lim : ∀ φ : ℂ × ℂ → ℝ, Continuous φ →
      Tendsto (fun k => (((d k - 1 : ℕ) : ℝ)⁻¹) *
        ((criticalCopies (P k)).map (fun c => φ (c / (d k : ℂ), (P k).eval c))).sum) atTop (𝓝 (μ_b φ)) := by
    intro φ hφ
    have h1 := hweak (fun p => φ (clamp p)) (hφ.comp (hclamp_cont.prodMap hclamp_cont)) (hclamp_bdd φ hφ)
    refine h1.congr' ?_
    filter_upwards [hev_box] with k hk
    congr 2; apply Multiset.map_congr rfl; intro c hc
    have hb := hk c hc
    dsimp [clamp]; rw [hclamp_id _ (mem_closedBall_zero_iff.mpr hb.1), hclamp_id _ (mem_closedBall_zero_iff.mpr hb.2)]
  have hμb_eq_μ : ∀ φ : ℂ × ℂ → ℝ, Continuous φ → (∃ M : ℝ, ∀ p, |φ p| ≤ M) → μ_b φ = μ φ := fun φ hφ hbdd =>
    tendsto_nhds_unique (hμb_lim φ hφ) (hweak φ hφ hbdd)
  -- Linearity, normalization, and positivity on `K_cone` for `μ_b`!
  have hcard_crit : ∀ k, (criticalCopies (P k)).card = d k - 1 := fun k =>
    card_criticalCopies (hd2 k) (hnorm k).1
  have hμb_add : ∀ φ ψ, Continuous φ → Continuous ψ → μ_b (fun p => φ p + ψ p) = μ_b φ + μ_b ψ := fun φ ψ hφ hψ => by
    have h1 := hμb_lim (fun p => φ p + ψ p) (hφ.add hψ)
    have h2 := (hμb_lim φ hφ).add (hμb_lim ψ hψ)
    have heq : ∀ k, (((d k - 1 : ℕ) : ℝ)⁻¹) *
        ((criticalCopies (P k)).map (fun c => φ (c / (d k : ℂ), (P k).eval c) + ψ (c / (d k : ℂ), (P k).eval c))).sum =
        (((d k - 1 : ℕ) : ℝ)⁻¹) * ((criticalCopies (P k)).map (fun c => φ (c / (d k : ℂ), (P k).eval c))).sum +
        (((d k - 1 : ℕ) : ℝ)⁻¹) * ((criticalCopies (P k)).map (fun c => ψ (c / (d k : ℂ), (P k).eval c))).sum := fun k => by
      rw [← mul_add]; congr 1
      have hsum : ∀ M : Multiset ℂ,
          (M.map (fun c => φ (c / (d k : ℂ), (P k).eval c) + ψ (c / (d k : ℂ), (P k).eval c))).sum =
          (M.map (fun c => φ (c / (d k : ℂ), (P k).eval c))).sum + (M.map (fun c => ψ (c / (d k : ℂ), (P k).eval c))).sum := fun M => by
        induction M using Multiset.induction_on with | empty => simp | cons a s ih => simp [ih]; ring
      exact hsum _
    exact tendsto_nhds_unique (h1.congr heq) h2
  have hμb_smul : ∀ (r : ℝ) φ, Continuous φ → μ_b (fun p => r * φ p) = r * μ_b φ := fun r φ hφ => by
    have h1 := hμb_lim (fun p => r * φ p) (continuous_const.mul hφ)
    have h2 := (hμb_lim φ hφ).const_mul r
    have heq : ∀ k, (((d k - 1 : ℕ) : ℝ)⁻¹) *
        ((criticalCopies (P k)).map (fun c => r * φ (c / (d k : ℂ), (P k).eval c))).sum =
        r * ((((d k - 1 : ℕ) : ℝ)⁻¹) * ((criticalCopies (P k)).map (fun c => φ (c / (d k : ℂ), (P k).eval c))).sum) := fun k => by
      have hsum : ∀ M : Multiset ℂ, (M.map (fun c => r * φ (c / (d k : ℂ), (P k).eval c))).sum =
          r * (M.map (fun c => φ (c / (d k : ℂ), (P k).eval c))).sum := fun M => by
        induction M using Multiset.induction_on with | empty => simp | cons a s ih => simp [ih, mul_add]
      rw [hsum]; ring
    exact tendsto_nhds_unique (h1.congr heq) h2
  have hμb_one : μ_b (fun _ => 1) = 1 := by
    have h1 := hμb_lim (fun _ => 1) continuous_const
    have heq : ∀ k, (((d k - 1 : ℕ) : ℝ)⁻¹) * ((criticalCopies (P k)).map (fun _ => (1 : ℝ))).sum = 1 := fun k => by
      rw [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, mul_one, hcard_crit k]
      exact inv_mul_cancel₀ (Nat.cast_pos.mpr (by have := hd2 k; omega)).ne'
    simp_rw [heq] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hμb_mono_cone : ∀ φ, Continuous φ → (∀ p ∈ K_cone, 0 ≤ φ p) → 0 ≤ μ_b φ := by
    intro φ hφ hnn
    -- Show `-ε ≤ μ_b φ` for every `ε > 0`: by compactness of `K_box`, `∃ η > 0`, `∀ p ∈ K_box, ‖p.2‖ ≤ (q + η) ‖p.1‖ → -ε ≤ φ p`!
    have hge_neg : ∀ ε > 0, -ε ≤ μ_b φ := by
      intro ε hε
      have hex_η : ∃ η > 0, ∀ p ∈ K_box, ‖p.2‖ ≤ (q + η) * ‖p.1‖ → -ε ≤ φ p := by
        by_contra hnot; push_neg at hnot
        have hseq : ∀ n : ℕ, ∃ p ∈ K_box, ‖p.2‖ ≤ (q + 1 / ((n : ℝ) + 1)) * ‖p.1‖ ∧ φ p < -ε :=
          fun n => hnot (1 / ((n : ℝ) + 1)) (by positivity)
        choose p hpK hpq hpφ using hseq
        obtain ⟨p₀, hp₀K, τ, hτ, hplim⟩ := hKbox_comp.tendsto_subseq hpK
        have hp₀_cone : p₀ ∈ K_cone := by
          refine ⟨hp₀K, ?_⟩
          have hl : Tendsto (fun n => ‖(p (τ n)).2‖) atTop (𝓝 ‖p₀.2‖) :=
            ((continuous_norm.comp continuous_snd).tendsto p₀).comp hplim
          have hr : Tendsto (fun n => (q + 1 / ((τ n : ℝ) + 1)) * ‖(p (τ n)).1‖) atTop (𝓝 ((q + 0) * ‖p₀.1‖)) :=
            (tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat.comp hτ.tendsto_atTop)).mul
              (((continuous_norm.comp continuous_fst).tendsto p₀).comp hplim)
          rw [add_zero] at hr
          exact le_of_tendsto_of_tendsto hl hr (Eventually.of_forall fun n => hpq (τ n))
        have hφ_lim : Tendsto (fun n => φ (p (τ n))) atTop (𝓝 (φ p₀)) := (hφ.tendsto p₀).comp hplim
        have hle : φ p₀ ≤ -ε := le_of_tendsto hφ_lim (Eventually.of_forall fun n => (hpφ (τ n)).le)
        linarith [hnn p₀ hp₀_cone]
      rcases hex_η with ⟨η, hη0, hη_bd⟩
      refine ge_of_tendsto (hμb_lim φ hφ) ?_
      filter_upwards [hev_box, hD_lim.eventually (Iio_mem_nhds (by linarith : q < q + η))] with k hkb hDk
      have hn_pos : (0 : ℝ) < ((d k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by have := hd2 k; omega)
      have hterm : ∀ c ∈ criticalCopies (P k), -ε ≤ φ (c / (d k : ℂ), (P k).eval c) := fun c hc => by
        have hb := hkb c hc
        refine hη_bd _ ⟨mem_closedBall_zero_iff.mpr hb.1, mem_closedBall_zero_iff.mpr hb.2⟩ ?_
        have hP'_ne : (P k).derivative ≠ 0 := fun h0 => by
          have := congrArg (fun q : ℂ[X] => q.eval 0) h0; simp [(hnorm k).2.2] at this
        have hc_crit : c ∈ criticalPoints (P k) := (Polynomial.mem_roots hP'_ne).mp hc
        have hc_pos : 0 < ‖c‖ := lt_of_lt_of_le (by norm_num) (first_inverse_crit_ge_quarter (hnorm k) (hinv k) hc_crit)
        have hsec : ‖(P k).eval c‖ / ‖c‖ ≤ dualSmaleD0 (P k) := by
          have := (dualSmaleD_attained (d k) (hd2 k) (P k) (hnorm k).1 0 (by rw [(hnorm k).2.2]; exact one_ne_zero)).2.2.2.2 c hc_crit
          simpa [secantRatio, (hnorm k).2.1, (hnorm k).2.2, dualSmaleD0] using this
        have hd_p : (0 : ℝ) < (d k : ℝ) := Nat.cast_pos.mpr (by have := hd2 k; omega)
        have h1 : ‖(P k).eval c‖ ≤ dualSmaleD0 (P k) * ‖c‖ := (div_le_iff₀ hc_pos).mp hsec
        rw [norm_div, Complex.norm_natCast]
        have h2 : dualSmaleD0 (P k) * ‖c‖ = ((d k : ℝ) * dualSmaleD0 (P k)) * (‖c‖ / (d k : ℝ)) := by field_simp [hd_p.ne']
        nlinarith [div_nonneg (norm_nonneg c) hd_p.le]
      have hsum_ge : (((criticalCopies (P k)).map (fun _ => -ε)).sum) ≤
          ((criticalCopies (P k)).map (fun c => φ (c / (d k : ℂ), (P k).eval c))).sum :=
        Multiset.sum_map_le_sum_map _ _ hterm
      rw [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, hcard_crit k] at hsum_ge
      have hmul := mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr hn_pos.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul] at hmul
    by_contra hlt; push_neg at hlt
    linarith [hge_neg (-μ_b φ / 2) (by linarith)]
  -- Verify `hlower` of `weak_limit_q_ge_one_and_support_T_A` from `thm_1_2_subseq_sharp_lower` (applied to shifted sequence `k ↦ N0 + k`)!
  have hlower : ∀ δ : ℝ, 0 < δ → δ < 1 / 4 →
      ∀ η : ℂ × ℂ → ℝ, Continuous η → (∀ p, 0 ≤ η p) → (∀ p, η p ≤ 1) →
        (∀ p, ‖p.2 - A‖ ≤ δ → η p = 1) → (∀ p, 2 * δ ≤ ‖p.2 - A‖ → η p = 0) →
        1 ≤ μ_b (fun p => η p * (max (((1 - 2 * δ) / (4 * q)) ^ 2) (‖p.1‖ ^ 2))⁻¹) := by
    intro δ hδ0 hδ14 η hη_cont hη_nn _ hη_1 _
    let r_seq : ℕ → ℝ := fun k => 1 - 1 / ((k : ℝ) + 2)
    have hr_Ioo : ∀ k, 0 < r_seq k ∧ r_seq k < 1 := fun k => by
      dsimp [r_seq]; constructor
      · have : 1 / ((k : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
        linarith
      · linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 2) by positivity]
    have hr_lim : Tendsto r_seq atTop (𝓝 1) := by
      have h1 : Tendsto (fun k : ℕ => (1 : ℝ) - 1 / (((k + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1))
      rw [sub_zero] at h1; exact h1.congr fun k => by dsimp [r_seq]; push_cast; ring_nf
    have hshiftN0 : Tendsto (fun m => N0 + m) atTop atTop :=
      (tendsto_add_atTop_nat N0).congr (fun m => add_comm _ _)
    have hflim_shift : TendstoLocallyUniformlyOn (fun m => f (N0 + m)) g atTop (Metric.ball 0 1) := by
      intro u hu x hx
      obtain ⟨t, ht, htu⟩ := hflim u hu x hx
      exact ⟨t, ht, hshiftN0.eventually htu⟩
    obtain ⟨A', Ψ', ξ', _, hAk_lim', _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsharp_low⟩ :=
      thm_1_2_subseq_sharp_lower (fun m => d (N0 + m)) (fun m => P (N0 + m)) (fun m => f (N0 + m))
        (fun m => A_k (N0 + m)) (fun m => c_k (N0 + m)) g J hJ
        (fun m => hd2 _) (hd_inf.comp hshiftN0) (fun m => hnorm _)
        (fun m => hinv _) (fun m => hsing _) (fun m => (hN0 (N0 + m) (Nat.le_add_right N0 m)).le)
        hflim_shift r_seq hr_Ioo hr_lim (half_pos hδ0) (by linarith)
    have hA'_eq : A' = A := tendsto_nhds_unique hAk_lim' (hAk_lim.comp hshiftN0)
    subst A'
    let φ_t : ℂ × ℂ → ℝ := fun p => η p * (max (((1 - 2 * δ) / (4 * q)) ^ 2) (‖p.1‖ ^ 2))⁻¹
    have hφt_cont : Continuous φ_t :=
      hη_cont.mul ((continuous_const.max ((continuous_norm.comp continuous_fst).pow 2)).inv₀ (fun p =>
        (lt_of_lt_of_le (sq_pos_of_pos (div_pos (by linarith) (by positivity))) (le_max_left _ _)).ne'))
    have hlim_φ := (hμb_lim φ_t hφt_cont).comp hshiftN0
    -- Show `1 - ε ≤ μ_b φ_t` for every `ε > 0`!
    have hge_eps : ∀ ε > 0, 1 - ε ≤ μ_b φ_t := by
      intro ε hε
      refine ge_of_tendsto hlim_φ ?_
      filter_upwards [hsharp_low ε hε,
        (hAk_lim.comp hshiftN0).eventually (Metric.ball_mem_nhds A (half_pos hδ0)),
        (hD_lim.comp hshiftN0).eventually (Iio_mem_nhds (by linarith : q < 2 * q))] with m hm hAm hDm
      let k := N0 + m
      let V_m : Set ℂ := connectedComponentIn ((P k).eval ⁻¹' Metric.ball (A_k k) (δ / 2)) (Ψ' (Real.log (1 / (δ / 2)) + 1))
      let K_m : Multiset ℂ := (criticalCopies (P k)).filter (fun c => c ∈ V_m)
      have hn_pos : (0 : ℝ) < ((d k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by have := hd2 k; omega)
      have hterm_le : ∀ c ∈ K_m, ‖c / (d k : ℂ)‖⁻¹ ^ 2 ≤ φ_t (c / (d k : ℂ), (P k).eval c) := fun c hc => by
        have hcV : c ∈ V_m := (Multiset.mem_filter.mp hc).2
        have hPc_A : ‖(P k).eval c - A‖ ≤ δ := by
          have hball : (P k).eval c ∈ Metric.ball (A_k k) (δ / 2) :=
            connectedComponentIn_subset ((P k).eval ⁻¹' Metric.ball (A_k k) (δ / 2)) _ hcV
          have h1 : ‖(P k).eval c - A_k k‖ < δ / 2 := by simpa [mem_ball, dist_eq_norm] using hball
          have h2 : ‖A_k k - A‖ < δ / 2 := by simpa [mem_ball, dist_eq_norm] using hAm
          calc ‖(P k).eval c - A‖ = ‖((P k).eval c - A_k k) + (A_k k - A)‖ := by ring_nf
            _ ≤ _ := norm_add_le _ _
            _ ≤ δ := by linarith
        have hηc : η (c / (d k : ℂ), (P k).eval c) = 1 := hη_1 _ hPc_A
        have hP'_ne : (P k).derivative ≠ 0 := fun h0 => by
          have := congrArg (fun q : ℂ[X] => q.eval 0) h0; simp [(hnorm k).2.2] at this
        have hc_crit : c ∈ criticalPoints (P k) := (Polynomial.mem_roots hP'_ne).mp (Multiset.mem_filter.mp hc).1
        have hc_pos : 0 < ‖c‖ := lt_of_lt_of_le (by norm_num) (first_inverse_crit_ge_quarter (hnorm k) (hinv k) hc_crit)
        have hPc_ge : 1 - δ ≤ ‖(P k).eval c‖ := by
          have htri := norm_sub_norm_le A ((P k).eval c); rw [hA_norm, norm_sub_rev] at htri; linarith
        have hsec : ‖(P k).eval c‖ / ‖c‖ ≤ dualSmaleD0 (P k) := by
          have := (dualSmaleD_attained (d k) (hd2 k) (P k) (hnorm k).1 0 (by rw [(hnorm k).2.2]; exact one_ne_zero)).2.2.2.2 c hc_crit
          simpa [secantRatio, (hnorm k).2.1, (hnorm k).2.2, dualSmaleD0] using this
        have hd_p : (0 : ℝ) < (d k : ℝ) := Nat.cast_pos.mpr (by have := hd2 k; omega)
        have hcd_ge : (1 - 2 * δ) / (4 * q) ≤ ‖c / (d k : ℂ)‖ := by
          have h1 : ‖(P k).eval c‖ ≤ ((d k : ℝ) * dualSmaleD0 (P k)) * ‖c / (d k : ℂ)‖ := by
            rw [norm_div, Complex.norm_natCast]
            have h2 := (div_le_iff₀ hc_pos).mp hsec
            have h3 : ((d k : ℝ) * dualSmaleD0 (P k)) * (‖c‖ / (d k : ℝ)) = dualSmaleD0 (P k) * ‖c‖ := by field_simp [hd_p.ne']
            linarith
          have hDm' : (d k : ℝ) * dualSmaleD0 (P k) < 2 * q := hDm
          have h2 : 1 - 2 * δ ≤ (2 * q) * ‖c / (d k : ℂ)‖ := by nlinarith [norm_nonneg (c / (d k : ℂ))]
          rw [div_le_iff₀ (by positivity)]; linarith
        have hmax_eq : max (((1 - 2 * δ) / (4 * q)) ^ 2) (‖c / (d k : ℂ)‖ ^ 2) = ‖c / (d k : ℂ)‖ ^ 2 :=
          max_eq_right (pow_le_pow_left₀ (div_nonneg (by linarith) (by positivity)) hcd_ge 2)
        dsimp [φ_t]; rw [hηc, one_mul, hmax_eq, inv_pow]
      have hsum1 : (K_m.map (fun c => ‖c / (d k : ℂ)‖⁻¹ ^ 2)).sum ≤
          (K_m.map (fun c => φ_t (c / (d k : ℂ), (P k).eval c))).sum :=
        Multiset.sum_map_le_sum_map _ _ hterm_le
      have hsum2 : (K_m.map (fun c => φ_t (c / (d k : ℂ), (P k).eval c))).sum ≤
          ((criticalCopies (P k)).map (fun c => φ_t (c / (d k : ℂ), (P k).eval c))).sum := by
        have hpart := (Multiset.filter_add_not (fun c => c ∈ V_m) (criticalCopies (P k))).symm
        conv_rhs => rw [hpart, Multiset.map_add, Multiset.sum_add]
        have hnn : 0 ≤ (((criticalCopies (P k)).filter (fun c => ¬ c ∈ V_m)).map
            (fun c => φ_t (c / (d k : ℂ), (P k).eval c))).sum :=
          Multiset.sum_nonneg fun y hy => by
            rcases Multiset.mem_map.mp hy with ⟨c, _, rfl⟩
            exact mul_nonneg (hη_nn _) (inv_nonneg.mpr (le_trans (sq_nonneg _) (le_max_left _ _)))
        dsimp [K_m]; linarith
      exact hm.trans (mul_le_mul_of_nonneg_left (hsum1.trans hsum2) (inv_nonneg.mpr hn_pos.le))
    by_contra hlt; push_neg at hlt
    linarith [hge_eps ((1 - μ_b φ_t) / 2) (by linarith)]
  obtain ⟨hq_ge1, hsupp⟩ := weak_limit_q_ge_one_and_support_T_A hKcone_comp hq_pos hA_norm (fun _ hp => hp.2)
    μ_b hμb_add hμb_smul hμb_mono_cone hμb_one hlower
  refine ⟨hq_ge1, C_box, hCbox_pos, hev_box, fun hq1 φ hφ hbdd hnn hTA => ?_⟩
  rw [← hμb_eq_μ φ hφ hbdd]
  exact hsupp hq1 φ hφ (fun p hp => hnn p hp.1) hTA

set_option maxHeartbeats 800000 in
/-- **Theorem 1.2 (`thm:asymp`), Part 1 — Unconditional Sharp Asymptotic Constant:**
    `lim_{d → ∞} d * D_min(d) = 1`, proved unconditionally from Lean's three standard axioms alone! -/
theorem thm_1_2_asymptotic_constant_unconditional :
    Tendsto (fun d : ℕ => (d : ℝ) * Dmin d) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Upper bound `d * Dmin d ≤ 1` holds for every `d ≥ 2` via `shiftedPower_witness_and_Dmin_le`!
  -- Lower bound `∀ᶠ d, 1 - ε < d * Dmin d`: suppose not and extract a counterexample subsequence!
  have hlower : ∀ᶠ d : ℕ in atTop, 1 - ε < (d : ℝ) * Dmin d := by
    by_contra hnot; rw [Filter.not_eventually] at hnot
    have hex_bad : ∀ n : ℕ, ∃ d ≥ max n 2, (d : ℝ) * Dmin d ≤ 1 - ε := fun n => by
      obtain ⟨d, hd, hle⟩ := Filter.frequently_atTop.mp hnot (max n 2)
      exact ⟨d, hd, not_lt.mp hle⟩
    have hex_dseq : ∃ d_seq : ℕ → ℕ, StrictMono d_seq ∧ (∀ k, 2 ≤ d_seq k) ∧
        (∀ k, (d_seq k : ℝ) * Dmin (d_seq k) ≤ 1 - ε) := by
      let d_seq : ℕ → ℕ := Nat.rec (hex_bad 0).choose (fun _ prev => (hex_bad (prev + 1)).choose)
      refine ⟨d_seq, strictMono_nat_of_lt_succ fun k => ?_, fun k => ?_, fun k => ?_⟩
      · change d_seq k < (hex_bad (d_seq k + 1)).choose
        have := le_trans (le_max_left (d_seq k + 1) 2) (hex_bad (d_seq k + 1)).choose_spec.1; omega
      · cases k with
        | zero => exact le_trans (le_max_right 0 2) (hex_bad 0).choose_spec.1
        | succ m => exact le_trans (le_max_right _ 2) (hex_bad (d_seq m + 1)).choose_spec.1
      · cases k with
        | zero => exact (hex_bad 0).choose_spec.2
        | succ m => exact (hex_bad (d_seq m + 1)).choose_spec.2
    obtain ⟨d_seq, hd_strict, hd2, hd_le⟩ := hex_dseq
    -- For each `k`, pick a normalized first-inverse-unit witness `P_k` (`deg = d_seq k`, `ρ = 1`) with `d_seq k * D(P_k) < 1 - ε / 2`!
    have hex_P : ∀ k, ∃ (P : ℂ[X]) (f : ℂ → ℂ) (A c₁ : ℂ),
        IsNormalized (d_seq k) P ∧ IsFirstInverseBranch P f 1 ∧ IsFirstSingularTarget P f 1 A c₁ ∧
        (d_seq k : ℝ) * dualSmaleD0 P ≤ 1 - ε / 2 := by
      intro k
      have hd_p : (0 : ℝ) < (d_seq k : ℝ) := Nat.cast_pos.mpr (by have := hd2 k; omega)
      have hset_ne : {x : ℝ | ∃ (P : ℂ[X]) (a : ℂ), P.natDegree = d_seq k ∧ P.derivative.eval a ≠ 0 ∧ x = dualSmaleD P a}.Nonempty :=
        ⟨dualSmaleD (shiftedPower (d_seq k)) 0, shiftedPower (d_seq k), 0,
          (shiftedPower_witness_and_Dmin_le (d_seq k) (hd2 k)).1.1,
          by rw [(shiftedPower_witness_and_Dmin_le (d_seq k) (hd2 k)).1.2.2]; exact one_ne_zero, rfl⟩
      have hlt : Dmin (d_seq k) < (1 - ε / 2) / (d_seq k : ℝ) := by
        rw [lt_div_iff₀ hd_p]; linarith [hd_le k]
      obtain ⟨x, ⟨P0, a0, hdeg0, ha0, rfl⟩, hx_lt⟩ := exists_lt_of_csInf_lt hset_ne hlt
      obtain ⟨hQ_norm, hQ_D⟩ := affine_invariance (d_seq k) (hd2 k) P0 hdeg0 a0 ha0
      obtain ⟨f0, ρ0, v0, c0, hinv0, hsing0, _, _, _⟩ :=
        prop_3_1_lemniscate_scale_given_conformal section2_conformal_height_fact (d_seq k) (hd2 k) _ hQ_norm
      have hρ0_pos : 0 < ρ0 := hinv0.1
      obtain ⟨hP_norm, hP_D⟩ := scale_invariance (d_seq k) (hd2 k) _ hQ_norm ρ0 hρ0_pos
      let P1 := rescalePoly (normalizePoly P0 a0) ρ0
      let f1 : ℂ → ℂ := fun w => ((ρ0 : ℂ)⁻¹) * f0 ((ρ0 : ℂ) * w)
      have hρ0_cne : (ρ0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ0_pos.ne'
      have hinv1 : IsFirstInverseBranch P1 f1 1 := by
        refine ⟨zero_lt_one,
          (differentiableOn_const _).mul (hinv0.2.1.comp ((differentiableOn_const _).mul differentiableOn_id) (fun w hw => by
            rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0_pos.le]; nlinarith [mem_ball_zero_iff.mp hw])),
          by simp [f1, hinv0.2.2.1],
          fun w hw => by
            dsimp [P1, rescalePoly, f1]
            simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_X,
              ← mul_assoc, mul_inv_cancel₀ hρ0_cne, one_mul]
            rw [hinv0.2.2.2.1 _ (by rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0_pos.le]; nlinarith [mem_ball_zero_iff.mp hw])]
            rw [← mul_assoc, inv_mul_cancel₀ hρ0_cne, one_mul],
          fun r g hr hg hg0 hginv => by
            let g0 : ℂ → ℂ := fun u => (ρ0 : ℂ) * g (((ρ0 : ℂ)⁻¹) * u)
            refine hinv0.2.2.2.2 (ρ0 * r) g0 (by nlinarith) ?_ (by simp [g0, hg0]) ?_
            · exact (differentiableOn_const _).mul (hg.comp ((differentiableOn_const _).mul differentiableOn_id) (fun u hu => by
                rw [mem_ball_zero_iff, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hρ0_pos.le,
                  inv_mul_lt_iff₀ hρ0_pos]; exact mem_ball_zero_iff.mp hu))
            · intro u hu
              have huB : ((ρ0 : ℂ)⁻¹) * u ∈ Metric.ball (0 : ℂ) r := by
                rw [mem_ball_zero_iff, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hρ0_pos.le,
                  inv_mul_lt_iff₀ hρ0_pos]; exact mem_ball_zero_iff.mp hu
              have h1 := hginv _ huB
              dsimp [P1, rescalePoly] at h1
              simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_X] at h1
              exact mul_left_cancel₀ (inv_ne_zero hρ0_cne) h1⟩
      have hsing1 : IsFirstSingularTarget P1 f1 1 (v0 / (ρ0 : ℂ)) (c0 / (ρ0 : ℂ)) := by
        refine ⟨by rw [norm_div, hsing0.1, Complex.norm_real, Real.norm_of_nonneg hρ0_pos.le, div_self hρ0_pos.ne'], ?_, ?_, ?_⟩
        · have hder : ∀ z : ℂ, P1.derivative.eval z = (normalizePoly P0 a0).derivative.eval ((ρ0 : ℂ) * z) := fun z => by
            have h1 : HasDerivAt (fun x => P1.eval x) ((normalizePoly P0 a0).derivative.eval ((ρ0 : ℂ) * z)) z := by
              have h2 := (((normalizePoly P0 a0).hasDerivAt ((ρ0 : ℂ) * z)).comp z (by simpa using (hasDerivAt_id z).const_mul (ρ0 : ℂ))).const_mul ((ρ0 : ℂ)⁻¹)
              have h2' : HasDerivAt (fun x => P1.eval x)
                  (((ρ0 : ℂ)⁻¹) * ((normalizePoly P0 a0).derivative.eval ((ρ0 : ℂ) * z) * (ρ0 : ℂ))) z :=
                h2.congr_of_eventuallyEq (Eventually.of_forall fun x => by simp [P1, rescalePoly, Function.comp_def])
              rwa [show ((ρ0 : ℂ)⁻¹) * ((normalizePoly P0 a0).derivative.eval ((ρ0 : ℂ) * z) * (ρ0 : ℂ)) =
                (normalizePoly P0 a0).derivative.eval ((ρ0 : ℂ) * z) by field_simp [hρ0_cne]] at h2'
            exact (P1.hasDerivAt z).unique h1
          rw [hder, mul_div_cancel₀ _ hρ0_cne]; exact hsing0.2.1
        · dsimp [P1, rescalePoly]
          rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X, mul_div_cancel₀ _ hρ0_cne, hsing0.2.2.1, div_eq_inv_mul]
        · have h1 := hsing0.2.2.2.const_mul ((ρ0 : ℂ)⁻¹)
          rw [← div_eq_inv_mul] at h1
          exact h1.congr fun t => by dsimp [f1]; congr 2; field_simp [hρ0_cne]
      refine ⟨P1, f1, v0 / (ρ0 : ℂ), c0 / (ρ0 : ℂ), hP_norm, hinv1, hsing1, ?_⟩
      rw [hP_D, ← hQ_D, mul_comm]; exact ((lt_div_iff₀ hd_p).mp hx_lt).le
    choose P_k f_k A_k c_k hPk_norm hPk_inv hPk_sing hPk_D using hex_P
    -- Extract convergent subsequences: `f_k → g` (schlicht compactness), `A_k → A`, `d_k D(P_k) → q ≤ 1 - ε/2`, and weak limit `μ`!
    have hf_inj : ∀ k, InjOn (f_k k) (Metric.ball 0 1) := fun k u₁ hu₁ u₂ hu₂ heq => by
      rw [← (hPk_inv k).2.2.2.1 u₁ hu₁, ← (hPk_inv k).2.2.2.1 u₂ hu₂, heq]
    have hf'0 : ∀ k, deriv (f_k k) 0 = 1 := fun k => by
      have hP0 : HasDerivAt (fun z => (P_k k).eval z) ((P_k k).derivative.eval (f_k k 0)) (f_k k 0) :=
        (P_k k).hasDerivAt (f_k k 0)
      have h1 := hP0.comp 0 (((hPk_inv k).2.1.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasDerivAt)
      have hid : HasDerivAt (fun u => (P_k k).eval (f_k k u)) 1 0 :=
        (hasDerivAt_id (0 : ℂ)).congr_of_eventuallyEq (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 zero_lt_one) (hPk_inv k).2.2.2.1)
      simpa [(hPk_inv k).2.2.1, (hPk_norm k).2.2] using h1.unique hid
    obtain ⟨τ₁, g, hτ₁, _, _, _, _, hflim1, _⟩ :=
      schlicht_compactness f_k (fun k => (hPk_inv k).2.1) hf_inj (fun k => (hPk_inv k).2.2.1) hf'0
    obtain ⟨A, _, τ₂, hτ₂, hAlim2⟩ := (isCompact_sphere (0 : ℂ) 1).tendsto_subseq
      (fun m => by simpa [mem_sphere_zero_iff_norm] using (hPk_sing (τ₁ m)).1)
    have hD_Icc : ∀ m, (d_seq (τ₁ (τ₂ m)) : ℝ) * dualSmaleD0 (P_k (τ₁ (τ₂ m))) ∈ Set.Icc (0 : ℝ) (1 - ε / 2) := fun m => by
      refine ⟨?_, hPk_D _⟩
      have hlin := thm_1_3_linear_bound_unconditional (d_seq (τ₁ (τ₂ m))) (hd2 _) (P_k _) (hPk_norm _).1 0 (by rw [(hPk_norm _).2.2]; exact one_ne_zero)
      have hd_p : (0 : ℝ) < (d_seq (τ₁ (τ₂ m)) : ℝ) := Nat.cast_pos.mpr (by have := hd2 (τ₁ (τ₂ m)); omega)
      dsimp [dualSmaleD0] at *; rw [div_lt_iff₀ (by positivity)] at hlin; linarith
    obtain ⟨q, hq_Icc, τ₃, hτ₃, hDlim3⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1 - ε / 2)).tendsto_subseq hD_Icc
    let idx0 : ℕ → ℕ := fun m => τ₁ (τ₂ (τ₃ m))
    have hidx0_s : StrictMono idx0 := hτ₁.comp (hτ₂.comp hτ₃)
    -- Uniform compact box `K_box` from `first_inverse_uniform_box` (`J = 2`) + `weak_star_compactness_compact`!
    obtain ⟨C_box, hCbox, hbox⟩ := first_inverse_uniform_box (J := 2) (by norm_num)
    let K_box : Set (ℂ × ℂ) := Metric.closedBall (0 : ℂ) C_box ×ˢ Metric.closedBall (0 : ℂ) C_box
    have hKbox : IsCompact K_box := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
    have hKne : K_box.Nonempty := ⟨(0, 0), mem_closedBall_self hCbox.le, mem_closedBall_self hCbox.le⟩
    let emp : ℕ → (ℂ × ℂ → ℝ) → ℝ := fun m φ =>
      (((d_seq (idx0 m) - 1 : ℕ) : ℝ)⁻¹) *
        ((criticalCopies (P_k (idx0 m))).map (fun c => φ (c / (d_seq (idx0 m) : ℂ), (P_k (idx0 m)).eval c))).sum
    have hcard_m : ∀ m, (criticalCopies (P_k (idx0 m))).card = d_seq (idx0 m) - 1 := fun m =>
      card_criticalCopies (hd2 (idx0 m)) (hPk_norm (idx0 m)).1
    obtain ⟨τ₄, μ, hτ₄, _, _, _, _, _, hweak4⟩ :=
      weak_star_compactness_compact hKbox hKne emp
        (fun m φ ψ _ _ => by
          dsimp [emp]; rw [← mul_add]; congr 1
          have hsum : ∀ M : Multiset ℂ,
              (M.map (fun c => φ (c / (d_seq (idx0 m) : ℂ), (P_k (idx0 m)).eval c) + ψ (c / (d_seq (idx0 m) : ℂ), (P_k (idx0 m)).eval c))).sum =
              (M.map (fun c => φ (c / (d_seq (idx0 m) : ℂ), (P_k (idx0 m)).eval c))).sum +
              (M.map (fun c => ψ (c / (d_seq (idx0 m) : ℂ), (P_k (idx0 m)).eval c))).sum := fun M => by
            induction M using Multiset.induction_on with | empty => simp | cons a s ih => simp [ih]; ring
          exact hsum _)
        (fun m r φ _ => by
          dsimp [emp]
          have hsum : ∀ M : Multiset ℂ,
              (M.map (fun c => r * φ (c / (d_seq (idx0 m) : ℂ), (P_k (idx0 m)).eval c))).sum =
              r * (M.map (fun c => φ (c / (d_seq (idx0 m) : ℂ), (P_k (idx0 m)).eval c))).sum := fun M => by
            induction M using Multiset.induction_on with | empty => simp | cons a s ih => simp [ih, mul_add]
          rw [hsum]; ring)
        (fun m φ _ hnn => by
          dsimp [emp]
          refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Multiset.sum_nonneg fun y hy => ?_)
          rcases Multiset.mem_map.mp hy with ⟨c, hc, rfl⟩
          have hb := hbox (d_seq (idx0 m)) (hd2 _) (P_k _) (hPk_norm _) ⟨f_k _, hPk_inv _⟩ (by linarith [hPk_D (idx0 m)]) c hc
          exact hnn _ ⟨mem_closedBall_zero_iff.mpr hb.1, mem_closedBall_zero_iff.mpr hb.2⟩)
        (fun m => by
          dsimp [emp]; rw [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, mul_one, hcard_m m]
          exact inv_mul_cancel₀ (Nat.cast_pos.mpr (by have := hd2 (idx0 m); omega)).ne')
    let idx : ℕ → ℕ := idx0 ∘ τ₄
    have hidx_s : StrictMono idx := hidx0_s.comp hτ₄
    have hd_inf : Tendsto (fun m => (d_seq (idx m) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (hd_strict.comp hidx_s).tendsto_atTop
    have hq_ge1 := (thm_1_2_subseq_q_ge_one_and_support_T_A (d_seq ∘ idx) (P_k ∘ idx) (f_k ∘ idx)
      (A_k ∘ idx) (c_k ∘ idx) g A q (fun m => hd2 _) hd_inf (fun m => hPk_norm _)
      (fun m => hPk_inv _) (fun m => hPk_sing _) (hDlim3.comp hτ₄.tendsto_atTop)
      (fun u hu x hx => let ⟨t, ht, htu⟩ := hflim1 u hu x hx; ⟨t, ht, ((hτ₂.comp hτ₃).comp hτ₄).tendsto_atTop.eventually htu⟩)
      (hAlim2.comp (hτ₃.comp hτ₄).tendsto_atTop)
      μ (fun φ hφ _ => hweak4 φ hφ)).1
    linarith [hq_Icc.2]
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlower.and (Filter.eventually_ge_atTop 2))
  refine ⟨N, fun d hd => ?_⟩
  rcases hN d hd with ⟨hlo, hd2⟩
  have hhi := (shiftedPower_witness_and_Dmin_le d hd2).2.2
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

end DualSmale.Proofs
end
end