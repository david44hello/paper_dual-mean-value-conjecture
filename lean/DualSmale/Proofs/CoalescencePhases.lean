/-
DualSmale — Proposition 4.3 subharmonic phases (`H_i`, `P`, `N_i(z; h, M)`) and area-L²
Dirichlet-energy bounds (`I_P(R/16), I_{N_i}(R/16) ≤ C d R`) from square-root critical counting.
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import DualSmale.Defs.Basic
public import DualSmale.Proofs.MultiphasePlanar
public import DualSmale.Proofs.PlanarACF
public import DualSmale.Proofs.CoalescenceCores
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Function.L2Space

public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

@[expose] public section

noncomputable section

namespace DualSmale.Proofs

open DualSmale Polynomial Complex Filter Metric Set Topology MeasureTheory
open scoped Topology BigOperators Interval Classical

/-! ### Part 1: Inverse-Sheet Cayley–Poisson Phase `H_i` (`IsSubharmonicPhase`) -/

/-- Inverse-sheet Cayley–Poisson phase `H_i` from Proposition 4.3:
    on the univalent sheet `U = φ '' ball 0 1`, equals `[Re((e + ξ)/(e - ξ)) - T]_+` where
    `ξ = (P(z) - w) / t`, and `0` outside `U`. -/
def coalescenceH (P_poly : ℂ[X]) (w e : ℂ) (t T : ℝ) (φ : ℂ → ℂ) (z : ℂ) : ℝ :=
  if z ∈ φ '' Metric.ball (0 : ℂ) 1 then
    let ξ : ℂ := (P_poly.eval z - w) / (t : ℂ)
    max (((e + ξ) / (e - ξ)).re - T) 0
  else 0

/-- **Unique Boundary Preimage Over `v` via Inverse Function Theorem:**
    If `φ : ball 0 1 → ℂ` is a univalent inverse sheet of a polynomial `P_poly` over `ball w t`,
    `v = w + t * e` (`‖e‖ = 1`), `φ(s e) → z_i` as `s ↑ 1` with `‖z_i‖ ≥ 8 R`, and `P_poly` has
    no critical point `c ∈ ball 0 (2 R)` with `P_poly(c) = v`, then NO point
    `z ∈ closure (φ '' ball 0 1) ∩ ball 0 (2 R)` satisfies `P_poly(z) = v`. -/
lemma closure_sheet_avoids_target_on_ball {P_poly : ℂ[X]} {w v e z_i : ℂ} {t R : ℝ}
    (ht : 0 < t) (hR : 0 < R) (he : ‖e‖ = 1) (hv : v = w + (t : ℂ) * e)
    {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (hinv : ∀ ξ ∈ Metric.ball (0 : ℂ) 1, P_poly.eval (φ ξ) = w + (t : ℂ) * ξ)
    (hend : Tendsto (fun s : ℝ => φ ((s : ℂ) * e)) (𝓝[<] 1) (𝓝 z_i))
    (hzi_far : 8 * R ≤ ‖z_i‖)
    (hnocrit : ∀ c ∈ Metric.ball (0 : ℂ) (2 * R), P_poly.derivative.eval c = 0 → P_poly.eval c ≠ v)
    {z : ℂ} (hz_cl : z ∈ closure (φ '' Metric.ball (0 : ℂ) 1))
    (hz_ball : z ∈ Metric.ball (0 : ℂ) (2 * R)) :
    P_poly.eval z ≠ v := by
  intro hPz
  have hP'_ne : P_poly.derivative.eval z ≠ 0 := fun h0 => hnocrit z hz_ball h0 hPz
  have hsd : HasStrictDerivAt (fun u : ℂ => P_poly.eval u) (P_poly.derivative.eval z) z :=
    P_poly.hasStrictDerivAt z
  let hsf := hsd.hasStrictFDerivAt_equiv hP'_ne
  let loc := hsf.toOpenPartialHomeomorph (fun u => P_poly.eval u)
  have hz_src : z ∈ loc.source := hsf.mem_toOpenPartialHomeomorph_source
  have hv_tgt : v ∈ loc.target := by rw [← hPz]; exact loc.map_source hz_src
  obtain ⟨ε, hε, hball_tgt⟩ := Metric.isOpen_iff.mp loc.open_target v hv_tgt
  -- Intersect `loc.source` with the open preimage `P⁻¹'(ball v ε)`!
  let W : Set ℂ := loc.source ∩ (fun u => P_poly.eval u) ⁻¹' Metric.ball v ε
  have hW_open : IsOpen W := loc.open_source.inter (isOpen_ball.preimage P_poly.continuous)
  have hz_W : z ∈ W := ⟨hz_src, by simp [hPz, mem_ball_self hε]⟩
  obtain ⟨z', ⟨hz'_src, hz'_Pball⟩, ⟨ξ', hξ', rfl⟩⟩ := mem_closure_iff.mp hz_cl W hW_open hz_W
  -- Compare `loc.symm` and `ψ(u) := φ((u - w) / t)` on convex open `D := ball w t ∩ ball v ε`!
  let D : Set ℂ := Metric.ball w t ∩ Metric.ball v ε
  have hD_open : IsOpen D := isOpen_ball.inter isOpen_ball
  have hD_conn : IsPreconnected D := ((convex_ball w t).inter (convex_ball v ε)).isPreconnected
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  let ψ : ℂ → ℂ := fun u => φ ((u - w) / (t : ℂ))
  have hD_maps_ball : MapsTo (fun u : ℂ => (u - w) / (t : ℂ)) D (Metric.ball 0 1) := by
    intro u hu
    rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg ht.le, div_lt_one ht]
    simpa [mem_ball, dist_eq_norm] using hu.1
  have hψ_cont : ContinuousOn ψ D :=
    hφ.continuousOn.comp (((continuous_id.sub continuous_const).div_const (t : ℂ)).continuousOn) hD_maps_ball
  have hsymm_cont : ContinuousOn loc.symm D :=
    loc.continuousOn_symm.mono (fun u hu => hball_tgt hu.2)
  let u₀ : ℂ := w + (t : ℂ) * ξ'
  have hu₀_D : u₀ ∈ D := by
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_eq_norm]; dsimp [u₀]
      rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
      have h1 : ‖ξ'‖ < 1 := mem_ball_zero_iff.mp hξ'
      nlinarith
    · simpa [u₀, ← hinv ξ' hξ'] using hz'_Pball
  have heq₀ : ψ u₀ = loc.symm u₀ := by
    have hψu : ψ u₀ = φ ξ' := by dsimp [ψ, u₀]; rw [add_sub_cancel_left, mul_div_cancel_left₀ _ ht_ne]
    have hlu : loc.symm u₀ = φ ξ' := by
      have : u₀ = loc (φ ξ') := (hinv ξ' hξ').symm
      rw [this]; exact loc.left_inv hz'_src
    exact hψu.trans hlu.symm
  -- Clopen argument on `D`: both `ψ` and `loc.symm` are right inverses of `P_poly` on `D`, and
  -- `loc` is injective on `loc.source` (open!), so `{u ∈ D | ψ u = loc.symm u}` is open AND closed in `D`!
  have hψ_P : ∀ u ∈ D, P_poly.eval (ψ u) = u := fun u hu => by
    dsimp [ψ]; rw [hinv _ (hD_maps_ball hu), mul_div_cancel₀ _ ht_ne, add_sub_cancel]
  have hopen_eq : IsOpen (D ∩ {u | ψ u = loc.symm u}) := by
    rw [isOpen_iff_mem_nhds]
    rintro u ⟨huD, hueq⟩
    have hlu_src : loc.symm u ∈ loc.source := loc.map_target (hball_tgt huD.2)
    have hψ_ev : ∀ᶠ x in 𝓝 u, ψ x ∈ loc.source :=
      (hψ_cont.continuousAt (hD_open.mem_nhds huD)).tendsto.eventually
        (by rw [hueq]; exact loc.open_source.mem_nhds hlu_src)
    filter_upwards [hD_open.mem_nhds huD, hψ_ev] with x hxD hxψ_src
    refine ⟨hxD, ?_⟩
    have h1 : loc (ψ x) = x := hψ_P x hxD
    have h2 : loc.symm (loc (ψ x)) = ψ x := loc.left_inv hxψ_src
    rw [h1] at h2; exact h2.symm
  have hopen_ne : IsOpen (D ∩ {u | ψ u ≠ loc.symm u}) := by
    rw [isOpen_iff_mem_nhds]
    rintro u ⟨huD, hune⟩
    have hcont : ContinuousAt (fun x => ψ x - loc.symm x) u :=
      (hψ_cont.continuousAt (hD_open.mem_nhds huD)).sub (hsymm_cont.continuousAt (hD_open.mem_nhds huD))
    filter_upwards [hD_open.mem_nhds huD, hcont.eventually_ne (sub_ne_zero.mpr hune)] with x hxD hxne
    exact ⟨hxD, sub_ne_zero.mp hxne⟩
  have heq_D : ∀ u ∈ D, ψ u = loc.symm u := by
    intro u hu
    by_contra hne
    have hcov : D ⊆ (D ∩ {x | ψ x = loc.symm x}) ∪ (D ∩ {x | ψ x ≠ loc.symm x}) :=
      fun x hx => by by_cases h : ψ x = loc.symm x <;> simp [hx, h]
    obtain ⟨x, _, ⟨_, hx1⟩, ⟨_, hx2⟩⟩ :=
      hD_conn _ _ hopen_eq hopen_ne hcov ⟨u₀, hu₀_D, hu₀_D, heq₀⟩ ⟨u, hu, hu, hne⟩
    exact hx2 hx1
  -- Evaluate along `u(s) = w + t * (s * e)` as `s ↑ 1`: `φ(s e) = loc.symm(w + t s e) → loc.symm v = z`!
  have hlim_z : Tendsto (fun s : ℝ => φ ((s : ℂ) * e)) (𝓝[<] 1) (𝓝 z) := by
    have hlin : Tendsto (fun s : ℝ => w + (t : ℂ) * ((s : ℂ) * e)) (𝓝[<] 1) (𝓝 v) := by
      have hc : Continuous (fun s : ℝ => w + (t : ℂ) * ((s : ℂ) * e)) := by fun_prop
      have ht1 : Tendsto (fun s : ℝ => w + (t : ℂ) * ((s : ℂ) * e)) (𝓝[<] (1 : ℝ)) (𝓝 (w + (t : ℂ) * (((1 : ℝ) : ℂ) * e))) :=
        (hc.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
      rw [Complex.ofReal_one, one_mul, ← hv] at ht1
      exact ht1
    have hloc_z : loc.symm v = z := by rw [← hPz]; exact loc.left_inv hz_src
    have hsymm_t : Tendsto loc.symm (𝓝 v) (𝓝 z) := by
      rw [← hloc_z]; exact (loc.continuousOn_symm.continuousAt (loc.open_target.mem_nhds hv_tgt)).tendsto
    have hlim_symm : Tendsto (fun s : ℝ => loc.symm (w + (t : ℂ) * ((s : ℂ) * e))) (𝓝[<] 1) (𝓝 z) :=
      hsymm_t.comp hlin
    refine hlim_symm.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show max 0 (1 - ε / t) < 1 from max_lt zero_lt_one (by linarith [div_pos hε ht]))] with s hs
    have hs0 : 0 < s := lt_of_le_of_lt (le_max_left _ _) hs.1
    have hs1 : s < 1 := hs.2
    have h1ms : 1 - s < ε / t := by linarith [lt_of_le_of_lt (le_max_right _ _) hs.1]
    have hu_D : w + (t : ℂ) * ((s : ℂ) * e) ∈ D := by
      refine ⟨?_, ?_⟩
      · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_mul,
          Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ht.le,
          Real.norm_of_nonneg hs0.le, he, mul_one]
        nlinarith
      · rw [mem_ball, dist_eq_norm, hv]
        have hsub : w + (t : ℂ) * ((s : ℂ) * e) - (w + (t : ℂ) * e) = -((t : ℂ) * (((1 - s : ℝ) : ℂ) * e)) := by
          push_cast; ring
        rw [hsub, norm_neg, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg ht.le, Real.norm_of_nonneg (by linarith), he, mul_one]
        exact (lt_div_iff₀ ht).mp h1ms |> fun h => by linarith
    have heq := heq_D _ hu_D
    dsimp [ψ] at heq
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ ht_ne] at heq
    exact heq.symm
  have hz_eq : z = z_i := tendsto_nhds_unique hlim_z hend
  have hz_lt : ‖z‖ < 2 * R := mem_ball_zero_iff.mp hz_ball
  rw [hz_eq] at hz_lt
  linarith

/-- **`H_i` is an `IsSubharmonicPhase` on `ball 0 (2 * R)`:**
    Every boundary point of `U = φ '' ball 0 1` inside `ball 0 (2 * R)` maps to `∂D(w, t) \ {v}`,
    where `Re((e + ξ)/(e - ξ)) → 0 < T`, so `H_i` vanishes identically in a neighborhood of
    `ball 0 (2 * R) \ U`, and is `[Re(holomorphic) - T]_+` on `U`. -/
theorem isSubharmonicPhase_coalescenceH {P_poly : ℂ[X]} {w v e z_i : ℂ} {t R T : ℝ}
    (ht : 0 < t) (hR : 0 < R) (hT : 0 < T) (he : ‖e‖ = 1) (hv : v = w + (t : ℂ) * e)
    {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1)) (hinj : InjOn φ (Metric.ball 0 1))
    (hinv : ∀ ξ ∈ Metric.ball (0 : ℂ) 1, P_poly.eval (φ ξ) = w + (t : ℂ) * ξ)
    (hend : Tendsto (fun s : ℝ => φ ((s : ℂ) * e)) (𝓝[<] 1) (𝓝 z_i))
    (hzi_far : 8 * R ≤ ‖z_i‖)
    (hnocrit : ∀ c ∈ Metric.ball (0 : ℂ) (2 * R), P_poly.derivative.eval c = 0 → P_poly.eval c ≠ v) :
    IsSubharmonicPhase (coalescenceH P_poly w e t T φ) 0 (2 * R) := by
  let U : Set ℂ := φ '' Metric.ball (0 : ℂ) 1
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  -- `U` is open (by Open Mapping Theorem / local invertibility of `P_poly` on `U`!).
  have hU_open : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨ξ, hξ, rfl⟩
    have hdφ : deriv φ ξ ≠ 0 := deriv_ne_zero_of_injOn isOpen_ball hφ hinj ξ hξ
    have hsd : HasStrictDerivAt φ (deriv φ ξ) ξ :=
      (hφ.analyticAt (isOpen_ball.mem_nhds hξ)).hasStrictDerivAt
    let hsf := hsd.hasStrictFDerivAt_equiv hdφ
    let loc := hsf.toOpenPartialHomeomorph φ
    have hξ_src : ξ ∈ loc.source := hsf.mem_toOpenPartialHomeomorph_source
    have hsub_open : IsOpen (loc.source ∩ Metric.ball (0 : ℂ) 1) := loc.open_source.inter isOpen_ball
    have himg_open : IsOpen (loc '' (loc.source ∩ Metric.ball (0 : ℂ) 1)) :=
      loc.isOpen_image_of_subset_source hsub_open Set.inter_subset_left
    have hmem : φ ξ ∈ loc '' (loc.source ∩ Metric.ball (0 : ℂ) 1) := ⟨ξ, ⟨hξ_src, hξ⟩, rfl⟩
    exact Filter.mem_of_superset (himg_open.mem_nhds hmem) (fun y ⟨u, hu, huy⟩ => ⟨u, hu.2, huy⟩)
  -- Key: EVERY `z ∈ ball 0 (2 * R) \ U` has an open neighborhood where `coalescenceH ≡ 0`!
  have hzero_outside : ∀ z ∈ Metric.ball (0 : ℂ) (2 * R), z ∉ U →
      ∀ᶠ y in 𝓝 z, coalescenceH P_poly w e t T φ y = 0 := by
    intro z hzB hzU
    by_cases hcl : z ∈ closure U
    · -- `z ∈ frontier U ∩ ball 0 (2 * R)`: show `‖P(z) - w‖ = t` AND `P(z) ≠ v`!
      have hPz_ne_v : P_poly.eval z ≠ v :=
        closure_sheet_avoids_target_on_ball ht hR he hv hφ hinv hend hzi_far hnocrit hcl hzB
      have hnorm_ge : t ≤ ‖P_poly.eval z - w‖ := by
        by_contra hlt; push_neg at hlt
        set ξ : ℂ := (P_poly.eval z - w) / (t : ℂ)
        have hξB : ξ ∈ Metric.ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff]; dsimp [ξ]
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ht.le, div_lt_one ht]; exact hlt
        -- Extract `u_n = φ ξ_n ∈ U` with `u_n → z` → `ξ_n = (P(u_n) - w)/t → ξ` → `φ ξ_n → φ ξ` → `z = φ ξ ∈ U`!
        rw [mem_closure_iff_seq_limit] at hcl
        rcases hcl with ⟨u, huU, hulim⟩
        choose ξs hξs hu_eq using fun n => huU n
        have hξ_lim : Tendsto ξs atTop (𝓝 ξ) := by
          have h1 : Tendsto (fun n => (P_poly.eval (u n) - w) / (t : ℂ)) atTop (𝓝 ξ) :=
            (((P_poly.continuous.tendsto z).comp hulim).sub tendsto_const_nhds).div_const (t : ℂ)
          refine h1.congr fun n => ?_
          rw [← hu_eq n, hinv _ (hξs n), add_sub_cancel_left, mul_div_cancel_left₀ _ ht_ne]
        have hφ_lim : Tendsto (fun n => φ (ξs n)) atTop (𝓝 (φ ξ)) :=
          (hφ.continuousOn.continuousAt (isOpen_ball.mem_nhds hξB)).tendsto.comp hξ_lim
        have hφ_lim' : Tendsto u atTop (𝓝 (φ ξ)) := hφ_lim.congr hu_eq
        have hz_eq : z = φ ξ := tendsto_nhds_unique hulim hφ_lim'
        exact hzU ⟨ξ, hξB, hz_eq.symm⟩
      have hnorm_le : ‖P_poly.eval z - w‖ ≤ t := by
        rw [mem_closure_iff_seq_limit] at hcl
        rcases hcl with ⟨u, huU, hulim⟩
        have hlim : Tendsto (fun n => ‖P_poly.eval (u n) - w‖) atTop (𝓝 ‖P_poly.eval z - w‖) :=
          ((continuous_norm.comp (P_poly.continuous.sub continuous_const)).tendsto z).comp hulim
        refine le_of_tendsto hlim (Eventually.of_forall fun n => ?_)
        rcases huU n with ⟨ξ, hξ, hφξ⟩
        rw [← hφξ, hinv ξ hξ, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
        have : ‖ξ‖ < 1 := mem_ball_zero_iff.mp hξ; nlinarith
      have hnorm_eq : ‖P_poly.eval z - w‖ = t := le_antisymm hnorm_le hnorm_ge
      set ξz : ℂ := (P_poly.eval z - w) / (t : ℂ)
      have hξz_norm : ‖ξz‖ = 1 := by
        dsimp [ξz]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ht.le, hnorm_eq, div_self ht.ne']
      have he_ne_ξz : e - ξz ≠ 0 := by
        intro h0; apply hPz_ne_v
        have h1 : ξz = e := (sub_eq_zero.mp h0).symm
        dsimp [ξz] at h1
        have h2 : P_poly.eval z - w = (t : ℂ) * e := by
          have := (div_eq_iff ht_ne).mp h1; linear_combination this
        rw [hv]; linear_combination h2
      -- Continuous `y ↦ ((e + ξ(y)) / (e - ξ(y))).re` takes value `(1 - 1²) / ‖e - ξz‖² = 0 < T` at `z`!
      let G : ℂ → ℝ := fun y =>
        let ξ := (P_poly.eval y - w) / (t : ℂ)
        ((e + ξ) / (e - ξ)).re
      have hGz : G z = 0 := by
        dsimp [G]; change ((e + ξz) / (e - ξz)).re = 0
        rw [cayley_poisson_re_eq he he_ne_ξz, hξz_norm]; simp
      have hG_cont : ContinuousAt G z := by
        have hξc : ContinuousAt (fun y => (P_poly.eval y - w) / (t : ℂ)) z :=
          ((P_poly.continuous.continuousAt).sub continuousAt_const).div_const (t : ℂ)
        exact Complex.continuous_re.continuousAt.comp
          ((continuousAt_const.add hξc).div (continuousAt_const.sub hξc) he_ne_ξz)
      filter_upwards [hG_cont.tendsto.eventually (Iio_mem_nhds (hGz.symm ▸ hT))] with y hy
      dsimp [coalescenceH]
      split_ifs with hyU
      · exact max_eq_right (by linarith)
      · rfl
    · -- `z ∉ closure U`: `coalescenceH ≡ 0` on `(closure U)ᶜ`!
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hcl] with y hy
      dsimp [coalescenceH]
      rw [if_neg (fun hyU => hy (subset_closure hyU))]
  -- On `U`, `coalescenceH` equals `max ((K z).re) 0` where `K(z) = (e + ξ(z)) / (e - ξ(z)) - T` is holomorphic!
  let K : ℂ → ℂ := fun z =>
    let ξ := (P_poly.eval z - w) / (t : ℂ)
    (e + ξ) / (e - ξ) - (T : ℂ)
  have hK_den : ∀ z ∈ U, e - (P_poly.eval z - w) / (t : ℂ) ≠ 0 := by
    rintro z ⟨ξ, hξ, rfl⟩
    rw [hinv ξ hξ, add_sub_cancel_left, mul_div_cancel_left₀ _ ht_ne]
    intro h0; have : ξ = e := (sub_eq_zero.mp h0).symm
    have h1 : ‖ξ‖ < 1 := mem_ball_zero_iff.mp hξ
    rw [this, he] at h1; exact lt_irrefl 1 h1
  have hK_diff : DifferentiableOn ℂ K U := by
    have hξd : DifferentiableOn ℂ (fun z => (P_poly.eval z - w) / (t : ℂ)) U :=
      ((P_poly.differentiable.differentiableOn).sub (differentiableOn_const w)).div_const (t : ℂ)
    exact (((differentiableOn_const e).add hξd).div ((differentiableOn_const e).sub hξd) hK_den).sub
      (differentiableOn_const (T : ℂ))
  have hH_on_U : ∀ z ∈ U, coalescenceH P_poly w e t T φ z = max (K z).re 0 := fun z hz => by
    dsimp [coalescenceH, K]; rw [if_pos hz]
  -- Assemble all 5 fields of `IsSubharmonicPhase`!
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro z _; dsimp [coalescenceH]; split_ifs <;> [exact le_max_right _ _; exact le_rfl]
  · intro z hz
    by_cases hzU : z ∈ U
    · have hcont_at : ContinuousAt (fun y => max (K y).re 0) z :=
        (Complex.continuous_re.continuousAt.comp (hK_diff.continuousOn.continuousAt (hU_open.mem_nhds hzU))).max continuousAt_const
      exact (hcont_at.congr (Filter.eventually_of_mem (hU_open.mem_nhds hzU) (fun y hy => (hH_on_U y hy).symm))).continuousWithinAt
    · exact ((continuousAt_const (y := (0 : ℝ))).congr
        ((hzero_outside z hz hzU).mono fun y hy => hy.symm)).continuousWithinAt
  · -- `grad_bounded`: on `closedBall 0 r` (`r < 2 R`), `{H_i > 0} ∩ closedBall 0 r` has compact closure inside `U`!
    intro r hr0 hr2R
    let S : Set ℂ := closure {z ∈ Metric.ball (0 : ℂ) (2 * R) | 0 < coalescenceH P_poly w e t T φ z} ∩
      Metric.closedBall (0 : ℂ) r
    have hS_comp : IsCompact S := (isCompact_closedBall 0 r).of_isClosed_subset
      (isClosed_closure.inter isClosed_closedBall) Set.inter_subset_right
    have hS_sub_U : S ⊆ U := by
      rintro z ⟨hzcl, hzcb⟩
      by_contra hzU
      have h0ev := hzero_outside z (closedBall_subset_ball hr2R hzcb) hzU
      obtain ⟨u, hu_0, hu_pos⟩ := Filter.frequently_iff.mp
        (mem_closure_iff_frequently.mp hzcl) h0ev
      -- `0 < H u` contradicts `H u = 0`!
      have hu_0' : coalescenceH P_poly w e t T φ u = 0 := hu_0
      linarith [hu_pos.2]
    by_cases hSne : S.Nonempty
    · obtain ⟨zM, _, hzM⟩ := hS_comp.exists_isMaxOn hSne
        (continuous_norm.comp_continuousOn ((hK_diff.analyticOnNhd hU_open).deriv.continuousOn.mono hS_sub_U))
      refine ⟨‖deriv K zM‖, norm_nonneg _, fun z hzcb hzpos => ?_⟩
      have hzS : z ∈ S := ⟨subset_closure ⟨closedBall_subset_ball hr2R hzcb, hzpos⟩, hzcb⟩
      have hzU : z ∈ U := hS_sub_U hzS
      -- Near `z ∈ U ∩ {H > 0}`, `coalescenceH = (K ·).re`!
      have hKpos : 0 < (K z).re := by rw [hH_on_U z hzU] at hzpos; exact (lt_max_iff.mp hzpos).resolve_right (lt_irrefl 0)
      have hev_eq : coalescenceH P_poly w e t T φ =ᶠ[𝓝 z] fun y => (K y).re := by
        have hpos_ev := (Complex.continuous_re.continuousAt.comp
          (hK_diff.continuousOn.continuousAt (hU_open.mem_nhds hzU))).tendsto.eventually (Ioi_mem_nhds hKpos)
        filter_upwards [hU_open.mem_nhds hzU, hpos_ev] with y hyU hypos
        dsimp only [Function.comp_def] at hypos
        rw [hH_on_U y hyU, max_eq_left hypos.le]
      have hgrad_eq : gradSqReal (coalescenceH P_poly w e t T φ) z = gradSqReal (fun y => (K y).re) z := by
        unfold gradSqReal partialX partialY
        rw [hev_eq.fderiv_eq]
      rw [hgrad_eq, ((re_holomorphic_grad_and_laplacian hU_open hK_diff).2 z hzU).2.2.1]
      exact pow_le_pow_left₀ (norm_nonneg _) (hzM hzS) 2
    · refine ⟨0, le_rfl, fun z hzcb hzpos => ?_⟩
      exfalso; exact hSne ⟨z, subset_closure ⟨closedBall_subset_ball hr2R hzcb, hzpos⟩, hzcb⟩
  · -- `contDiffOn_pos`: locally `(K ·).re` on `{H > 0} ∩ ball 0 (2 R) ⊆ U`!
    intro z ⟨hzB, hzpos⟩
    have hzU : z ∈ U := by
      by_contra hnot; dsimp [coalescenceH] at hzpos; rw [if_neg hnot] at hzpos; exact lt_irrefl 0 hzpos
    have hKpos : 0 < (K z).re := by rw [hH_on_U z hzU] at hzpos; exact (lt_max_iff.mp hzpos).resolve_right (lt_irrefl 0)
    have hev_eq : coalescenceH P_poly w e t T φ =ᶠ[𝓝 z] fun y => (K y).re := by
      have hpos_ev := (Complex.continuous_re.continuousAt.comp
        (hK_diff.continuousOn.continuousAt (hU_open.mem_nhds hzU))).tendsto.eventually (Ioi_mem_nhds hKpos)
      filter_upwards [hU_open.mem_nhds hzU, hpos_ev] with y hyU hypos
      dsimp only [Function.comp_def] at hypos
      rw [hH_on_U y hyU, max_eq_left hypos.le]
    have hcd : ContDiffAt ℝ 2 (fun y => (K y).re) z :=
      Complex.reCLM.contDiff.contDiffAt.comp z
        (((hK_diff.analyticAt (hU_open.mem_nhds hzU)).contDiffAt.restrict_scalars ℝ).of_le le_top)
    exact (hcd.congr_of_eventuallyEq hev_eq).contDiffWithinAt
  · -- `laplacian_nonneg_pos`: locally `(K ·).re`, so `laplacianReal = 0 ≥ 0`!
    intro z hzB hzpos
    have hzU : z ∈ U := by
      by_contra hnot; dsimp [coalescenceH] at hzpos; rw [if_neg hnot] at hzpos; exact lt_irrefl 0 hzpos
    have hKpos : 0 < (K z).re := by rw [hH_on_U z hzU] at hzpos; exact (lt_max_iff.mp hzpos).resolve_right (lt_irrefl 0)
    have hev_eq : coalescenceH P_poly w e t T φ =ᶠ[𝓝 z] fun y => (K y).re := by
      have hpos_ev := (Complex.continuous_re.continuousAt.comp
        (hK_diff.continuousOn.continuousAt (hU_open.mem_nhds hzU))).tendsto.eventually (Ioi_mem_nhds hKpos)
      filter_upwards [hU_open.mem_nhds hzU, hpos_ev] with y hyU hypos
      dsimp only [Function.comp_def] at hypos
      rw [hH_on_U y hyU, max_eq_left hypos.le]
    have hlap_eq : laplacianReal (coalescenceH P_poly w e t T φ) z = laplacianReal (fun y => (K y).re) z := by
      unfold laplacianReal partialX partialY
      have hev_fx : (fun u => fderiv ℝ (coalescenceH P_poly w e t T φ) u 1) =ᶠ[𝓝 z]
          fun u => fderiv ℝ (fun y => (K y).re) u 1 :=
        (hev_eq.eventuallyEq_nhds).mono fun u hu => by dsimp only; rw [hu.fderiv_eq]
      have hev_fy : (fun u => fderiv ℝ (coalescenceH P_poly w e t T φ) u Complex.I) =ᶠ[𝓝 z]
          fun u => fderiv ℝ (fun y => (K y).re) u Complex.I :=
        (hev_eq.eventuallyEq_nhds).mono fun u hu => by dsimp only; rw [hu.fderiv_eq]
      rw [hev_fx.fderiv_eq, hev_fy.fderiv_eq]
    rw [hlap_eq, ((re_holomorphic_grad_and_laplacian hU_open hK_diff).2 z hzU).2.2.2]

/-! ### Part 2: Switching Phase `N_i(z; h, M)` (`IsSubharmonicPhase` & Exact Laplacian Bound) -/

/-- Proposition 4.3 switching phase `N_i(z; h, M)` (matching `switching_phase_N_bounds`). -/
def switchingPhaseN (P_poly : ℂ[X]) (v : ℂ) (h M : ℝ) (z : ℂ) : ℝ :=
  let Q : ℂ := P_poly.derivative.eval z
  let X : ℂ := P_poly.eval z - z * Q
  let Z : ℂ := Q / (h : ℂ)
  let u : ℝ := -Real.log ‖Z‖
  let S : ℝ :=
    Real.exp ((X - v).re / (5 * M)) + Real.exp (-(X - v).re / (5 * M)) +
    Real.exp ((X - v).im / (5 * M)) + Real.exp (-(X - v).im / (5 * M))
  if ‖Z‖ < 1 then max (u - (u + 1 - ‖Z‖) / 32 * S) 0 else 0

/-- Real product rule for `partialX`, `partialY`, and `laplacianReal` on `C²` functions. -/
private lemma laplacianReal_mul {U : Set ℂ} (hU : IsOpen U) {A B : ℂ → ℝ}
    (hA : ContDiffOn ℝ 2 A U) (hB : ContDiffOn ℝ 2 B U) {z : ℂ} (hz : z ∈ U) :
    laplacianReal (fun w => A w * B w) z =
      laplacianReal A z * B z +
      2 * (partialX A z * partialX B z + partialY A z * partialY B z) +
      A z * laplacianReal B z := by
  have h_dir : ∀ v : ℂ,
      (fun w => fderiv ℝ (fun x => A x * B x) w v) =ᶠ[𝓝 z]
        fun w => fderiv ℝ A w v * B w + A w * fderiv ℝ B w v := fun v => by
    filter_upwards [hU.mem_nhds hz] with w hw
    have hAd := (hA.contDiffAt (hU.mem_nhds hw)).differentiableAt (by norm_num) |>.hasFDerivAt
    have hBd := (hB.contDiffAt (hU.mem_nhds hw)).differentiableAt (by norm_num) |>.hasFDerivAt
    have := congrArg (fun L : ℂ →L[ℝ] ℝ => L v) (hAd.mul hBd).fderiv
    simpa [Pi.mul_def, mul_comm, add_comm] using this
  have h2_dir : ∀ v : ℂ,
      fderiv ℝ (fun w => fderiv ℝ (fun x => A x * B x) w v) z v =
        fderiv ℝ (fun w => fderiv ℝ A w v) z v * B z +
        2 * (fderiv ℝ A z v * fderiv ℝ B z v) +
        A z * fderiv ℝ (fun w => fderiv ℝ B w v) z v := fun v => by
    rw [(h_dir v).fderiv_eq]
    have hA1 : ContDiffAt ℝ 1 (fun w => fderiv ℝ A w v) z :=
      ((hA.contDiffAt (hU.mem_nhds hz)).fderiv_right (by norm_num)).clm_apply contDiffAt_const
    have hB1 : ContDiffAt ℝ 1 (fun w => fderiv ℝ B w v) z :=
      ((hB.contDiffAt (hU.mem_nhds hz)).fderiv_right (by norm_num)).clm_apply contDiffAt_const
    have hAd := (hA.contDiffAt (hU.mem_nhds hz)).differentiableAt (by norm_num) |>.hasFDerivAt
    have hBd := (hB.contDiffAt (hU.mem_nhds hz)).differentiableAt (by norm_num) |>.hasFDerivAt
    have hA1d := (hA1.differentiableAt (by norm_num)).hasFDerivAt
    have hB1d := (hB1.differentiableAt (by norm_num)).hasFDerivAt
    have hsum : HasFDerivAt (fun w => fderiv ℝ A w v * B w + A w * fderiv ℝ B w v) _ z :=
      (hA1d.mul hBd).add (hAd.mul hB1d)
    rw [hsum.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  unfold laplacianReal partialX partialY
  linarith [h2_dir 1, h2_dir Complex.I]

/-- Exact gradient and Laplacian of `A(z) = exp((g z).re)` for holomorphic `g` on open `U`:
    `partialX A = A * (g').re`, `partialY A = -A * (g').im`, `laplacianReal A = A * ‖g'‖²`. -/
private lemma exp_re_holo_grad_laplacian {U : Set ℂ} (hU : IsOpen U) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g U) :
    ContDiffOn ℝ 2 (fun z => Real.exp ((g z).re)) U ∧
    ∀ z ∈ U,
      partialX (fun w => Real.exp ((g w).re)) z = Real.exp ((g z).re) * (deriv g z).re ∧
      partialY (fun w => Real.exp ((g w).re)) z = Real.exp ((g z).re) * (-(deriv g z).im) ∧
      laplacianReal (fun w => Real.exp ((g w).re)) z = Real.exp ((g z).re) * ‖deriv g z‖ ^ 2 := by
  have hgre_cd : ContDiffOn ℝ 2 (fun z => (g z).re) U := fun z hz =>
    (Complex.reCLM.contDiff.contDiffAt.comp z
      (((hg.analyticAt (hU.mem_nhds hz)).contDiffAt.restrict_scalars ℝ).of_le le_top)).contDiffWithinAt
  have hA_cd : ContDiffOn ℝ 2 (fun z => Real.exp ((g z).re)) U :=
    Real.contDiff_exp.comp_contDiffOn hgre_cd
  refine ⟨hA_cd, fun z hz => ?_⟩
  have h1 : ∀ w ∈ U, partialX (fun x => Real.exp ((g x).re)) w = Real.exp ((g w).re) * (deriv g w).re ∧
      partialY (fun x => Real.exp ((g x).re)) w = Real.exp ((g w).re) * (-(deriv g w).im) := fun w hw => by
    have hgd := ((hgre_cd.contDiffAt (hU.mem_nhds hw)).differentiableAt (by norm_num)).hasFDerivAt
    have hcomp := (Real.hasDerivAt_exp ((g w).re)).comp_hasFDerivAt w hgd
    have hre := (re_holomorphic_grad_and_laplacian hU hg).2 w hw
    constructor
    · change fderiv ℝ (Real.exp ∘ fun x => (g x).re) w 1 = _
      rw [hcomp.fderiv]; simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
      have h1 := hre.1; unfold partialX at h1; rw [h1]
    · change fderiv ℝ (Real.exp ∘ fun x => (g x).re) w Complex.I = _
      rw [hcomp.fderiv]; simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
      have h2 := hre.2.1; unfold partialY at h2; rw [h2]
  have hpx_eq : partialX (fun x => Real.exp ((g x).re)) =ᶠ[𝓝 z] fun w => Real.exp ((g w).re) * (deriv g w).re :=
    Filter.eventually_of_mem (hU.mem_nhds hz) (fun w hw => (h1 w hw).1)
  have hpy_eq : partialY (fun x => Real.exp ((g x).re)) =ᶠ[𝓝 z] fun w => Real.exp ((g w).re) * (-(deriv g w).im) :=
    Filter.eventually_of_mem (hU.mem_nhds hz) (fun w hw => (h1 w hw).2)
  have hdg : DifferentiableOn ℂ (deriv g) U := (hg.analyticOnNhd hU).deriv.differentiableOn
  have hdg_re := (re_holomorphic_grad_and_laplacian hU hdg).2 z hz
  have hdg_im_neg : partialY (fun w => -(deriv g w).im) z = -(deriv (deriv g) z).re := by
    -- `-(H w).im = (I * H w).re`!
    have hIH : DifferentiableOn ℂ (fun w => Complex.I * deriv g w) U := (differentiableOn_const _).mul hdg
    have hcongr : (fun w => -(deriv g w).im) = fun w => (Complex.I * deriv g w).re := by ext w; simp
    rw [hcongr, ((re_holomorphic_grad_and_laplacian hU hIH).2 z hz).2.1]
    have hd : deriv (fun w => Complex.I * deriv g w) z = Complex.I * deriv (deriv g) z :=
      (((hdg.differentiableAt (hU.mem_nhds hz)).hasDerivAt).const_mul Complex.I).deriv
    rw [hd]; simp
  have hA_d := ((hA_cd.contDiffAt (hU.mem_nhds hz)).differentiableAt (by norm_num)).hasFDerivAt
  have hre_d : HasFDerivAt (fun w => (deriv g w).re) (fderiv ℝ (fun w => (deriv g w).re) z) z :=
    (Complex.reCLM.differentiable.differentiableAt.comp z
      ((hdg.differentiableAt (hU.mem_nhds hz)).restrictScalars ℝ)).hasFDerivAt
  have him_d : HasFDerivAt (fun w => -(deriv g w).im) (fderiv ℝ (fun w => -(deriv g w).im) z) z :=
    ((Complex.imCLM.differentiable.differentiableAt.comp z
      ((hdg.differentiableAt (hU.mem_nhds hz)).restrictScalars ℝ)).neg).hasFDerivAt
  have hxx : partialX (partialX (fun x => Real.exp ((g x).re))) z =
      Real.exp ((g z).re) * (deriv g z).re ^ 2 + Real.exp ((g z).re) * (deriv (deriv g) z).re := by
    change fderiv ℝ (partialX (fun x => Real.exp ((g x).re))) z 1 = _
    have hprod : HasFDerivAt (fun w => Real.exp ((g w).re) * (deriv g w).re) _ z := hA_d.mul hre_d
    rw [hpx_eq.fderiv_eq, hprod.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    have hpxz := (h1 z hz).1; unfold partialX at hpxz
    have hdx := hdg_re.1; unfold partialX at hdx
    rw [hpxz, hdx]; ring
  have hyy : partialY (partialY (fun x => Real.exp ((g x).re))) z =
      Real.exp ((g z).re) * (deriv g z).im ^ 2 - Real.exp ((g z).re) * (deriv (deriv g) z).re := by
    change fderiv ℝ (partialY (fun x => Real.exp ((g x).re))) z Complex.I = _
    have hprod : HasFDerivAt (fun w => Real.exp ((g w).re) * (-(deriv g w).im)) _ z := hA_d.mul him_d
    rw [hpy_eq.fderiv_eq, hprod.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    have hpyz := (h1 z hz).2; unfold partialY at hpyz
    unfold partialY at hdg_im_neg
    rw [hpyz, hdg_im_neg]; ring
  refine ⟨(h1 z hz).1, (h1 z hz).2, ?_⟩
  unfold laplacianReal
  rw [hxx, hyy]
  have hnsq : (deriv g z).re ^ 2 + (deriv g z).im ^ 2 = ‖deriv g z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  linear_combination Real.exp ((g z).re) * hnsq

/-- Exact gradient and Laplacian of `log ‖Z ·‖`, `‖Z ·‖`, and `switchingPsi ‖Z ·‖` for nonvanishing
    holomorphic `Z` on open `U`:
    using `H := deriv Z / Z`,
    `laplacianReal (log ‖Z ·‖) = 0`, `laplacianReal ‖Z ·‖ = ‖deriv Z‖² / ‖Z‖`,
    `gradSqReal (switchingPsi ‖Z ·‖) = ((1 + ‖Z‖) / ‖Z‖)² * ‖deriv Z‖²`, and
    `laplacianReal (switchingPsi ‖Z ·‖) = -‖deriv Z‖² / ‖Z‖`! -/
private lemma switchingPsi_norm_holo_grad_laplacian {U : Set ℂ} (hU : IsOpen U) {Z : ℂ → ℂ}
    (hZ : DifferentiableOn ℂ Z U) (hZnz : ∀ z ∈ U, Z z ≠ 0) :
    ContDiffOn ℝ 2 (fun z => -Real.log ‖Z z‖) U ∧
    ContDiffOn ℝ 2 (fun z => switchingPsi ‖Z z‖) U ∧
    ∀ z ∈ U,
      laplacianReal (fun w => -Real.log ‖Z w‖) z = 0 ∧
      gradSqReal (fun w => switchingPsi ‖Z w‖) z = ((1 + ‖Z z‖) / ‖Z z‖) ^ 2 * ‖deriv Z z‖ ^ 2 ∧
      laplacianReal (fun w => switchingPsi ‖Z w‖) z = -(‖deriv Z z‖ ^ 2 / ‖Z z‖) := by
  let H : ℂ → ℂ := fun w => deriv Z w / Z w
  have hH_diff : DifferentiableOn ℂ H U := (hZ.analyticOnNhd hU).deriv.differentiableOn.div hZ hZnz
  have hZ_cd : ContDiffOn ℝ 2 Z U := fun z hz =>
    (((hZ.analyticAt (hU.mem_nhds hz)).contDiffAt.restrict_scalars ℝ).of_le le_top).contDiffWithinAt
  have hnsq_cd : ContDiffOn ℝ 2 (fun w => ‖Z w‖ ^ 2) U := by
    have heq : (fun w => ‖Z w‖ ^ 2) = fun w => (Z w).re ^ 2 + (Z w).im ^ 2 := by
      ext w; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [heq]
    exact ((Complex.reCLM.contDiff.comp_contDiffOn hZ_cd).pow 2).add
      ((Complex.imCLM.contDiff.comp_contDiffOn hZ_cd).pow 2)
  have hnorm_cd : ContDiffOn ℝ 2 (fun w => ‖Z w‖) U := by
    have heq : (fun w => ‖Z w‖) = fun w => Real.sqrt (‖Z w‖ ^ 2) := by
      ext w; exact (Real.sqrt_sq (norm_nonneg _)).symm
    rw [heq]
    exact hnsq_cd.sqrt (fun w hw => (sq_pos_of_pos (norm_pos_iff.mpr (hZnz w hw))).ne')
  have hlog_cd : ContDiffOn ℝ 2 (fun w => Real.log ‖Z w‖) U :=
    hnorm_cd.log (fun w hw => (norm_pos_iff.mpr (hZnz w hw)).ne')
  have hPsi_cd : ContDiffOn ℝ 2 (fun w => switchingPsi ‖Z w‖) U :=
    (hlog_cd.neg.add contDiffOn_const).sub hnorm_cd
  -- First compute `partialX (log ‖Z ·‖) = (H w).re` and `partialY (log ‖Z ·‖) = -(H w).im` on `U`!
  have hlog_p : ∀ w ∈ U,
      partialX (fun x => Real.log ‖Z x‖) w = (H w).re ∧
      partialY (fun x => Real.log ‖Z x‖) w = -(H w).im := by
    intro w hw
    have hZpos : 0 < ‖Z w‖ := norm_pos_iff.mpr (hZnz w hw)
    have hre := (re_holomorphic_grad_and_laplacian hU hZ).2 w hw
    have hIZ : DifferentiableOn ℂ (fun x => -Complex.I * Z x) U := (differentiableOn_const _).mul hZ
    have him_eq : (fun x => (Z x).im) = fun x => (-Complex.I * Z x).re := by ext x; simp
    have him_x : partialX (fun x => (Z x).im) w = (deriv Z w).im := by
      rw [him_eq, ((re_holomorphic_grad_and_laplacian hU hIZ).2 w hw).1]
      have hd : deriv (fun x => -Complex.I * Z x) w = -Complex.I * deriv Z w :=
        (((hZ.differentiableAt (hU.mem_nhds hw)).hasDerivAt).const_mul (-Complex.I)).deriv
      rw [hd]; simp
    have him_y : partialY (fun x => (Z x).im) w = (deriv Z w).re := by
      rw [him_eq, ((re_holomorphic_grad_and_laplacian hU hIZ).2 w hw).2.1]
      have hd : deriv (fun x => -Complex.I * Z x) w = -Complex.I * deriv Z w :=
        (((hZ.differentiableAt (hU.mem_nhds hw)).hasDerivAt).const_mul (-Complex.I)).deriv
      rw [hd]; simp
    -- Differentiate `(1/2) log((Z x).re² + (Z x).im²) = log ‖Z x‖`!
    have hrew : (fun x => Real.log ‖Z x‖) = fun x => (1 / 2 : ℝ) * Real.log ((Z x).re ^ 2 + (Z x).im ^ 2) := by
      ext x
      have hsq : (Z x).re ^ 2 + (Z x).im ^ 2 = ‖Z x‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [hsq, Real.log_pow]; push_cast; ring
    have hu_d : HasFDerivAt (fun x => (Z x).re) (fderiv ℝ (fun x => (Z x).re) w) w :=
      (Complex.reCLM.differentiable.differentiableAt.comp w
        ((hZ.differentiableAt (hU.mem_nhds hw)).restrictScalars ℝ)).hasFDerivAt
    have hv_d : HasFDerivAt (fun x => (Z x).im) (fderiv ℝ (fun x => (Z x).im) w) w :=
      (Complex.imCLM.differentiable.differentiableAt.comp w
        ((hZ.differentiableAt (hU.mem_nhds hw)).restrictScalars ℝ)).hasFDerivAt
    have hnsq_d := (hu_d.pow 2).add (hv_d.pow 2)
    have hnsq_ne : (Z w).re ^ 2 + (Z w).im ^ 2 ≠ 0 := by
      have : (Z w).re ^ 2 + (Z w).im ^ 2 = ‖Z w‖ ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [this]; positivity
    have hfd : HasFDerivAt (fun x => (1 / 2 : ℝ) * Real.log ((Z x).re ^ 2 + (Z x).im ^ 2)) _ w :=
      ((Real.hasDerivAt_log hnsq_ne).comp_hasFDerivAt w hnsq_d).const_mul (1 / 2 : ℝ)
    have hnsq_eq : (Z w).re ^ 2 + (Z w).im ^ 2 = Complex.normSq (Z w) := by rw [Complex.normSq_apply]; ring
    constructor
    · unfold partialX; rw [hrew, hfd.fderiv]
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, smul_eq_mul, pow_one]
      have hux : fderiv ℝ (fun x => (Z x).re) w 1 = (deriv Z w).re := hre.1
      have hvx : fderiv ℝ (fun x => (Z x).im) w 1 = (deriv Z w).im := him_x
      rw [hux, hvx, hnsq_eq]
      dsimp [H]; rw [Complex.div_re]; simp only [nsmul_eq_mul, Nat.cast_ofNat, pow_one]; ring
    · unfold partialY; rw [hrew, hfd.fderiv]
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, smul_eq_mul, pow_one]
      have huy : fderiv ℝ (fun x => (Z x).re) w Complex.I = -(deriv Z w).im := hre.2.1
      have hvy : fderiv ℝ (fun x => (Z x).im) w Complex.I = (deriv Z w).re := him_y
      rw [huy, hvy, hnsq_eq]
      dsimp [H]; rw [Complex.div_im]; simp only [nsmul_eq_mul, Nat.cast_ofNat, pow_one]; ring
  -- Deduce `partialX ‖Z ·‖ = ‖Z w‖ * (H w).re` and `partialY ‖Z ·‖ = ‖Z w‖ * (-(H w).im)` on `U`!
  have hnorm_p : ∀ w ∈ U,
      partialX (fun x => ‖Z x‖) w = ‖Z w‖ * (H w).re ∧
      partialY (fun x => ‖Z x‖) w = ‖Z w‖ * (-(H w).im) := by
    intro w hw
    have hZpos : 0 < ‖Z w‖ := norm_pos_iff.mpr (hZnz w hw)
    have hrew : (fun x => ‖Z x‖) =ᶠ[𝓝 w] fun x => Real.exp (Real.log ‖Z x‖) :=
      Filter.eventually_of_mem (hU.mem_nhds hw) (fun x hx => (Real.exp_log (norm_pos_iff.mpr (hZnz x hx))).symm)
    have hld := ((hlog_cd.contDiffAt (hU.mem_nhds hw)).differentiableAt (by norm_num)).hasFDerivAt
    have hfd := (Real.hasDerivAt_exp (Real.log ‖Z w‖)).comp_hasFDerivAt w hld
    rw [Real.exp_log hZpos] at hfd
    constructor
    · unfold partialX; rw [hrew.fderiv_eq]; change fderiv ℝ (Real.exp ∘ fun x => Real.log ‖Z x‖) w 1 = _
      rw [hfd.fderiv]; simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
      have h1 := (hlog_p w hw).1; unfold partialX at h1; rw [h1]
    · unfold partialY; rw [hrew.fderiv_eq]; change fderiv ℝ (Real.exp ∘ fun x => Real.log ‖Z x‖) w Complex.I = _
      rw [hfd.fderiv]; simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
      have h2 := (hlog_p w hw).2; unfold partialY at h2; rw [h2]
  refine ⟨hlog_cd.neg, hPsi_cd, fun z hz => ?_⟩
  have hZpos : 0 < ‖Z z‖ := norm_pos_iff.mpr (hZnz z hz)
  have hH_re := (re_holomorphic_grad_and_laplacian hU hH_diff).2 z hz
  have hH_im_neg : partialY (fun w => -(H w).im) z = -(deriv H z).re := by
    have hIH : DifferentiableOn ℂ (fun w => Complex.I * H w) U := (differentiableOn_const _).mul hH_diff
    have hcongr : (fun w => -(H w).im) = fun w => (Complex.I * H w).re := by ext w; simp
    rw [hcongr, ((re_holomorphic_grad_and_laplacian hU hIH).2 z hz).2.1]
    have hd : deriv (fun w => Complex.I * H w) z = Complex.I * deriv H z :=
      (((hH_diff.differentiableAt (hU.mem_nhds hz)).hasDerivAt).const_mul Complex.I).deriv
    rw [hd]; simp
  have hlap_log : laplacianReal (fun w => Real.log ‖Z w‖) z = 0 := by
    unfold laplacianReal partialX partialY
    have hev_x : (fun w => fderiv ℝ (fun x => Real.log ‖Z x‖) w 1) =ᶠ[𝓝 z] fun w => (H w).re :=
      Filter.eventually_of_mem (hU.mem_nhds hz) (fun w hw => (hlog_p w hw).1)
    have hev_y : (fun w => fderiv ℝ (fun x => Real.log ‖Z x‖) w Complex.I) =ᶠ[𝓝 z] fun w => -(H w).im :=
      Filter.eventually_of_mem (hU.mem_nhds hz) (fun w hw => (hlog_p w hw).2)
    rw [hev_x.fderiv_eq, hev_y.fderiv_eq]
    have hx := hH_re.1; unfold partialX at hx
    unfold partialY at hH_im_neg
    linarith
  have hlap_neg_log : laplacianReal (fun w => -Real.log ‖Z w‖) z = 0 := by
    have hev_x : (fun w => partialX (fun x => -Real.log ‖Z x‖) w) =ᶠ[𝓝 z] fun w => -partialX (fun x => Real.log ‖Z x‖) w :=
      Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw => by
        have hd : HasFDerivAt (fun x => -Real.log ‖Z x‖) (-fderiv ℝ (fun x => Real.log ‖Z x‖) w) w :=
          (((hlog_cd.contDiffAt (hU.mem_nhds hw)).differentiableAt (by norm_num)).hasFDerivAt).neg
        dsimp only; unfold partialX; rw [hd.fderiv]; simp
    have hev_y : (fun w => partialY (fun x => -Real.log ‖Z x‖) w) =ᶠ[𝓝 z] fun w => -partialY (fun x => Real.log ‖Z x‖) w :=
      Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw => by
        have hd : HasFDerivAt (fun x => -Real.log ‖Z x‖) (-fderiv ℝ (fun x => Real.log ‖Z x‖) w) w :=
          (((hlog_cd.contDiffAt (hU.mem_nhds hw)).differentiableAt (by norm_num)).hasFDerivAt).neg
        dsimp only; unfold partialY; rw [hd.fderiv]; simp
    have hpx1 : HasFDerivAt (fun w => -partialX (fun x => Real.log ‖Z x‖) w) _ z :=
      ((((hlog_cd.contDiffAt (hU.mem_nhds hz)).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt one_ne_zero).hasFDerivAt.neg
    have hpy1 : HasFDerivAt (fun w => -partialY (fun x => Real.log ‖Z x‖) w) _ z :=
      ((((hlog_cd.contDiffAt (hU.mem_nhds hz)).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt one_ne_zero).hasFDerivAt.neg
    change fderiv ℝ (fun w => partialX (fun x => -Real.log ‖Z x‖) w) z 1 +
        fderiv ℝ (fun w => partialY (fun x => -Real.log ‖Z x‖) w) z Complex.I = 0
    rw [hev_x.fderiv_eq, hev_y.fderiv_eq, hpx1.fderiv, hpy1.fderiv]
    simp only [ContinuousLinearMap.neg_apply]
    unfold laplacianReal partialX partialY at hlap_log
    linarith
  have hlap_norm : laplacianReal (fun w => ‖Z w‖) z = ‖deriv Z z‖ ^ 2 / ‖Z z‖ := by
    have hnd := ((hnorm_cd.contDiffAt (hU.mem_nhds hz)).differentiableAt (by norm_num)).hasFDerivAt
    have hHre_d : HasFDerivAt (fun w => (H w).re) (fderiv ℝ (fun w => (H w).re) z) z :=
      (Complex.reCLM.differentiable.differentiableAt.comp z
        ((hH_diff.differentiableAt (hU.mem_nhds hz)).restrictScalars ℝ)).hasFDerivAt
    have hHim_d : HasFDerivAt (fun w => -(H w).im) (fderiv ℝ (fun w => -(H w).im) z) z :=
      ((Complex.imCLM.differentiable.differentiableAt.comp z
        ((hH_diff.differentiableAt (hU.mem_nhds hz)).restrictScalars ℝ)).neg).hasFDerivAt
    have hev_x : (fun w => partialX (fun x => ‖Z x‖) w) =ᶠ[𝓝 z] fun w => ‖Z w‖ * (H w).re :=
      Filter.eventually_of_mem (hU.mem_nhds hz) (fun w hw => (hnorm_p w hw).1)
    have hev_y : (fun w => partialY (fun x => ‖Z x‖) w) =ᶠ[𝓝 z] fun w => ‖Z w‖ * (-(H w).im) :=
      Filter.eventually_of_mem (hU.mem_nhds hz) (fun w hw => (hnorm_p w hw).2)
    have hprod_x : HasFDerivAt (fun w => ‖Z w‖ * (H w).re) _ z := hnd.mul hHre_d
    have hprod_y : HasFDerivAt (fun w => ‖Z w‖ * (-(H w).im)) _ z := hnd.mul hHim_d
    change fderiv ℝ (fun w => partialX (fun x => ‖Z x‖) w) z 1 +
        fderiv ℝ (fun w => partialY (fun x => ‖Z x‖) w) z Complex.I = _
    rw [hev_x.fderiv_eq, hev_y.fderiv_eq, hprod_x.fderiv, hprod_y.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    have hnx := (hnorm_p z hz).1; unfold partialX at hnx
    have hny := (hnorm_p z hz).2; unfold partialY at hny
    have hx := hH_re.1; unfold partialX at hx
    unfold partialY at hH_im_neg
    rw [hnx, hny, hx, hH_im_neg]
    have hHnsq : (H z).re ^ 2 + (H z).im ^ 2 = ‖deriv Z z‖ ^ 2 / ‖Z z‖ ^ 2 := by
      calc (H z).re ^ 2 + (H z).im ^ 2 = Complex.normSq (H z) := by rw [Complex.normSq_apply]; ring
        _ = ‖H z‖ ^ 2 := Complex.normSq_eq_norm_sq _
        _ = ‖deriv Z z‖ ^ 2 / ‖Z z‖ ^ 2 := by simp [H, norm_div, div_pow]
    have hstep : ‖Z z‖ * ((H z).re ^ 2 + (H z).im ^ 2) = ‖deriv Z z‖ ^ 2 / ‖Z z‖ := by
      rw [hHnsq]; field_simp [hZpos.ne']
    linarith
  -- Finally, `switchingPsi ‖Z w‖ = -Real.log ‖Z w‖ + 1 - ‖Z w‖`!
  have hPsi_p : ∀ w ∈ U,
      partialX (fun x => switchingPsi ‖Z x‖) w = -(1 + ‖Z w‖) * (H w).re ∧
      partialY (fun x => switchingPsi ‖Z x‖) w = (1 + ‖Z w‖) * (H w).im := fun w hw => by
    have hld := ((hlog_cd.contDiffAt (hU.mem_nhds hw)).differentiableAt (by norm_num)).hasFDerivAt
    have hnd := ((hnorm_cd.contDiffAt (hU.mem_nhds hw)).differentiableAt (by norm_num)).hasFDerivAt
    have hfd : HasFDerivAt (fun x => -Real.log ‖Z x‖ + 1 - ‖Z x‖) _ w :=
      (hld.neg.add (hasFDerivAt_const (1 : ℝ) w)).sub hnd
    constructor
    · unfold switchingPsi partialX; rw [hfd.fderiv]; simp only [ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.add_apply, ContinuousLinearMap.neg_apply, ContinuousLinearMap.zero_apply, add_zero]
      have h1 := (hlog_p w hw).1; have h2 := (hnorm_p w hw).1; unfold partialX at h1 h2
      rw [h1, h2]; ring
    · unfold switchingPsi partialY; rw [hfd.fderiv]; simp only [ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.add_apply, ContinuousLinearMap.neg_apply, ContinuousLinearMap.zero_apply, add_zero]
      have h1 := (hlog_p w hw).2; have h2 := (hnorm_p w hw).2; unfold partialY at h1 h2
      rw [h1, h2]; ring
  refine ⟨hlap_neg_log, ?_, ?_⟩
  · unfold gradSqReal; rw [(hPsi_p z hz).1, (hPsi_p z hz).2]
    have hHnsq : (H z).re ^ 2 + (H z).im ^ 2 = ‖deriv Z z‖ ^ 2 / ‖Z z‖ ^ 2 := by
      calc (H z).re ^ 2 + (H z).im ^ 2 = Complex.normSq (H z) := by rw [Complex.normSq_apply]; ring
        _ = ‖H z‖ ^ 2 := Complex.normSq_eq_norm_sq _
        _ = ‖deriv Z z‖ ^ 2 / ‖Z z‖ ^ 2 := by simp [H, norm_div, div_pow]
    have : (-(1 + ‖Z z‖) * (H z).re) ^ 2 + ((1 + ‖Z z‖) * (H z).im) ^ 2 =
        (1 + ‖Z z‖) ^ 2 * ((H z).re ^ 2 + (H z).im ^ 2) := by ring
    rw [this, hHnsq, div_pow]; ring
  · -- `laplacianReal (-log ‖Z‖ + 1 - ‖Z‖) = -laplacianReal (log ‖Z‖) - laplacianReal ‖Z‖ = -‖Z'‖² / ‖Z‖`!
    have hpx_ev : partialX (fun x => switchingPsi ‖Z x‖) =ᶠ[𝓝 z]
        fun w => -partialX (fun x => Real.log ‖Z x‖) w - partialX (fun x => ‖Z x‖) w :=
      Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw => by
        dsimp only; rw [(hPsi_p w hw).1, (hlog_p w hw).1, (hnorm_p w hw).1]; ring
    have hpy_ev : partialY (fun x => switchingPsi ‖Z x‖) =ᶠ[𝓝 z]
        fun w => -partialY (fun x => Real.log ‖Z x‖) w - partialY (fun x => ‖Z x‖) w :=
      Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw => by
        dsimp only; rw [(hPsi_p w hw).2, (hlog_p w hw).2, (hnorm_p w hw).2]; ring
    have hdlx : HasFDerivAt (partialX (fun x => Real.log ‖Z x‖)) _ z :=
      ((((hlog_cd.contDiffAt (hU.mem_nhds hz)).fderiv_right (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := (1 : ℂ)))).differentiableAt one_ne_zero).hasFDerivAt
    have hdly : HasFDerivAt (partialY (fun x => Real.log ‖Z x‖)) _ z :=
      ((((hlog_cd.contDiffAt (hU.mem_nhds hz)).fderiv_right (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := Complex.I))).differentiableAt one_ne_zero).hasFDerivAt
    have hdnx : HasFDerivAt (partialX (fun x => ‖Z x‖)) _ z :=
      ((((hnorm_cd.contDiffAt (hU.mem_nhds hz)).fderiv_right (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := (1 : ℂ)))).differentiableAt one_ne_zero).hasFDerivAt
    have hdny : HasFDerivAt (partialY (fun x => ‖Z x‖)) _ z :=
      ((((hnorm_cd.contDiffAt (hU.mem_nhds hz)).fderiv_right (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := Complex.I))).differentiableAt one_ne_zero).hasFDerivAt
    have hdx : HasFDerivAt (fun w => -partialX (fun x => Real.log ‖Z x‖) w - partialX (fun x => ‖Z x‖) w) _ z := hdlx.neg.sub hdnx
    have hdy : HasFDerivAt (fun w => -partialY (fun x => Real.log ‖Z x‖) w - partialY (fun x => ‖Z x‖) w) _ z := hdly.neg.sub hdny
    change fderiv ℝ (partialX (fun x => switchingPsi ‖Z x‖)) z 1 +
        fderiv ℝ (partialY (fun x => switchingPsi ‖Z x‖)) z Complex.I = _
    rw [hpx_ev.fderiv_eq, hpy_ev.fderiv_eq, hdx.fderiv, hdy.fderiv]
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.neg_apply]
    unfold laplacianReal partialX partialY at hlap_log hlap_norm
    linarith

/-- **`N_i(z; h, M)` is an `IsSubharmonicPhase` on `ball 0 S_0`:**
    Whenever `h * S_0 ≤ M` and every critical point `c ∈ ball 0 S_0` satisfies
    `(5 √2 log 32 + 1) M < ‖P_poly(c) - v‖`, the switching phase `switchingPhaseN P_poly v h M`
    vanishes on an open neighborhood of `{P_poly' = 0} ∩ ball 0 S_0`, is continuous on `ball 0 S_0`,
    has locally bounded gradient, and satisfies `Δ N_i ≥ 0` on `{N_i > 0} ∩ ball 0 S_0`. -/
theorem isSubharmonicPhase_switchingN {P_poly : ℂ[X]} {v : ℂ} {h M S₀ : ℝ}
    (hh : 0 < h) (hM : 0 < M) (hS₀ : 0 < S₀) (hbound : h * S₀ ≤ M)
    (hcrit_sep : ∀ c ∈ Metric.ball (0 : ℂ) S₀, P_poly.derivative.eval c = 0 →
      (5 * Real.sqrt 2 * Real.log 32 + 1) * M < ‖P_poly.eval c - v‖) :
    IsSubharmonicPhase (switchingPhaseN P_poly v h M) 0 S₀ := by
  let Z : ℂ → ℂ := fun z => P_poly.derivative.eval z / (h : ℂ)
  let X : ℂ → ℂ := fun z => P_poly.eval z - z * P_poly.derivative.eval z
  let Sfn : ℂ → ℝ := fun z =>
    Real.exp ((X z - v).re / (5 * M)) + Real.exp (-(X z - v).re / (5 * M)) +
    Real.exp ((X z - v).im / (5 * M)) + Real.exp (-(X z - v).im / (5 * M))
  let Fraw : ℂ → ℝ := fun z => -Real.log ‖Z z‖ - (switchingPsi ‖Z z‖) / 32 * Sfn z
  -- Helper: `switchingPhaseN` vanishes on an open neighborhood of EVERY `c ∈ ball 0 S₀` with `P'(c) = 0`!
  have hzero_near_crit : ∀ c ∈ Metric.ball (0 : ℂ) S₀, P_poly.derivative.eval c = 0 →
      ∀ᶠ z in 𝓝 c, switchingPhaseN P_poly v h M z = 0 := by
    intro c hcB hcQ
    have hgt := hcrit_sep c hcB hcQ
    have hcont : ContinuousAt (fun z => ‖P_poly.eval z - v‖) c :=
      continuous_norm.continuousAt.comp ((P_poly.continuous.continuousAt).sub continuousAt_const)
    filter_upwards [isOpen_ball.mem_nhds hcB, hcont.tendsto.eventually (Ioi_mem_nhds hgt)] with z hzB hzgt
    by_contra hne
    have hpos : 0 < switchingPhaseN P_poly v h M z :=
      lt_of_le_of_ne (by dsimp [switchingPhaseN]; split_ifs <;> [exact le_max_right _ _; exact le_rfl]) (Ne.symm hne)
    have hzh : ‖z‖ * h ≤ M := by
      have hzS : ‖z‖ < S₀ := mem_ball_zero_iff.mp hzB; nlinarith
    have hbd := (switching_phase_N_bounds hh hM hzh (rfl : X z = P_poly.eval z - z * P_poly.derivative.eval z)).1 hpos
    linarith [hbd.2.2]
  -- Helper: `switchingPhaseN` equals `max (Fraw z) 0` on `ball 0 S₀ \ {Q = 0}` whenever `‖Z z‖ < 1`, and `0` when `‖Z z‖ ≥ 1`!
  have hFraw_eq : ∀ z, ‖Z z‖ < 1 → switchingPhaseN P_poly v h M z = max (Fraw z) 0 := fun z hZ1 => by
    dsimp [switchingPhaseN, Fraw, switchingPsi, Z, X, Sfn]; rw [if_pos hZ1]
  -- Helper: `switchingPhaseN` is continuous on `ball 0 S₀`!
  have hcont_N : ContinuousOn (switchingPhaseN P_poly v h M) (Metric.ball 0 S₀) := by
    intro z hzB
    by_cases hQz : P_poly.derivative.eval z = 0
    · exact ((continuousAt_const (y := (0 : ℝ))).congr
        ((hzero_near_crit z hzB hQz).mono fun y hy => hy.symm)).continuousWithinAt
    · have hZnz : Z z ≠ 0 := div_ne_zero hQz (Complex.ofReal_ne_zero.mpr hh.ne')
      have hZc : ContinuousAt Z z := P_poly.derivative.continuous.continuousAt.div_const _
      have hXc : ContinuousAt X z :=
        P_poly.continuous.continuousAt.sub (continuousAt_id.mul P_poly.derivative.continuous.continuousAt)
      have hSc : ContinuousAt Sfn z := (by dsimp [Sfn, X]; fun_prop : Continuous Sfn).continuousAt
      have hFraw_c : ContinuousAt Fraw z := by
        have hnc : ContinuousAt (fun y => ‖Z y‖) z := continuous_norm.continuousAt.comp hZc
        have hlc : ContinuousAt (fun y => Real.log ‖Z y‖) z :=
          ContinuousAt.log hnc (norm_pos_iff.mpr hZnz).ne'
        exact hlc.neg.sub ((((hlc.neg.add continuousAt_const).sub hnc).div_const 32).mul hSc)
      by_cases hZlt : ‖Z z‖ < 1
      · have hev : switchingPhaseN P_poly v h M =ᶠ[𝓝 z] fun y => max (Fraw y) 0 :=
          ((continuous_norm.continuousAt.comp hZc).tendsto.eventually (Iio_mem_nhds hZlt)).mono
            fun y hy => hFraw_eq y hy
        exact (ContinuousAt.congr (hFraw_c.max continuousAt_const) hev.symm).continuousWithinAt
      · by_cases hZgt : 1 < ‖Z z‖
        · have hev : switchingPhaseN P_poly v h M =ᶠ[𝓝 z] fun _ => 0 :=
            ((continuous_norm.continuousAt.comp hZc).tendsto.eventually (Ioi_mem_nhds hZgt)).mono
              fun y hy => by dsimp only [Function.comp_def] at hy; dsimp [switchingPhaseN]; rw [if_neg (not_lt.mpr hy.le)]
          exact (ContinuousAt.congr (continuousAt_const (y := (0 : ℝ))) hev.symm).continuousWithinAt
        · -- `‖Z z‖ = 1`: `Fraw z = 0` AND `switchingPhaseN z = 0`, and `0 ≤ switchingPhaseN y ≤ max (Fraw y) 0 → 0`!
          have hZ1 : ‖Z z‖ = 1 := le_antisymm (not_lt.mp hZgt) (not_lt.mp hZlt)
          have hF0 : Fraw z = 0 := by simp [Fraw, switchingPsi, hZ1]
          have hN0 : switchingPhaseN P_poly v h M z = 0 := by
            dsimp [switchingPhaseN]; rw [if_neg (by rw [hZ1]; exact lt_irrefl 1)]
          have hsq : Tendsto (switchingPhaseN P_poly v h M) (𝓝 z) (𝓝 0) :=
            squeeze_zero (g := fun y => max (Fraw y) 0)
              (fun y => by dsimp [switchingPhaseN]; split_ifs <;> [exact le_max_right _ _; exact le_rfl])
              (fun y => by
                by_cases hy : ‖Z y‖ < 1
                · rw [hFraw_eq y hy]
                · dsimp [switchingPhaseN]; rw [if_neg hy]; exact le_max_right _ _)
              (by
                have h1 : Tendsto (fun y => max (Fraw y) (0 : ℝ)) (𝓝 z) (𝓝 (max (Fraw z) 0)) :=
                  hFraw_c.max (continuousAt_const (y := (0 : ℝ)))
                simpa [hF0] using h1)
          have hca : ContinuousAt (switchingPhaseN P_poly v h M) z := by rw [ContinuousAt, hN0]; exact hsq
          exact hca.continuousWithinAt
  -- Open set `U₀ := {z ∈ ball 0 S₀ | P'(z) ≠ 0}` where `Fraw` is `C²` and `Δ Fraw ≥ 0` on `{‖Z‖ < 1}`!
  let U₀ : Set ℂ := {z ∈ Metric.ball (0 : ℂ) S₀ | P_poly.derivative.eval z ≠ 0}
  have hU₀_open : IsOpen U₀ := isOpen_ball.inter (isOpen_ne.preimage P_poly.derivative.continuous)
  have hZ_diff : DifferentiableOn ℂ Z U₀ := (P_poly.derivative.differentiable.div_const _).differentiableOn
  have hZ_nz : ∀ z ∈ U₀, Z z ≠ 0 := fun z hz => div_ne_zero hz.2 (Complex.ofReal_ne_zero.mpr hh.ne')
  have hX_diff : Differentiable ℂ X := P_poly.differentiable.sub (differentiable_id.mul P_poly.derivative.differentiable)
  have hPsi_props := switchingPsi_norm_holo_grad_laplacian hU₀_open hZ_diff hZ_nz
  -- Define the 4 holomorphic exponents `g_τ(z) = τ * (X z - v) / (5 * M)` for `τ ∈ {1, -1, I, -I}`!
  let gτ : ℂ → ℂ → ℂ := fun τ z => τ * (X z - v) / ((5 * M : ℝ) : ℂ)
  have hgτ_diff : ∀ τ : ℂ, DifferentiableOn ℂ (gτ τ) U₀ := fun τ =>
    (((differentiable_const τ).mul (hX_diff.sub (differentiable_const v))).div_const _).differentiableOn
  have hgτ_deriv_norm : ∀ τ : ℂ, ‖τ‖ = 1 → ∀ z ∈ U₀, ‖deriv (gτ τ) z‖ ≤ ‖deriv Z z‖ / 5 := by
    intro τ hτ z hz
    -- `X'(z) = P'(z) - (P'(z) + z P''(z)) = -z P''(z)`!
    have hXd : HasDerivAt X (-z * P_poly.derivative.derivative.eval z) z := by
      have h1 := P_poly.hasDerivAt z
      have h2 := (hasDerivAt_id z).mul (P_poly.derivative.hasDerivAt z)
      exact (h1.sub h2).congr_deriv (by dsimp only [id]; ring)
    have hgd : HasDerivAt (gτ τ) (τ * (-z * P_poly.derivative.derivative.eval z) / ((5 * M : ℝ) : ℂ)) z :=
      ((hXd.sub_const v).const_mul τ).div_const ((5 * M : ℝ) : ℂ)
    have hZd : HasDerivAt Z (P_poly.derivative.derivative.eval z / (h : ℂ)) z :=
      (P_poly.derivative.hasDerivAt z).div_const (h : ℂ)
    rw [hgd.deriv, hZd.deriv, norm_div, norm_mul, norm_mul, norm_neg, hτ, one_mul,
      Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_div, Complex.norm_real,
      Real.norm_of_nonneg hh.le]
    have hzS : ‖z‖ < S₀ := mem_ball_zero_iff.mp hz.1
    have hzh : ‖z‖ * h ≤ M := by nlinarith
    have hmul : ‖z‖ * ‖P_poly.derivative.derivative.eval z‖ / (5 * M) ≤
        (‖P_poly.derivative.derivative.eval z‖ / h) / 5 := by
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [norm_nonneg (P_poly.derivative.derivative.eval z)]
    exact hmul
  -- Each of the 4 terms `A_τ * Ψ(‖Z‖)` is `C²` on `U₀` and has `laplacianReal ≤ 0` wherever `‖Z z‖ ≤ 1`!
  have hterm_lap : ∀ τ : ℂ, ‖τ‖ = 1 →
      ContDiffOn ℝ 2 (fun z => Real.exp ((gτ τ z).re) * switchingPsi ‖Z z‖) U₀ ∧
      ∀ z ∈ U₀, ‖Z z‖ ≤ 1 →
        laplacianReal (fun w => Real.exp ((gτ τ w).re) * switchingPsi ‖Z w‖) z ≤ 0 := by
    intro τ hτ
    have hexp := exp_re_holo_grad_laplacian hU₀_open (hgτ_diff τ)
    refine ⟨hexp.1.mul hPsi_props.2.1, fun z hz hZ1 => ?_⟩
    rw [laplacianReal_mul hU₀_open hexp.1 hPsi_props.2.1 hz]
    obtain ⟨hAx, hAy, hAlap⟩ := hexp.2 z hz
    obtain ⟨_, hBgrad, hBlap⟩ := hPsi_props.2.2 z hz
    have hA_pos : 0 < Real.exp ((gτ τ z).re) := Real.exp_pos _
    have hZ_pos : 0 < ‖Z z‖ := norm_pos_iff.mpr (hZ_nz z hz)
    have hPsi_bd := switchingPsi_subharmonic_bounds hZ_pos hZ1
    have hdg_le := hgτ_deriv_norm τ hτ z hz
    -- Cauchy–Schwarz: `A_x B_x + A_y B_y ≤ √(A_x² + A_y²) * √(B_x² + B_y²) = A * ‖g'‖ * ((1 + ‖Z‖)/‖Z‖) * ‖Z'‖`!
    have hcs : partialX (fun w => Real.exp ((gτ τ w).re)) z * partialX (fun w => switchingPsi ‖Z w‖) z +
        partialY (fun w => Real.exp ((gτ τ w).re)) z * partialY (fun w => switchingPsi ‖Z w‖) z ≤
        Real.exp ((gτ τ z).re) * (‖deriv Z z‖ / 5) * (((1 + ‖Z z‖) / ‖Z z‖) * ‖deriv Z z‖) := by
      set ax := partialX (fun w => Real.exp ((gτ τ w).re)) z
      set ay := partialY (fun w => Real.exp ((gτ τ w).re)) z
      set bx := partialX (fun w => switchingPsi ‖Z w‖) z
      set by_ := partialY (fun w => switchingPsi ‖Z w‖) z
      have hA2 : ax ^ 2 + ay ^ 2 = (Real.exp ((gτ τ z).re) * ‖deriv (gτ τ) z‖) ^ 2 := by
        rw [hAx, hAy]
        have hnsq : (deriv (gτ τ) z).re ^ 2 + (deriv (gτ τ) z).im ^ 2 = ‖deriv (gτ τ) z‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        linear_combination Real.exp ((gτ τ z).re) ^ 2 * hnsq
      have hB2 : bx ^ 2 + by_ ^ 2 = (((1 + ‖Z z‖) / ‖Z z‖) * ‖deriv Z z‖) ^ 2 := by
        dsimp [bx, by_]; change gradSqReal (fun w => switchingPsi ‖Z w‖) z = _
        rw [hBgrad]; ring
      have hsq : (ax * bx + ay * by_) ^ 2 ≤ (ax ^ 2 + ay ^ 2) * (bx ^ 2 + by_ ^ 2) := by
        nlinarith [sq_nonneg (ax * by_ - ay * bx)]
      rw [hA2, hB2, ← mul_pow] at hsq
      have hle1 : ax * bx + ay * by_ ≤
          Real.exp ((gτ τ z).re) * ‖deriv (gτ τ) z‖ * (((1 + ‖Z z‖) / ‖Z z‖) * ‖deriv Z z‖) := by
        have hrhs_nn : 0 ≤ Real.exp ((gτ τ z).re) * ‖deriv (gτ τ) z‖ * (((1 + ‖Z z‖) / ‖Z z‖) * ‖deriv Z z‖) := by positivity
        nlinarith [sq_nonneg (ax * bx + ay * by_ -
          Real.exp ((gτ τ z).re) * ‖deriv (gτ τ) z‖ * (((1 + ‖Z z‖) / ‖Z z‖) * ‖deriv Z z‖))]
      exact hle1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hdg_le hA_pos.le) (by positivity))
    have hdg2 : ‖deriv (gτ τ) z‖ ^ 2 ≤ ‖deriv Z z‖ ^ 2 / 25 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) hdg_le 2; linarith
    rw [hAlap, hBlap]
    have hcomb : Real.exp ((gτ τ z).re) * ‖deriv (gτ τ) z‖ ^ 2 * switchingPsi ‖Z z‖ +
        2 * (partialX (fun w => Real.exp ((gτ τ w).re)) z * partialX (fun w => switchingPsi ‖Z w‖) z +
             partialY (fun w => Real.exp ((gτ τ w).re)) z * partialY (fun w => switchingPsi ‖Z w‖) z) +
        Real.exp ((gτ τ z).re) * -(‖deriv Z z‖ ^ 2 / ‖Z z‖) ≤
        (Real.exp ((gτ τ z).re) * ‖deriv Z z‖ ^ 2 / ‖Z z‖) *
          (-1 + 2 * (1 + ‖Z z‖) / 5 + ‖Z z‖ * switchingPsi ‖Z z‖ / 25) := by
      have ht1 : Real.exp ((gτ τ z).re) * ‖deriv (gτ τ) z‖ ^ 2 * switchingPsi ‖Z z‖ ≤
          Real.exp ((gτ τ z).re) * (‖deriv Z z‖ ^ 2 / 25) * switchingPsi ‖Z z‖ := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdg2 hA_pos.le) hPsi_bd.1
      have hrew : (Real.exp ((gτ τ z).re) * ‖deriv Z z‖ ^ 2 / ‖Z z‖) *
            (-1 + 2 * (1 + ‖Z z‖) / 5 + ‖Z z‖ * switchingPsi ‖Z z‖ / 25) =
          Real.exp ((gτ τ z).re) * (‖deriv Z z‖ ^ 2 / 25) * switchingPsi ‖Z z‖ +
          2 * (Real.exp ((gτ τ z).re) * (‖deriv Z z‖ / 5) * (((1 + ‖Z z‖) / ‖Z z‖) * ‖deriv Z z‖)) +
          Real.exp ((gτ τ z).re) * -(‖deriv Z z‖ ^ 2 / ‖Z z‖) := by
        field_simp [hZ_pos.ne']; ring
      linarith
    exact hcomb.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hPsi_bd.2.2)
  -- Express `Fraw` as `-log ‖Z‖ - (1/32) * (T₁ + T₂ + T₃ + T₄)`!
  have hFraw_decomp : ∀ z, Fraw z = -Real.log ‖Z z‖ +
      ((-1 / 32 : ℝ) * (Real.exp ((gτ 1 z).re) * switchingPsi ‖Z z‖) +
       (-1 / 32 : ℝ) * (Real.exp ((gτ (-1) z).re) * switchingPsi ‖Z z‖) +
       (-1 / 32 : ℝ) * (Real.exp ((gτ (-Complex.I) z).re) * switchingPsi ‖Z z‖) +
       (-1 / 32 : ℝ) * (Real.exp ((gτ Complex.I z).re) * switchingPsi ‖Z z‖)) := fun z => by
    have h1 : (gτ 1 z).re = (X z - v).re / (5 * M) := by dsimp [gτ]; rw [Complex.div_ofReal_re]; simp
    have h2 : (gτ (-1) z).re = -(X z - v).re / (5 * M) := by dsimp [gτ]; rw [Complex.div_ofReal_re]; simp
    have h3 : (gτ (-Complex.I) z).re = (X z - v).im / (5 * M) := by dsimp [gτ]; rw [Complex.div_ofReal_re]; simp
    have h4 : (gτ Complex.I z).re = -(X z - v).im / (5 * M) := by dsimp [gτ]; rw [Complex.div_ofReal_re]; simp
    rw [h1, h2, h3, h4]
    change -Real.log ‖Z z‖ - switchingPsi ‖Z z‖ / 32 *
        (Real.exp ((X z - v).re / (5 * M)) + Real.exp (-(X z - v).re / (5 * M)) +
         Real.exp ((X z - v).im / (5 * M)) + Real.exp (-(X z - v).im / (5 * M))) = _
    ring
  have hFraw_cd : ContDiffOn ℝ 2 Fraw U₀ := by
    rw [show Fraw = fun z => -Real.log ‖Z z‖ +
        ((-1 / 32 : ℝ) * (Real.exp ((gτ 1 z).re) * switchingPsi ‖Z z‖) +
         (-1 / 32 : ℝ) * (Real.exp ((gτ (-1) z).re) * switchingPsi ‖Z z‖) +
         (-1 / 32 : ℝ) * (Real.exp ((gτ (-Complex.I) z).re) * switchingPsi ‖Z z‖) +
         (-1 / 32 : ℝ) * (Real.exp ((gτ Complex.I z).re) * switchingPsi ‖Z z‖)) from funext hFraw_decomp]
    exact hPsi_props.1.add
      ((((contDiffOn_const.mul (hterm_lap 1 (by simp)).1).add
        (contDiffOn_const.mul (hterm_lap (-1) (by simp)).1)).add
        (contDiffOn_const.mul (hterm_lap (-Complex.I) (by simp)).1)).add
        (contDiffOn_const.mul (hterm_lap Complex.I (by simp)).1))
  -- Assemble `IsSubharmonicPhase`!
  refine ⟨?_, hcont_N, ?_, ?_, ?_⟩
  · intro z _; dsimp [switchingPhaseN]; split_ifs <;> [exact le_max_right _ _; exact le_rfl]
  · -- `grad_bounded`: `closure {N > 0} ∩ closedBall 0 r ⊆ U₀` is compact, and `Fraw` is `C²` on `U₀`!
    intro r hr0 hrS₀
    let S : Set ℂ := closure {z ∈ Metric.ball (0 : ℂ) S₀ | 0 < switchingPhaseN P_poly v h M z} ∩
      Metric.closedBall (0 : ℂ) r
    have hS_comp : IsCompact S := (isCompact_closedBall 0 r).of_isClosed_subset
      (isClosed_closure.inter isClosed_closedBall) Set.inter_subset_right
    have hS_sub_U₀ : S ⊆ U₀ := by
      rintro z ⟨hzcl, hzcb⟩
      refine ⟨closedBall_subset_ball hrS₀ hzcb, fun hQz => ?_⟩
      obtain ⟨u, hu_0, hu_pos⟩ := Filter.frequently_iff.mp
        (mem_closure_iff_frequently.mp hzcl) (hzero_near_crit z (closedBall_subset_ball hrS₀ hzcb) hQz)
      have hu_0' : switchingPhaseN P_poly v h M u = 0 := hu_0
      linarith [hu_pos.2]
    by_cases hSne : S.Nonempty
    · have hgrad_cont : ContinuousOn (fun z => gradSqReal Fraw z) U₀ := by
        have hf_cont : ContinuousOn (fderiv ℝ Fraw) U₀ :=
          hFraw_cd.continuousOn_fderiv_of_isOpen hU₀_open (by norm_num)
        exact ((hf_cont.clm_apply continuousOn_const).pow 2).add ((hf_cont.clm_apply continuousOn_const).pow 2)
      obtain ⟨zM, _, hzM⟩ := hS_comp.exists_isMaxOn hSne (hgrad_cont.mono hS_sub_U₀)
      refine ⟨Real.sqrt (gradSqReal Fraw zM), Real.sqrt_nonneg _, fun z hzcb hzpos => ?_⟩
      have hzS : z ∈ S := ⟨subset_closure ⟨closedBall_subset_ball hrS₀ hzcb, hzpos⟩, hzcb⟩
      have hzU₀ : z ∈ U₀ := hS_sub_U₀ hzS
      have hZlt1 : ‖Z z‖ < 1 := by
        by_contra hge; dsimp [switchingPhaseN] at hzpos; rw [if_neg hge] at hzpos; exact lt_irrefl 0 hzpos
      have hFpos : 0 < Fraw z := by
        rw [hFraw_eq z hZlt1] at hzpos; exact (lt_max_iff.mp hzpos).resolve_right (lt_irrefl 0)
      have hev_eq : switchingPhaseN P_poly v h M =ᶠ[𝓝 z] Fraw := by
        have hZev := ((continuous_norm.continuousAt.comp
          (hZ_diff.continuousOn.continuousAt (hU₀_open.mem_nhds hzU₀))).tendsto.eventually (Iio_mem_nhds hZlt1))
        have hFev := ((hFraw_cd.continuousOn.continuousAt (hU₀_open.mem_nhds hzU₀)).tendsto.eventually (Ioi_mem_nhds hFpos))
        filter_upwards [hZev, hFev] with y hyZ hyF
        rw [hFraw_eq y hyZ, max_eq_left hyF.le]
      have hgeq : gradSqReal (switchingPhaseN P_poly v h M) z = gradSqReal Fraw z := by
        unfold gradSqReal partialX partialY; rw [hev_eq.fderiv_eq]
      rw [hgeq, Real.sq_sqrt (gradSqReal_nonneg Fraw zM)]
      exact hzM hzS
    · refine ⟨0, le_rfl, fun z hzcb hzpos => ?_⟩
      exfalso; exact hSne ⟨z, subset_closure ⟨closedBall_subset_ball hrS₀ hzcb, hzpos⟩, hzcb⟩
  · -- `contDiffOn_pos`
    intro z ⟨hzB, hzpos⟩
    have hZlt1 : ‖Z z‖ < 1 := by
      by_contra hge; dsimp [switchingPhaseN] at hzpos; rw [if_neg hge] at hzpos; exact lt_irrefl 0 hzpos
    have hzU₀ : z ∈ U₀ := ⟨hzB, fun hQz => by
      have h0 := (hzero_near_crit z hzB hQz).self_of_nhds; linarith⟩
    have hFpos : 0 < Fraw z := by
      rw [hFraw_eq z hZlt1] at hzpos; exact (lt_max_iff.mp hzpos).resolve_right (lt_irrefl 0)
    have hev_eq : switchingPhaseN P_poly v h M =ᶠ[𝓝 z] Fraw := by
      have hZev := ((continuous_norm.continuousAt.comp
        (hZ_diff.continuousOn.continuousAt (hU₀_open.mem_nhds hzU₀))).tendsto.eventually (Iio_mem_nhds hZlt1))
      have hFev := ((hFraw_cd.continuousOn.continuousAt (hU₀_open.mem_nhds hzU₀)).tendsto.eventually (Ioi_mem_nhds hFpos))
      filter_upwards [hZev, hFev] with y hyZ hyF
      rw [hFraw_eq y hyZ, max_eq_left hyF.le]
    exact ((hFraw_cd.contDiffAt (hU₀_open.mem_nhds hzU₀)).congr_of_eventuallyEq hev_eq).contDiffWithinAt
  · -- `laplacian_nonneg_pos`: linearity of `laplacianReal` on `Fraw` + `hterm_lap`!
    intro z hzB hzpos
    have hZlt1 : ‖Z z‖ < 1 := by
      by_contra hge; dsimp [switchingPhaseN] at hzpos; rw [if_neg hge] at hzpos; exact lt_irrefl 0 hzpos
    have hzU₀ : z ∈ U₀ := ⟨hzB, fun hQz => by
      have h0 := (hzero_near_crit z hzB hQz).self_of_nhds; linarith⟩
    have hFpos : 0 < Fraw z := by
      rw [hFraw_eq z hZlt1] at hzpos; exact (lt_max_iff.mp hzpos).resolve_right (lt_irrefl 0)
    have hev_eq : switchingPhaseN P_poly v h M =ᶠ[𝓝 z] Fraw := by
      have hZev := ((continuous_norm.continuousAt.comp
        (hZ_diff.continuousOn.continuousAt (hU₀_open.mem_nhds hzU₀))).tendsto.eventually (Iio_mem_nhds hZlt1))
      have hFev := ((hFraw_cd.continuousOn.continuousAt (hU₀_open.mem_nhds hzU₀)).tendsto.eventually (Ioi_mem_nhds hFpos))
      filter_upwards [hZev, hFev] with y hyZ hyF
      rw [hFraw_eq y hyZ, max_eq_left hyF.le]
    have hlap_eq : laplacianReal (switchingPhaseN P_poly v h M) z = laplacianReal Fraw z := by
      unfold laplacianReal partialX partialY
      have hx : (fun w => fderiv ℝ (switchingPhaseN P_poly v h M) w 1) =ᶠ[𝓝 z] fun w => fderiv ℝ Fraw w 1 :=
        (hev_eq.eventuallyEq_nhds).mono fun w hw => by dsimp only; rw [hw.fderiv_eq]
      have hy : (fun w => fderiv ℝ (switchingPhaseN P_poly v h M) w Complex.I) =ᶠ[𝓝 z] fun w => fderiv ℝ Fraw w Complex.I :=
        (hev_eq.eventuallyEq_nhds).mono fun w hw => by dsimp only; rw [hw.fderiv_eq]
      rw [hx.fderiv_eq, hy.fderiv_eq]
    rw [hlap_eq]
    -- Linearity of `laplacianReal` on `C²` functions at `z ∈ U₀`:
    have hlap_add : ∀ {f₁ f₂ : ℂ → ℝ}, ContDiffOn ℝ 2 f₁ U₀ → ContDiffOn ℝ 2 f₂ U₀ →
        laplacianReal (fun w => f₁ w + f₂ w) z = laplacianReal f₁ z + laplacianReal f₂ z := fun {f₁ f₂} hf₁ hf₂ => by
      have hx : partialX (fun w => f₁ w + f₂ w) =ᶠ[𝓝 z] fun w => partialX f₁ w + partialX f₂ w :=
        Filter.eventually_of_mem (hU₀_open.mem_nhds hzU₀) fun w hw => by
          have d1 := ((hf₁.contDiffAt (hU₀_open.mem_nhds hw)).differentiableAt (by norm_num)).hasFDerivAt
          have d2 := ((hf₂.contDiffAt (hU₀_open.mem_nhds hw)).differentiableAt (by norm_num)).hasFDerivAt
          unfold partialX; change fderiv ℝ (f₁ + f₂) w 1 = _; rw [(d1.add d2).fderiv]; rfl
      have hy : partialY (fun w => f₁ w + f₂ w) =ᶠ[𝓝 z] fun w => partialY f₁ w + partialY f₂ w :=
        Filter.eventually_of_mem (hU₀_open.mem_nhds hzU₀) fun w hw => by
          have d1 := ((hf₁.contDiffAt (hU₀_open.mem_nhds hw)).differentiableAt (by norm_num)).hasFDerivAt
          have d2 := ((hf₂.contDiffAt (hU₀_open.mem_nhds hw)).differentiableAt (by norm_num)).hasFDerivAt
          unfold partialY; change fderiv ℝ (f₁ + f₂) w Complex.I = _; rw [(d1.add d2).fderiv]; rfl
      have d1x : HasFDerivAt (partialX f₁) _ z :=
        ((((hf₁.contDiffAt (hU₀_open.mem_nhds hzU₀)).fderiv_right (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := (1 : ℂ)))).differentiableAt one_ne_zero).hasFDerivAt
      have d2x : HasFDerivAt (partialX f₂) _ z :=
        ((((hf₂.contDiffAt (hU₀_open.mem_nhds hzU₀)).fderiv_right (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := (1 : ℂ)))).differentiableAt one_ne_zero).hasFDerivAt
      have d1y : HasFDerivAt (partialY f₁) _ z :=
        ((((hf₁.contDiffAt (hU₀_open.mem_nhds hzU₀)).fderiv_right (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := Complex.I))).differentiableAt one_ne_zero).hasFDerivAt
      have d2y : HasFDerivAt (partialY f₂) _ z :=
        ((((hf₂.contDiffAt (hU₀_open.mem_nhds hzU₀)).fderiv_right (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := Complex.I))).differentiableAt one_ne_zero).hasFDerivAt
      have dx : HasFDerivAt (fun w => partialX f₁ w + partialX f₂ w) _ z := d1x.add d2x
      have dy : HasFDerivAt (fun w => partialY f₁ w + partialY f₂ w) _ z := d1y.add d2y
      change fderiv ℝ (partialX (fun w => f₁ w + f₂ w)) z 1 +
          fderiv ℝ (partialY (fun w => f₁ w + f₂ w)) z Complex.I = _
      rw [hx.fderiv_eq, hy.fderiv_eq, dx.fderiv, dy.fderiv]
      simp only [ContinuousLinearMap.add_apply]; unfold laplacianReal partialX partialY; ring
    have hlap_smul : ∀ (c : ℝ) {f₁ : ℂ → ℝ}, ContDiffOn ℝ 2 f₁ U₀ →
        laplacianReal (fun w => c * f₁ w) z = c * laplacianReal f₁ z := fun c {f₁} hf₁ => by
      have hx : partialX (fun w => c * f₁ w) =ᶠ[𝓝 z] fun w => c * partialX f₁ w :=
        Filter.eventually_of_mem (hU₀_open.mem_nhds hzU₀) fun w hw => by
          have d1 := ((hf₁.contDiffAt (hU₀_open.mem_nhds hw)).differentiableAt (by norm_num)).hasFDerivAt
          unfold partialX; rw [(d1.const_mul c).fderiv]; rfl
      have hy : partialY (fun w => c * f₁ w) =ᶠ[𝓝 z] fun w => c * partialY f₁ w :=
        Filter.eventually_of_mem (hU₀_open.mem_nhds hzU₀) fun w hw => by
          have d1 := ((hf₁.contDiffAt (hU₀_open.mem_nhds hw)).differentiableAt (by norm_num)).hasFDerivAt
          unfold partialY; rw [(d1.const_mul c).fderiv]; rfl
      have d1x : HasFDerivAt (partialX f₁) _ z :=
        ((((hf₁.contDiffAt (hU₀_open.mem_nhds hzU₀)).fderiv_right (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := (1 : ℂ)))).differentiableAt one_ne_zero).hasFDerivAt
      have d1y : HasFDerivAt (partialY f₁) _ z :=
        ((((hf₁.contDiffAt (hU₀_open.mem_nhds hzU₀)).fderiv_right (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := Complex.I))).differentiableAt one_ne_zero).hasFDerivAt
      have dx : HasFDerivAt (fun w => c * partialX f₁ w) _ z := d1x.const_mul c
      have dy : HasFDerivAt (fun w => c * partialY f₁ w) _ z := d1y.const_mul c
      change fderiv ℝ (partialX (fun w => c * f₁ w)) z 1 +
          fderiv ℝ (partialY (fun w => c * f₁ w)) z Complex.I = _
      rw [hx.fderiv_eq, hy.fderiv_eq, dx.fderiv, dy.fderiv]
      simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]; unfold laplacianReal partialX partialY; ring
    have hT1 := hterm_lap 1 (by simp)
    have hT2 := hterm_lap (-1) (by simp)
    have hT3 := hterm_lap (-Complex.I) (by simp)
    have hT4 := hterm_lap Complex.I (by simp)
    rw [show Fraw = fun w => -Real.log ‖Z w‖ +
        ((-1 / 32 : ℝ) * (Real.exp ((gτ 1 w).re) * switchingPsi ‖Z w‖) +
         (-1 / 32 : ℝ) * (Real.exp ((gτ (-1) w).re) * switchingPsi ‖Z w‖) +
         (-1 / 32 : ℝ) * (Real.exp ((gτ (-Complex.I) w).re) * switchingPsi ‖Z w‖) +
         (-1 / 32 : ℝ) * (Real.exp ((gτ Complex.I w).re) * switchingPsi ‖Z w‖)) from funext hFraw_decomp,
      hlap_add hPsi_props.1 ((((contDiffOn_const.mul hT1.1).add (contDiffOn_const.mul hT2.1)).add
        (contDiffOn_const.mul hT3.1)).add (contDiffOn_const.mul hT4.1)),
      hlap_add (((contDiffOn_const.mul hT1.1).add (contDiffOn_const.mul hT2.1)).add (contDiffOn_const.mul hT3.1))
        (contDiffOn_const.mul hT4.1),
      hlap_add ((contDiffOn_const.mul hT1.1).add (contDiffOn_const.mul hT2.1)) (contDiffOn_const.mul hT3.1),
      hlap_add (contDiffOn_const.mul hT1.1) (contDiffOn_const.mul hT2.1),
      hlap_smul _ hT1.1, hlap_smul _ hT2.1, hlap_smul _ hT3.1, hlap_smul _ hT4.1,
      (hPsi_props.2.2 z hzU₀).1]
    linarith [hT1.2 z hzU₀ hZlt1.le, hT2.2 z hzU₀ hZlt1.le, hT3.2 z hzU₀ hZlt1.le, hT4.2 z hzU₀ hZlt1.le]

/-! ### Part 3: Area-`L²` & Dirichlet-Energy Upper Bounds (`O(d R)`) from Square-Root Counting -/

/-- **Dyadic Sum of `log(1 + 2 R / ‖c‖)` over ALL Critical Copies (Proposition 4.3, line 610):**
    If `# {c ∈ S : ‖c‖ ≤ s} ≤ C √(d s)` for all `s > 0`, and `∀ c ∈ S, 0 < ‖c‖`, then
    `∑_{c ∈ S} log(1 + 2 R / ‖c‖) ≤ 40 * C * √(d R)`! -/
theorem sum_log_one_add_le_sqrt
    (S : Multiset ℂ) {d : ℕ} {C R : ℝ} (hC : 0 ≤ C) (hR : 0 < R)
    (hpos : ∀ c ∈ S, 0 < ‖c‖)
    (hcount : ∀ s : ℝ, 0 < s → ((S.filter (fun c => ‖c‖ ≤ s)).card : ℝ) ≤ C * Real.sqrt ((d : ℝ) * s)) :
    (S.map (fun c => Real.log (1 + 2 * R / ‖c‖))).sum ≤ 40 * C * Real.sqrt ((d : ℝ) * R) := by
  -- Split `S` into `‖c‖ > 2 R` (where `log(1 + 2 R / ‖c‖) ≤ 2 R / ‖c‖`, bounded by `10 C √(d R)`)
  -- and `‖c‖ ≤ 2 R` (dyadic inward shells `2 R / 2^(k+1) < ‖c‖ ≤ 2 R / 2^k`)!
  have hsplit : (S.map (fun c => Real.log (1 + 2 * R / ‖c‖))).sum =
      ((S.filter (fun c => 2 * R < ‖c‖)).map (fun c => Real.log (1 + 2 * R / ‖c‖))).sum +
      ((S.filter (fun c => ¬ (2 * R < ‖c‖))).map (fun c => Real.log (1 + 2 * R / ‖c‖))).sum := by
    have h1 := Multiset.filter_add_not (fun c : ℂ => 2 * R < ‖c‖) S
    conv_lhs => rw [← h1, Multiset.map_add, Multiset.sum_add]
  -- Tail part `‖c‖ > 2 R`: `log(1 + x) ≤ x` + `dyadic_tail_reciprocal_sum_le_sqrt`!
  have htail : ((S.filter (fun c => 2 * R < ‖c‖)).map (fun c => Real.log (1 + 2 * R / ‖c‖))).sum ≤
      10 * C * Real.sqrt ((d : ℝ) * R) := by
    have h1 : ((S.filter (fun c => 2 * R < ‖c‖)).map (fun c => Real.log (1 + 2 * R / ‖c‖))).sum ≤
        ((S.filter (fun c => 2 * R < ‖c‖)).map (fun c => 2 * R / ‖c‖)).sum :=
      Multiset.sum_map_le_sum_map _ _ (fun c _ => by
        have hx : 0 ≤ 2 * R / ‖c‖ := by positivity
        linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + 2 * R / ‖c‖ by linarith)])
    exact h1.trans (dyadic_tail_reciprocal_sum_le_sqrt S hC hR hcount)
  -- Inner part `0 < ‖c‖ ≤ 2 R`: pick `K : ℕ` so every `c ∈ S` has `2 R / 2^K < ‖c‖`!
  have hexK : ∃ K : ℕ, ∀ c ∈ S, 2 * R / (2 : ℝ) ^ K < ‖c‖ := by
    by_cases hS : S = 0
    · exact ⟨0, fun c hc => by simp [hS] at hc⟩
    · have hne : S.toFinset.Nonempty := Multiset.toFinset_nonempty.mpr hS
      obtain ⟨cm, hcm_mem, hcm⟩ := Finset.exists_min_image S.toFinset norm hne
      have hcm_pos : 0 < ‖cm‖ := hpos cm (Multiset.mem_toFinset.mp hcm_mem)
      obtain ⟨K, hK⟩ := exists_nat_gt (2 * R / ‖cm‖)
      refine ⟨K, fun c hc => ?_⟩
      have h1 : ‖cm‖ ≤ ‖c‖ := hcm c (Multiset.mem_toFinset.mpr hc)
      have hpow : (K : ℝ) < (2 : ℝ) ^ K := by exact_mod_cast Nat.lt_two_pow_self
      rw [div_lt_iff₀ (by positivity)]
      have h2 : 2 * R < (K : ℝ) * ‖cm‖ := (div_lt_iff₀ hcm_pos).mp hK
      nlinarith
  rcases hexK with ⟨K, hK⟩
  let Sin : Multiset ℂ := S.filter (fun c => ¬ (2 * R < ‖c‖))
  let shell : ℕ → Multiset ℂ := fun k =>
    S.filter (fun c => 2 * R / (2 : ℝ) ^ (k + 1) < ‖c‖ ∧ ‖c‖ ≤ 2 * R / (2 : ℝ) ^ k)
  -- Every `c ∈ Sin` lies in some `shell k` (`k < K`)!
  have hsum_in_le : (Sin.map (fun c => Real.log (1 + 2 * R / ‖c‖))).sum ≤
      ∑ k ∈ Finset.range K, ((shell k).map (fun c => Real.log (1 + 2 * R / ‖c‖))).sum := by
    have hind : ∀ M : Multiset ℂ, (∀ c ∈ M, 2 * R / (2 : ℝ) ^ K < ‖c‖) →
        ((M.filter (fun c => ¬ (2 * R < ‖c‖))).map (fun c => Real.log (1 + 2 * R / ‖c‖))).sum ≤
        ∑ k ∈ Finset.range K,
          ((M.filter (fun c => 2 * R / (2 : ℝ) ^ (k + 1) < ‖c‖ ∧ ‖c‖ ≤ 2 * R / (2 : ℝ) ^ k)).map
            (fun c => Real.log (1 + 2 * R / ‖c‖))).sum := by
      intro M
      induction M using Multiset.induction_on with
      | empty => intro _; simp
      | @cons a M ih =>
        intro hbd
        have hih := ih (fun c hc => hbd c (Multiset.mem_cons_of_mem hc))
        have ha_bd := hbd a (Multiset.mem_cons_self a M)
        by_cases ha_in : ¬ (2 * R < ‖a‖)
        · have ha_le : ‖a‖ ≤ 2 * R := not_lt.mp ha_in
          have hKpos : 0 < K := by
            by_contra hK0; have : K = 0 := by omega
            subst this; simp at ha_bd; linarith
          have hexm : ∃ m : ℕ, 2 * R / (2 : ℝ) ^ (m + 1) < ‖a‖ := ⟨K - 1, by
            have : K - 1 + 1 = K := by omega
            rw [this]; exact ha_bd⟩
          let k₀ := Nat.find hexm
          have hk₀_gt : 2 * R / (2 : ℝ) ^ (k₀ + 1) < ‖a‖ := Nat.find_spec hexm
          have hk₀_ltK : k₀ < K := by
            have h1 : k₀ ≤ K - 1 := Nat.find_min' hexm (by
              have : K - 1 + 1 = K := by omega
              rw [this]; exact ha_bd)
            omega
          have hk₀_le : ‖a‖ ≤ 2 * R / (2 : ℝ) ^ k₀ := by
            cases hk₀ : k₀ with
            | zero => simpa using ha_le
            | succ m' =>
              have hnot := Nat.find_min hexm (show m' < Nat.find hexm by omega)
              push_neg at hnot; exact hnot
          have hlog_nn : 0 ≤ Real.log (1 + 2 * R / ‖a‖) := Real.log_nonneg (by linarith [show (0 : ℝ) ≤ 2 * R / ‖a‖ by positivity])
          have hterm : ∀ k ∈ Finset.range K,
              (((a ::ₘ M).filter (fun c => 2 * R / (2 : ℝ) ^ (k + 1) < ‖c‖ ∧ ‖c‖ ≤ 2 * R / (2 : ℝ) ^ k)).map
                (fun c => Real.log (1 + 2 * R / ‖c‖))).sum =
              (if 2 * R / (2 : ℝ) ^ (k + 1) < ‖a‖ ∧ ‖a‖ ≤ 2 * R / (2 : ℝ) ^ k then Real.log (1 + 2 * R / ‖a‖) else 0) +
              ((M.filter (fun c => 2 * R / (2 : ℝ) ^ (k + 1) < ‖c‖ ∧ ‖c‖ ≤ 2 * R / (2 : ℝ) ^ k)).map
                (fun c => Real.log (1 + 2 * R / ‖c‖))).sum := fun k _ => by
            split_ifs with h
            · rw [Multiset.filter_cons_of_pos (p := fun c : ℂ => 2 * R / (2 : ℝ) ^ (k + 1) < ‖c‖ ∧ ‖c‖ ≤ 2 * R / (2 : ℝ) ^ k) M h, Multiset.map_cons, Multiset.sum_cons]
            · rw [Multiset.filter_cons_of_neg (p := fun c : ℂ => 2 * R / (2 : ℝ) ^ (k + 1) < ‖c‖ ∧ ‖c‖ ≤ 2 * R / (2 : ℝ) ^ k) M h, zero_add]
          rw [Multiset.filter_cons_of_pos (p := fun c : ℂ => ¬2 * R < ‖c‖) M ha_in, Multiset.map_cons, Multiset.sum_cons,
            Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
          have hsingle : Real.log (1 + 2 * R / ‖a‖) ≤ ∑ k ∈ Finset.range K,
              if 2 * R / (2 : ℝ) ^ (k + 1) < ‖a‖ ∧ ‖a‖ ≤ 2 * R / (2 : ℝ) ^ k then Real.log (1 + 2 * R / ‖a‖) else 0 := by
            have h1 := Finset.single_le_sum
              (f := fun k => if 2 * R / (2 : ℝ) ^ (k + 1) < ‖a‖ ∧ ‖a‖ ≤ 2 * R / (2 : ℝ) ^ k then Real.log (1 + 2 * R / ‖a‖) else 0)
              (fun k _ => by split_ifs <;> [exact hlog_nn; exact le_rfl]) (Finset.mem_range.mpr hk₀_ltK)
            simpa [hk₀_gt, hk₀_le] using h1
          linarith
        · rw [Multiset.filter_cons_of_neg (p := fun c : ℂ => ¬2 * R < ‖c‖) M ha_in]
          refine hih.trans (Finset.sum_le_sum fun k _ => ?_)
          by_cases h : 2 * R / (2 : ℝ) ^ (k + 1) < ‖a‖ ∧ ‖a‖ ≤ 2 * R / (2 : ℝ) ^ k
          · rw [Multiset.filter_cons_of_pos (p := fun c : ℂ => 2 * R / (2 : ℝ) ^ (k + 1) < ‖c‖ ∧ ‖c‖ ≤ 2 * R / (2 : ℝ) ^ k) M h, Multiset.map_cons, Multiset.sum_cons]
            linarith [Real.log_nonneg (show 1 ≤ 1 + 2 * R / ‖a‖ by linarith [show (0 : ℝ) ≤ 2 * R / ‖a‖ by positivity])]
          · rw [Multiset.filter_cons_of_neg (p := fun c : ℂ => 2 * R / (2 : ℝ) ^ (k + 1) < ‖c‖ ∧ ‖c‖ ≤ 2 * R / (2 : ℝ) ^ k) M h]
    exact hind S hK
  -- On `shell k`: `log(1 + 2 R / ‖c‖) ≤ log(2^(k+2)) ≤ (k + 2)` and `(shell k).card ≤ C √(2 d R) * (1/√2)^k`!
  -- And `∑_{k < K} (k + 2) * (1 / √2)^k ≤ 21` (since `r = 1/√2 ≤ 4/5`, `∑ (k+2) r^k ≤ 1/(1-r)² + 1/(1-r)` — wait:
  -- even sharper: `r = 1/√2 < 3/4` (`(3/4)² = 9/16 > 1/2`), so `∑ (k+2) (3/4)^k ≤ 1/(1/4)² + 1/(1/4) = 16 + 4 = 20`,
  -- times `√2 < 3/2` gives `20 * 3/2 = 30`, plus `10` from tail = `40`!)!
  have hshell_le : ∀ k : ℕ, ((shell k).map (fun c => Real.log (1 + 2 * R / ‖c‖))).sum ≤
      (3 / 2 : ℝ) * C * Real.sqrt ((d : ℝ) * R) * (((k : ℝ) + 2) * (3 / 4 : ℝ) ^ k) := by
    intro k
    have hitem : ∀ c ∈ shell k, Real.log (1 + 2 * R / ‖c‖) ≤ (k : ℝ) + 2 := fun c hc => by
      have hgt : 2 * R / (2 : ℝ) ^ (k + 1) < ‖c‖ := (Multiset.mem_filter.mp hc).2.1
      have hc_pos : 0 < ‖c‖ := lt_trans (by positivity) hgt
      have hdiv : 2 * R / ‖c‖ < (2 : ℝ) ^ (k + 1) := by
        rw [div_lt_iff₀ hc_pos]; have := (div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (k + 1))).mp hgt; linarith
      have hle2 : 1 + 2 * R / ‖c‖ ≤ (2 : ℝ) ^ (k + 2) := by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
        rw [pow_succ]; linarith
      have hlog : Real.log (1 + 2 * R / ‖c‖) ≤ ((k + 2 : ℕ) : ℝ) * Real.log 2 := by
        calc Real.log (1 + 2 * R / ‖c‖) ≤ Real.log ((2 : ℝ) ^ (k + 2)) :=
              Real.log_le_log (by positivity) hle2
          _ = ((k + 2 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (k + 2)
      have hlog2 : Real.log 2 ≤ 1 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]; linarith [Real.add_one_le_exp (1 : ℝ)]
      have hk2_nn : (0 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
      have := mul_le_mul_of_nonneg_left hlog2 hk2_nn
      push_cast at hlog this; linarith
    have hsum_card : ((shell k).map (fun c => Real.log (1 + 2 * R / ‖c‖))).sum ≤
        ((shell k).card : ℝ) * ((k : ℝ) + 2) := by
      have h1 := Multiset.sum_map_le_sum_map _ _ hitem
      simp only [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul] at h1
      exact h1
    have hcard_le : ((shell k).card : ℝ) ≤ C * Real.sqrt ((d : ℝ) * (2 * R / (2 : ℝ) ^ k)) := by
      have hsub : shell k ≤ S.filter (fun c => ‖c‖ ≤ 2 * R / (2 : ℝ) ^ k) := by
        rw [Multiset.le_iff_count]; intro c; simp only [shell, Multiset.count_filter]
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd h1.2 h2
        · exact Nat.zero_le _
        · exact le_rfl
      exact (show ((shell k).card : ℝ) ≤ ((S.filter (fun c => ‖c‖ ≤ 2 * R / (2 : ℝ) ^ k)).card : ℝ) by
        exact_mod_cast Multiset.card_le_card hsub).trans (hcount _ (by positivity))
    have hsqrt_le : Real.sqrt ((d : ℝ) * (2 * R / (2 : ℝ) ^ k)) ≤
        (3 / 2 : ℝ) * Real.sqrt ((d : ℝ) * R) * (3 / 4 : ℝ) ^ k := by
      have hrew : (d : ℝ) * (2 * R / (2 : ℝ) ^ k) = 2 * ((d : ℝ) * R) * (1 / (2 : ℝ)) ^ k := by
        rw [one_div, inv_pow]; ring
      have hsqk : Real.sqrt ((1 / (2 : ℝ)) ^ k) = Real.sqrt (1 / (2 : ℝ)) ^ k := by
        calc Real.sqrt ((1 / (2 : ℝ)) ^ k)
            = Real.sqrt ((Real.sqrt (1 / (2 : ℝ)) ^ 2) ^ k) := by rw [Real.sq_sqrt (by norm_num)]
          _ = Real.sqrt ((Real.sqrt (1 / (2 : ℝ)) ^ k) ^ 2) := by rw [← pow_mul, mul_comm, pow_mul]
          _ = Real.sqrt (1 / (2 : ℝ)) ^ k := Real.sqrt_sq (by positivity)
      rw [hrew, Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num), hsqk]
      have hrt2 : Real.sqrt 2 ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have hrt_half : Real.sqrt (1 / 2 : ℝ) ≤ 3 / 4 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have hpow_le : Real.sqrt (1 / 2 : ℝ) ^ k ≤ (3 / 4 : ℝ) ^ k := pow_le_pow_left₀ (Real.sqrt_nonneg _) hrt_half k
      exact mul_le_mul (mul_le_mul_of_nonneg_right hrt2 (Real.sqrt_nonneg _)) hpow_le (by positivity) (by positivity)
    calc ((shell k).map (fun c => Real.log (1 + 2 * R / ‖c‖))).sum
        ≤ ((shell k).card : ℝ) * ((k : ℝ) + 2) := hsum_card
      _ ≤ (C * Real.sqrt ((d : ℝ) * (2 * R / (2 : ℝ) ^ k))) * ((k : ℝ) + 2) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ ≤ (C * ((3 / 2 : ℝ) * Real.sqrt ((d : ℝ) * R) * (3 / 4 : ℝ) ^ k)) * ((k : ℝ) + 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_le hC) (by positivity)
      _ = (3 / 2 : ℝ) * C * Real.sqrt ((d : ℝ) * R) * (((k : ℝ) + 2) * (3 / 4 : ℝ) ^ k) := by ring
  -- Finite algebraic identity: `∑_{k < K} (k + 2) * (3/4)^k ≤ 20` (by induction on `K` using `S_K = 20 - (4 K + 20) (3/4)^K`)!
  have hseries : ∑ k ∈ Finset.range K, ((k : ℝ) + 2) * (3 / 4 : ℝ) ^ k ≤ 20 := by
    have hexact : ∀ n : ℕ, ∑ k ∈ Finset.range n, ((k : ℝ) + 2) * (3 / 4 : ℝ) ^ k =
        20 - (4 * (n : ℝ) + 20) * (3 / 4 : ℝ) ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih, pow_succ]; push_cast; ring
    rw [hexact K]
    linarith [show (0 : ℝ) ≤ (4 * (K : ℝ) + 20) * (3 / 4 : ℝ) ^ K by positivity]
  have hinner : (Sin.map (fun c => Real.log (1 + 2 * R / ‖c‖))).sum ≤ 30 * C * Real.sqrt ((d : ℝ) * R) := by
    calc (Sin.map (fun c => Real.log (1 + 2 * R / ‖c‖))).sum
        ≤ ∑ k ∈ Finset.range K, ((shell k).map (fun c => Real.log (1 + 2 * R / ‖c‖))).sum := hsum_in_le
      _ ≤ ∑ k ∈ Finset.range K, ((3 / 2 : ℝ) * C * Real.sqrt ((d : ℝ) * R) * (((k : ℝ) + 2) * (3 / 4 : ℝ) ^ k)) :=
          Finset.sum_le_sum fun k _ => hshell_le k
      _ = (3 / 2 : ℝ) * C * Real.sqrt ((d : ℝ) * R) * ∑ k ∈ Finset.range K, ((k : ℝ) + 2) * (3 / 4 : ℝ) ^ k :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (3 / 2 : ℝ) * C * Real.sqrt ((d : ℝ) * R) * 20 :=
          mul_le_mul_of_nonneg_left hseries (by positivity)
      _ = 30 * C * Real.sqrt ((d : ℝ) * R) := by ring
  linarith

/-- **Single-Pole `L²` Disc Integral Bound:**
    For EVERY center `c ∈ ℂ` and radii `r, s > 0`,
    `∫ z in Metric.ball (0 : ℂ) r, (logPos (s / ‖z - c‖)) ^ 2 ≤ (Real.pi / 2) * s ^ 2`! -/
theorem integral_ball_logPos_sq_le (c : ℂ) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    (∫ z in Metric.ball (0 : ℂ) r, (logPos (s / ‖z - c‖)) ^ 2) ≤ (Real.pi / 2) * s ^ 2 := by
  -- Step 1: On `ball 0 r`, `(logPos (s / ‖z - c‖))²` is supported inside `ball c s`,
  -- and bounded by the shifted integral over `ball 0 s`!
  have h_eps : ∀ ε : ℝ, 0 < ε → ε < s →
      (∫ z in Metric.ball (0 : ℂ) s \ Metric.closedBall (0 : ℂ) ε, (Real.log (s / ‖z‖)) ^ 2) ≤
        (Real.pi / 2) * s ^ 2 := by
    intro ε hε0 hεs
    -- Convert to polar coordinates on `(ε, s) × (-π, π)`!
    let A : Set ℂ := Metric.ball (0 : ℂ) s \ Metric.closedBall (0 : ℂ) ε
    have hA_meas : MeasurableSet A := isOpen_ball.measurableSet.diff isClosed_closedBall.measurableSet
    rw [← integral_indicator hA_meas, ← Complex.integral_comp_polarCoord_symm]
    have htarget : polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := rfl
    have hint_box : IntegrableOn (fun p : ℝ × ℝ => p.1 * (Real.log (s / p.1)) ^ 2)
        (Set.Ioo ε s ×ˢ Set.Ioo (-Real.pi) Real.pi) volume := by
      have hcont : ContinuousOn (fun p : ℝ × ℝ => p.1 * (Real.log (s / p.1)) ^ 2)
          (Set.Icc ε s ×ˢ Set.Icc (-Real.pi) Real.pi) :=
        continuousOn_fst.mul (((continuousOn_const.div continuousOn_fst (fun p hp => (lt_of_lt_of_le hε0 hp.1.1).ne')).log
          (fun p hp => (div_pos hs (lt_of_lt_of_le hε0 hp.1.1)).ne')).pow 2)
      exact (hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
    have hcongr : ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
        p.1 • A.indicator (fun z => (Real.log (s / ‖z‖)) ^ 2) (Complex.polarCoord.symm p) =
        ∫ p in Set.Ioo ε s ×ˢ Set.Ioo (-Real.pi) Real.pi, p.1 * (Real.log (s / p.1)) ^ 2 := by
      rw [← integral_indicator (measurableSet_Ioi.prod measurableSet_Ioo),
        ← integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
      refine integral_congr_ae (Eventually.of_forall fun ⟨ρ, θ⟩ => ?_)
      by_cases hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi
      · by_cases hρ0 : 0 < ρ
        · have hnorm : ‖Complex.polarCoord.symm (ρ, θ)‖ = ρ := by
            rw [Complex.norm_polarCoord_symm, abs_of_pos hρ0]
          by_cases hmem : ρ ∈ Set.Ioo ε s
          · have hm1 : (ρ, θ) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨hρ0, hθ⟩
            have hm2 : (ρ, θ) ∈ Set.Ioo ε s ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨hmem, hθ⟩
            have hA_in : Complex.polarCoord.symm (ρ, θ) ∈ A :=
              ⟨by rw [mem_ball_zero_iff, hnorm]; exact hmem.2,
               by rw [mem_closedBall_zero_iff, hnorm]; exact not_le.mpr hmem.1⟩
            rw [Set.indicator_of_mem hm1, Set.indicator_of_mem hm2, Set.indicator_of_mem hA_in, hnorm, smul_eq_mul]
          · have hm1 : (ρ, θ) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨hρ0, hθ⟩
            have hm2 : (ρ, θ) ∉ Set.Ioo ε s ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h => hmem h.1
            have hA_out : Complex.polarCoord.symm (ρ, θ) ∉ A := by
              rintro ⟨h1, h2⟩; rw [mem_ball_zero_iff, hnorm] at h1; rw [mem_closedBall_zero_iff, hnorm] at h2
              exact hmem ⟨not_le.mp h2, h1⟩
            rw [Set.indicator_of_mem hm1, Set.indicator_of_notMem hm2, Set.indicator_of_notMem hA_out, smul_zero]
        · have h1 : (ρ, θ) ∉ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h => hρ0 h.1
          have h2 : (ρ, θ) ∉ Set.Ioo ε s ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h => hρ0 (lt_trans hε0 h.1.1)
          rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
      · have h1 : (ρ, θ) ∉ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h => hθ h.2
        have h2 : (ρ, θ) ∉ Set.Ioo ε s ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h => hθ h.2
        rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
    rw [htarget, hcongr, Measure.volume_eq_prod, setIntegral_prod _ hint_box]
    have hinner : ∀ ρ : ℝ, (∫ _ in Set.Ioo (-Real.pi) Real.pi, ρ * (Real.log (s / ρ)) ^ 2) =
        2 * Real.pi * (ρ * (Real.log (s / ρ)) ^ 2) := fun ρ => by
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
      ring
    simp_rw [hinner, MeasureTheory.integral_const_mul, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hεs.le]
    -- Exact FTC antiderivative `F(ρ) = ρ²/2 * (log(s/ρ))² + ρ²/2 * log(s/ρ) + ρ²/4`!
    let F : ℝ → ℝ := fun ρ => ρ ^ 2 / 2 * (Real.log (s / ρ)) ^ 2 + ρ ^ 2 / 2 * Real.log (s / ρ) + ρ ^ 2 / 4
    have hF_deriv : ∀ ρ ∈ Set.uIcc ε s, HasDerivAt F (ρ * (Real.log (s / ρ)) ^ 2) ρ := fun ρ hρ => by
      rw [Set.uIcc_of_le hεs.le] at hρ
      have hρ0 : 0 < ρ := lt_of_lt_of_le hε0 hρ.1
      have hlogd : HasDerivAt (fun x : ℝ => Real.log (s / x)) (-ρ⁻¹) ρ := by
        have h1 : HasDerivAt (fun x : ℝ => s / x) (-s / ρ ^ 2) ρ := by
          simpa [Pi.div_def] using (hasDerivAt_const ρ s).div (hasDerivAt_id ρ) hρ0.ne'
        have h2 : HasDerivAt (fun x : ℝ => Real.log (s / x)) ((s / ρ)⁻¹ * (-s / ρ ^ 2)) ρ :=
          (Real.hasDerivAt_log (div_pos hs hρ0).ne').comp ρ h1
        exact h2.congr_deriv (by field_simp [hs.ne', hρ0.ne'])
      have hp2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) ρ ρ := by
        have := (hasDerivAt_pow 2 ρ).div_const 2; convert this using 1; ring
      have hp4 : HasDerivAt (fun x : ℝ => x ^ 2 / 4) (ρ / 2) ρ := by
        have := (hasDerivAt_pow 2 ρ).div_const 4; convert this using 1; ring
      have ht1 := hp2.mul (hlogd.pow 2)
      have ht2 := hp2.mul hlogd
      have hall : HasDerivAt F _ ρ := (ht1.add ht2).add hp4
      exact hall.congr_deriv (by simp only [Pi.pow_apply]; field_simp [hρ0.ne']; ring)
    have hcont_r : ContinuousOn (fun ρ : ℝ => ρ * (Real.log (s / ρ)) ^ 2) (Set.Icc ε s) :=
      continuousOn_id.mul (((continuousOn_const.div continuousOn_id (fun ρ hρ => (lt_of_lt_of_le hε0 hρ.1).ne')).log
        (fun ρ hρ => (div_pos hs (lt_of_lt_of_le hε0 hρ.1)).ne')).pow 2)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (hcont_r.intervalIntegrable_of_Icc hεs.le)]
    have hFs : F s = s ^ 2 / 4 := by dsimp [F]; rw [div_self hs.ne', Real.log_one]; ring
    have hFε_nn : 0 ≤ F ε := by
      dsimp [F]
      have : ε ^ 2 / 2 * (Real.log (s / ε)) ^ 2 + ε ^ 2 / 2 * Real.log (s / ε) + ε ^ 2 / 4 =
          (ε ^ 2 / 4) * ((Real.log (s / ε)) ^ 2 + (Real.log (s / ε) + 1) ^ 2) := by ring
      rw [this]; positivity
    rw [hFs]
    nlinarith [Real.pi_pos]
  -- Monotone convergence (`ε = s / (n + 2) ↓ 0`) proves integrability on `ball 0 s` and bound `(π/2) s²`!
  let f₀ : ℂ → ℝ := fun z => (logPos (s / ‖z‖)) ^ 2
  have hf₀_meas : Measurable f₀ := by
    unfold f₀ logPos
    exact (measurable_const.max (Real.measurable_log.comp (measurable_const.div continuous_norm.measurable))).pow_const 2
  -- Use `lintegral` monotone convergence on `ball 0 s \ closedBall 0 (s / (n + 2))`!
  let An : ℕ → Set ℂ := fun n => Metric.ball (0 : ℂ) s \ Metric.closedBall (0 : ℂ) (s / ((n : ℝ) + 2))
  have hAn_mono : Monotone An := fun m n hmn z hz => ⟨hz.1, fun hle => hz.2 (by
    rw [mem_closedBall_zero_iff] at hle ⊢
    have hdiv : s / ((n : ℝ) + 2) ≤ s / ((m : ℝ) + 2) :=
      div_le_div_of_nonneg_left hs.le (by positivity) (by exact_mod_cast (show m + 2 ≤ n + 2 by omega))
    exact hle.trans hdiv)⟩
  have hAn_union : (⋃ n : ℕ, An n) = Metric.ball (0 : ℂ) s \ {0} := by
    ext z
    simp only [mem_iUnion, An, mem_diff, mem_ball_zero_iff, mem_closedBall_zero_iff, mem_singleton_iff, not_le]
    constructor
    · rintro ⟨n, h1, h2⟩
      exact ⟨h1, fun h0 => by rw [h0, norm_zero] at h2; linarith [show (0 : ℝ) < s / ((n : ℝ) + 2) by positivity]⟩
    · rintro ⟨h1, hne⟩
      have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hne
      obtain ⟨n, hn⟩ := exists_nat_gt (s / ‖z‖)
      refine ⟨n, h1, ?_⟩
      rw [div_lt_iff₀ (by positivity)]
      have h2 : s < (n : ℝ) * ‖z‖ := (div_lt_iff₀ hpos).mp hn
      nlinarith
  have hAn_int_le : ∀ n : ℕ, (∫⁻ z in An n, ENNReal.ofReal (f₀ z)) ≤ ENNReal.ofReal ((Real.pi / 2) * s ^ 2) := by
    intro n
    have hε0 : 0 < s / ((n : ℝ) + 2) := by positivity
    have hεs : s / ((n : ℝ) + 2) < s := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hcongr : Set.EqOn f₀ (fun z => (Real.log (s / ‖z‖)) ^ 2) (An n) := fun z hz => by
      have hzlt : ‖z‖ < s := mem_ball_zero_iff.mp hz.1
      have hzpos : 0 < ‖z‖ := lt_trans hε0 (not_le.mp (by simpa [mem_closedBall_zero_iff] using hz.2))
      have hge1 : 1 ≤ s / ‖z‖ := (one_le_div hzpos).mpr hzlt.le
      simp [f₀, logPos, max_eq_right (Real.log_nonneg hge1)]
    have hcont_An : ContinuousOn (fun z : ℂ => (Real.log (s / ‖z‖)) ^ 2)
        (Metric.closedBall (0 : ℂ) s \ Metric.ball (0 : ℂ) (s / ((n : ℝ) + 2))) :=
      ((continuousOn_const.div continuous_norm.continuousOn
        (fun z hz => (lt_of_lt_of_le hε0 (not_lt.mp (by simpa [mem_ball_zero_iff] using hz.2))).ne')).log
        (fun z hz => (div_pos hs (lt_of_lt_of_le hε0 (not_lt.mp (by simpa [mem_ball_zero_iff] using hz.2)))).ne')).pow 2
    have hint_An : IntegrableOn f₀ (An n) volume := by
      refine ((hcont_An.integrableOn_compact ((isCompact_closedBall 0 s).diff isOpen_ball)).mono_set ?_).congr_fun
        (fun z hz => (hcongr hz).symm) (isOpen_ball.measurableSet.diff isClosed_closedBall.measurableSet)
      intro z hz
      exact ⟨ball_subset_closedBall hz.1, fun hb => hz.2 (ball_subset_closedBall hb)⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hint_An (Eventually.of_forall fun _ => sq_nonneg _),
      setIntegral_congr_fun (isOpen_ball.measurableSet.diff isClosed_closedBall.measurableSet) hcongr]
    exact ENNReal.ofReal_le_ofReal (h_eps _ hε0 hεs)
  have hlint_ball : (∫⁻ z in Metric.ball (0 : ℂ) s, ENNReal.ofReal (f₀ z)) ≤
      ENNReal.ofReal ((Real.pi / 2) * s ^ 2) := by
    have hae_eq : (volume.restrict (Metric.ball (0 : ℂ) s)) = volume.restrict (Metric.ball (0 : ℂ) s \ {0}) := by
      rw [Measure.restrict_congr_set]
      exact (ae_eq_set.mpr ⟨by simp [Set.diff_diff_right_self], by
        have : (Metric.ball (0 : ℂ) s \ (Metric.ball (0 : ℂ) s \ {0})) ⊆ {0} := by intro x hx; by_contra h; exact hx.2 ⟨hx.1, h⟩
        exact measure_mono_null this (by simp)⟩).symm
    rw [hae_eq, ← hAn_union, ← lintegral_indicator (MeasurableSet.iUnion fun n => isOpen_ball.measurableSet.diff isClosed_closedBall.measurableSet)]
    have hmono_ind : Monotone (fun n z => (An n).indicator (fun w => ENNReal.ofReal (f₀ w)) z) := fun m n hmn z => by
      dsimp only
      by_cases hm : z ∈ An m
      · rw [Set.indicator_of_mem hm, Set.indicator_of_mem (hAn_mono hmn hm)]
      · rw [Set.indicator_of_notMem hm]; exact bot_le
    have hsup_eq : (⋃ n, An n).indicator (fun w => ENNReal.ofReal (f₀ w)) =
        fun z => ⨆ n, (An n).indicator (fun w => ENNReal.ofReal (f₀ w)) z := by
      ext z
      by_cases hz : z ∈ ⋃ n, An n
      · rw [Set.indicator_of_mem hz]
        rcases mem_iUnion.mp hz with ⟨n₀, hn₀⟩
        refine le_antisymm ?_ (iSup_le fun n => by by_cases h : z ∈ An n <;> simp [h])
        exact le_iSup_of_le n₀ (by rw [Set.indicator_of_mem hn₀])
      · rw [Set.indicator_of_notMem hz]
        symm
        exact iSup_eq_bot.mpr fun n => Set.indicator_of_notMem (fun h => hz (mem_iUnion.mpr ⟨n, h⟩)) _
    rw [hsup_eq]
    dsimp only
    rw [lintegral_iSup (f := fun n z => (An n).indicator (fun w => ENNReal.ofReal (f₀ w)) z)
      (fun n => (ENNReal.measurable_ofReal.comp hf₀_meas).indicator (isOpen_ball.measurableSet.diff isClosed_closedBall.measurableSet)) hmono_ind]
    refine iSup_le fun n => ?_
    rw [lintegral_indicator (isOpen_ball.measurableSet.diff isClosed_closedBall.measurableSet)]
    exact hAn_int_le n
  -- Shift by `c`: `∫_{ball 0 r} f₀(z - c) ≤ ∫_{ball c s} f₀(z - c) = ∫_{ball 0 s} f₀(z) ≤ (π/2) s²`!
  have hint_f₀ : IntegrableOn f₀ (Metric.ball (0 : ℂ) s) volume :=
    ⟨hf₀_meas.aestronglyMeasurable, by
      have h1 : ∫⁻ z in Metric.ball (0 : ℂ) s, ‖f₀ z‖ₑ = ∫⁻ z in Metric.ball (0 : ℂ) s, ENNReal.ofReal (f₀ z) := by
        refine setLIntegral_congr_fun isOpen_ball.measurableSet (fun z _ => ?_)
        rw [Real.enorm_eq_ofReal (sq_nonneg _)]
      rw [HasFiniteIntegral, h1]
      exact lt_of_le_of_lt hlint_ball ENNReal.ofReal_lt_top⟩
  have hshift_int : IntegrableOn (fun z => f₀ (z - c)) (Metric.ball c s) volume := by
    have h1 : Integrable ((Metric.ball (0 : ℂ) s).indicator f₀) volume :=
      (integrable_indicator_iff isOpen_ball.measurableSet).mpr hint_f₀
    have h2 : Integrable (fun z => (Metric.ball (0 : ℂ) s).indicator f₀ (z - c)) volume := h1.comp_sub_right c
    have heq : (fun z => (Metric.ball (0 : ℂ) s).indicator f₀ (z - c)) =
        (Metric.ball c s).indicator (fun z => f₀ (z - c)) := by
      ext z; by_cases hz : z ∈ Metric.ball c s
      · have hz' : z - c ∈ Metric.ball (0 : ℂ) s := by simpa [mem_ball, dist_eq_norm] using hz
        rw [Set.indicator_of_mem hz', Set.indicator_of_mem hz]
      · have hz' : z - c ∉ Metric.ball (0 : ℂ) s := by simpa [mem_ball, dist_eq_norm] using hz
        rw [Set.indicator_of_notMem hz', Set.indicator_of_notMem hz]
    exact (integrable_indicator_iff isOpen_ball.measurableSet).mp (heq ▸ h2)
  have hsub_int : IntegrableOn (fun z => f₀ (z - c)) (Metric.ball (0 : ℂ) r) volume := by
    have hzero_out : ∀ z, z ∉ Metric.ball c s → f₀ (z - c) = 0 := fun z hz => by
      have hge : s ≤ ‖z - c‖ := not_lt.mp (by simpa [mem_ball, dist_eq_norm] using hz)
      have hle1 : s / ‖z - c‖ ≤ 1 := (div_le_one (lt_of_lt_of_le hs hge)).mpr hge
      simp [f₀, logPos, max_eq_left (Real.log_nonpos (by positivity) hle1)]
    have hmeas : AEStronglyMeasurable (fun z => f₀ (z - c)) (volume.restrict (Metric.ball (0 : ℂ) r)) :=
      (hf₀_meas.comp (measurable_id.sub measurable_const)).aestronglyMeasurable
    refine ⟨hmeas, ?_⟩
    have hle : ∫⁻ z in Metric.ball (0 : ℂ) r, ‖f₀ (z - c)‖ₑ ≤ ∫⁻ z in Metric.ball c s, ‖f₀ (z - c)‖ₑ := by
      calc ∫⁻ z in Metric.ball (0 : ℂ) r, ‖f₀ (z - c)‖ₑ
          ≤ ∫⁻ z, ‖f₀ (z - c)‖ₑ := setLIntegral_le_lintegral _ _
        _ = ∫⁻ z in Metric.ball c s, ‖f₀ (z - c)‖ₑ := by
            rw [← lintegral_indicator isOpen_ball.measurableSet]
            refine lintegral_congr fun z => ?_
            by_cases hz : z ∈ Metric.ball c s
            · simp [hz]
            · simp [hz, hzero_out z hz]
    exact lt_of_le_of_lt hle hshift_int.2
  have hle_cs : (∫ z in Metric.ball (0 : ℂ) r, f₀ (z - c)) ≤ ∫ z in Metric.ball c s, f₀ (z - c) := by
    have hzero_out : ∀ z, z ∉ Metric.ball c s → f₀ (z - c) = 0 := fun z hz => by
      have hge : s ≤ ‖z - c‖ := not_lt.mp (by simpa [mem_ball, dist_eq_norm] using hz)
      have hle1 : s / ‖z - c‖ ≤ 1 := (div_le_one (lt_of_lt_of_le hs hge)).mpr hge
      simp [f₀, logPos, max_eq_left (Real.log_nonpos (by positivity) hle1)]
    calc ∫ z in Metric.ball (0 : ℂ) r, f₀ (z - c)
        = ∫ z in Metric.ball (0 : ℂ) r ∩ Metric.ball c s, f₀ (z - c) := by
          rw [← integral_indicator isOpen_ball.measurableSet, ← integral_indicator (isOpen_ball.inter isOpen_ball).measurableSet]
          refine integral_congr_ae (Eventually.of_forall fun z => ?_)
          by_cases h1 : z ∈ Metric.ball (0 : ℂ) r <;> by_cases h2 : z ∈ Metric.ball c s <;> simp [h1, h2, hzero_out]
      _ ≤ ∫ z in Metric.ball c s, f₀ (z - c) :=
          setIntegral_mono_set hshift_int (Eventually.of_forall fun _ => sq_nonneg _)
            (Eventually.of_forall Set.inter_subset_right)
  have hshift_eq : (∫ z in Metric.ball c s, f₀ (z - c)) = ∫ z in Metric.ball (0 : ℂ) s, f₀ z := by
    rw [← integral_indicator isOpen_ball.measurableSet, ← integral_indicator isOpen_ball.measurableSet,
      ← MeasureTheory.integral_sub_right_eq_self (fun z => (Metric.ball (0 : ℂ) s).indicator f₀ z) c]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    have hiff : z - c ∈ Metric.ball (0 : ℂ) s ↔ z ∈ Metric.ball c s := by simp [mem_ball, dist_eq_norm]
    by_cases h : z ∈ Metric.ball c s <;> simp [h, hiff]
  have hball_le : (∫ z in Metric.ball (0 : ℂ) s, f₀ z) ≤ (Real.pi / 2) * s ^ 2 := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_ball
    rw [ENNReal.toReal_ofReal (by positivity), ← ofReal_integral_eq_lintegral_ofReal hint_f₀ (Eventually.of_forall fun _ => sq_nonneg _),
      ENNReal.toReal_ofReal (setIntegral_nonneg isOpen_ball.measurableSet (fun _ _ => sq_nonneg _))] at h1
    exact h1
  exact hle_cs.trans (hshift_eq.le.trans hball_le)

/-- **Uniform `log⁺|Q|`, `log⁺|F|`, and Area-`L²` `log⁻|Q|` Bounds from Square-Root Counting (Prop 4.3, line 610):**
    If `P_poly` is normalized of degree `d ≥ 2`, `∀ c ∈ criticalCopies P_poly, 0 < ‖c‖`, and
    `# {c ∈ criticalCopies P_poly : ‖c‖ ≤ s} ≤ C √(d s)` for all `s > 0`, then for every `R ≥ 1`:
    1. For every `z ∈ closedBall 0 (2 R)`:
       `Real.log ‖P_poly.derivative.eval z‖ ≤ 40 * C * √(d R)` and
       `Real.log ‖P_poly.eval z‖ ≤ Real.log (2 * R) + 40 * C * √(d R)`;
    2. For every `r ∈ (0, R]` with `R / 16 ≤ r`:
       `(Real.pi * r ^ 2)⁻¹ * ∫ z in Metric.ball (0 : ℂ) r, (logNeg ‖P_poly.derivative.eval z‖) ^ 2 ≤ (50 * C) ^ 2 * d * R`! -/
theorem poly_and_deriv_log_L2_bounds_of_sqrt_counting
    {d : ℕ} (hd : 2 ≤ d) {P_poly : ℂ[X]} (hP : IsNormalized d P_poly)
    {C R : ℝ} (hC : 0 ≤ C) (hR : 1 ≤ R)
    (hcount : ∀ s : ℝ, 0 < s →
      (((criticalCopies P_poly).filter (fun c => ‖c‖ ≤ s)).card : ℝ) ≤ C * Real.sqrt ((d : ℝ) * s)) :
    (∀ z ∈ Metric.closedBall (0 : ℂ) (2 * R),
      Real.log ‖P_poly.derivative.eval z‖ ≤ 40 * C * Real.sqrt ((d : ℝ) * R) ∧
      Real.log ‖P_poly.eval z‖ ≤ Real.log (2 * R) + 40 * C * Real.sqrt ((d : ℝ) * R)) ∧
    (∀ r : ℝ, R / 16 ≤ r → r ≤ R →
      (Real.pi * r ^ 2)⁻¹ * ∫ z in Metric.ball (0 : ℂ) r, (logNeg ‖P_poly.derivative.eval z‖) ^ 2 ≤
        (50 * C) ^ 2 * (d : ℝ) * R) := by
  have hR_pos : 0 < R := by linarith
  have hcrit_nz : ∀ c ∈ criticalCopies P_poly, c ≠ 0 := fun c hc h0 => by
    rw [h0] at hc
    have hP'_ne : P_poly.derivative ≠ 0 := by
      intro hz; have := congrArg (fun q : ℂ[X] => q.eval 0) hz; simp [hP.2.2] at this
    have := (Polynomial.mem_roots hP'_ne).mp hc
    simp [hP.2.2] at this
  have hcrit_pos : ∀ c ∈ criticalCopies P_poly, 0 < ‖c‖ := fun c hc => norm_pos_iff.mpr (hcrit_nz c hc)
  -- Factor `P_poly.derivative.eval z = ∏_{c ∈ criticalCopies P_poly} (1 - z / c)` (since `P'(0) = 1`)!
  have hP'_fac : ∀ z : ℂ, P_poly.derivative.eval z = ((criticalCopies P_poly).map (fun c => 1 - z / c)).prod := by
    intro z
    have hP'_ne : P_poly.derivative ≠ 0 := by
      intro hz; have := congrArg (fun q : ℂ[X] => q.eval 0) hz; simp [hP.2.2] at this
    have hsp : P_poly.derivative.Splits := IsAlgClosed.splits _
    have heval : P_poly.derivative.eval z =
        P_poly.derivative.leadingCoeff * ((criticalCopies P_poly).map (fun c => z - c)).prod := by
      have h := congr_arg (fun q : ℂ[X] => q.eval z) hsp.eq_prod_roots
      simpa [criticalCopies, Polynomial.eval_mul, Polynomial.eval_multiset_prod,
        Multiset.map_map, Function.comp_def] using h
    have heval0 : P_poly.derivative.eval 0 =
        P_poly.derivative.leadingCoeff * ((criticalCopies P_poly).map (fun c => -c)).prod := by
      have h := congr_arg (fun q : ℂ[X] => q.eval 0) hsp.eq_prod_roots
      simpa [criticalCopies, Polynomial.eval_mul, Polynomial.eval_multiset_prod,
        Multiset.map_map, Function.comp_def] using h
    rw [hP.2.2] at heval0
    have hlead : P_poly.derivative.leadingCoeff = (((criticalCopies P_poly).map (fun c => -c)).prod)⁻¹ := by
      exact eq_inv_of_mul_eq_one_left heval0.symm
    rw [heval, hlead]
    have hratio : ∀ (M : Multiset ℂ), (∀ c ∈ M, c ≠ 0) →
        ((M.map (fun c => -c)).prod)⁻¹ * (M.map (fun c => z - c)).prod = (M.map (fun c => 1 - z / c)).prod := by
      intro M
      induction M using Multiset.induction_on with
      | empty => intro _; simp
      | @cons a M ih =>
        intro hnz
        have ha : a ≠ 0 := hnz a (Multiset.mem_cons_self a M)
        have hih := ih (fun c hc => hnz c (Multiset.mem_cons_of_mem hc))
        simp only [Multiset.map_cons, Multiset.prod_cons, mul_inv]
        have hterm : (-a)⁻¹ * (z - a) = 1 - z / a := by field_simp [ha]; ring
        calc (-a)⁻¹ * (M.map (fun c => -c)).prod⁻¹ * ((z - a) * (M.map (fun c => z - c)).prod)
            = ((-a)⁻¹ * (z - a)) * ((M.map (fun c => -c)).prod⁻¹ * (M.map (fun c => z - c)).prod) := by ring
          _ = (1 - z / a) * (M.map (fun c => 1 - z / c)).prod := by rw [hterm, hih]
    exact hratio (criticalCopies P_poly) hcrit_nz
  have hlog_sum := sum_log_one_add_le_sqrt (criticalCopies P_poly) hC hR_pos hcrit_pos hcount
  -- Part 1: pointwise upper bounds on `log ‖P'(z)‖` and `log ‖P(z)‖` on `closedBall 0 (2 R)`!
  have hQ_upper : ∀ z ∈ Metric.closedBall (0 : ℂ) (2 * R),
      ‖P_poly.derivative.eval z‖ ≤ Real.exp (40 * C * Real.sqrt ((d : ℝ) * R)) := by
    intro z hz
    have hz2R : ‖z‖ ≤ 2 * R := mem_closedBall_zero_iff.mp hz
    rw [hP'_fac z]
    have hprod_le : ‖((criticalCopies P_poly).map (fun c => 1 - z / c)).prod‖ ≤
        ((criticalCopies P_poly).map (fun c => 1 + 2 * R / ‖c‖)).prod := by
      have hind : ∀ M : Multiset ℂ, ‖(M.map (fun c => 1 - z / c)).prod‖ ≤ (M.map (fun c => 1 + 2 * R / ‖c‖)).prod := by
        intro M; induction M using Multiset.induction_on with
        | empty => simp
        | cons a M ih =>
          simp only [Multiset.map_cons, Multiset.prod_cons, norm_mul]
          have h1 : ‖1 - z / a‖ ≤ 1 + 2 * R / ‖a‖ := by
            calc ‖1 - z / a‖ ≤ ‖(1 : ℂ)‖ + ‖z / a‖ := norm_sub_le _ _
              _ = 1 + ‖z‖ / ‖a‖ := by rw [norm_one, norm_div]
              _ ≤ 1 + 2 * R / ‖a‖ := by gcongr
          exact mul_le_mul h1 ih (norm_nonneg _) (by positivity)
      exact hind _
    have hexp_eq : ((criticalCopies P_poly).map (fun c => 1 + 2 * R / ‖c‖)).prod =
        Real.exp ((criticalCopies P_poly).map (fun c => Real.log (1 + 2 * R / ‖c‖))).sum := by
      have hind : ∀ M : Multiset ℂ, (M.map (fun c => 1 + 2 * R / ‖c‖)).prod =
          Real.exp (M.map (fun c => Real.log (1 + 2 * R / ‖c‖))).sum := by
        intro M; induction M using Multiset.induction_on with
        | empty => simp
        | cons a M ih =>
          simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, Real.exp_add, ← ih,
            Real.exp_log (show 0 < 1 + 2 * R / ‖a‖ by positivity)]
      exact hind _
    rw [hexp_eq] at hprod_le
    exact hprod_le.trans (Real.exp_le_exp.mpr hlog_sum)
  constructor
  · intro z hz
    have h1 : Real.log ‖P_poly.derivative.eval z‖ ≤ 40 * C * Real.sqrt ((d : ℝ) * R) := by
      by_cases h0 : ‖P_poly.derivative.eval z‖ = 0
      · rw [h0, Real.log_zero]; positivity
      · exact (Real.log_le_iff_le_exp (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))).mpr (hQ_upper z hz)
    -- Bound `‖P(z)‖ = ‖∫_0^1 P'(t z) z dt‖ ≤ 2 R * exp(40 C √(d R))`!
    have hP_le : ‖P_poly.eval z‖ ≤ 2 * R * Real.exp (40 * C * Real.sqrt ((d : ℝ) * R)) := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ => P_poly.eval ((t : ℂ) * z))
        (f' := fun t : ℝ => P_poly.derivative.eval ((t : ℂ) * z) * z)
        (fun t _ => by
          have hlin : HasDerivAt (fun u : ℝ => (u : ℂ) * z) z t := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const z
          exact (P_poly.hasDerivAt ((t : ℂ) * z)).comp t hlin)
        (((P_poly.derivative.continuous.comp (Complex.continuous_ofReal.mul continuous_const)).mul continuous_const).intervalIntegrable 0 1)
      simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, hP.2.1, sub_zero] at hftc
      rw [← hftc]
      have hpt : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
          ‖P_poly.derivative.eval ((t : ℂ) * z) * z‖ ≤ 2 * R * Real.exp (40 * C * Real.sqrt ((d : ℝ) * R)) := fun t ht => by
        rw [Set.uIoc_of_le zero_le_one] at ht
        have htz : (t : ℂ) * z ∈ Metric.closedBall (0 : ℂ) (2 * R) := by
          rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
          nlinarith [mem_closedBall_zero_iff.mp hz, ht.2, norm_nonneg z]
        rw [norm_mul]
        calc ‖P_poly.derivative.eval ((t : ℂ) * z)‖ * ‖z‖
            ≤ Real.exp (40 * C * Real.sqrt ((d : ℝ) * R)) * (2 * R) :=
              mul_le_mul (hQ_upper _ htz) (mem_closedBall_zero_iff.mp hz) (norm_nonneg z) (Real.exp_pos _).le
          _ = 2 * R * Real.exp (40 * C * Real.sqrt ((d : ℝ) * R)) := by ring
      simpa using intervalIntegral.norm_integral_le_of_norm_le_const hpt
    have h2 : Real.log ‖P_poly.eval z‖ ≤ Real.log (2 * R) + 40 * C * Real.sqrt ((d : ℝ) * R) := by
      by_cases h0 : ‖P_poly.eval z‖ = 0
      · rw [h0, Real.log_zero]; linarith [Real.log_nonneg (show 1 ≤ 2 * R by linarith),
          show 0 ≤ 40 * C * Real.sqrt ((d : ℝ) * R) by positivity]
      · rw [← Real.log_exp (40 * C * Real.sqrt ((d : ℝ) * R)), ← Real.log_mul (by positivity) (Real.exp_pos _).ne']
        exact Real.log_le_log (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)) hP_le
    exact ⟨h1, h2⟩
  -- Part 2: `L²` area average of `logNeg ‖P'(z)‖` on `ball 0 r` (`R / 16 ≤ r ≤ R`)!
  · intro r hr_lo hr_hi
    have hr_pos : 0 < r := by linarith
    -- Split `criticalCopies P_poly` into `Sin := {‖c‖ ≤ 2 R}` and `Sout := {2 R < ‖c‖}`!
    let Sin : Multiset ℂ := (criticalCopies P_poly).filter (fun c => ‖c‖ ≤ 2 * R)
    let Sout : Multiset ℂ := (criticalCopies P_poly).filter (fun c => 2 * R < ‖c‖)
    -- Pointwise on `ball 0 r` (`‖z‖ < r ≤ R`):
    -- `logNeg ‖P'(z)‖ ≤ 10 C √(d R) + ∑_{c ∈ Sin} logPos (2 R / ‖z - c‖)`!
    have hpt_le : ∀ z ∈ Metric.ball (0 : ℂ) r,
        logNeg ‖P_poly.derivative.eval z‖ ≤
          10 * C * Real.sqrt ((d : ℝ) * R) + (Sin.map (fun c => logPos (2 * R / ‖z - c‖))).sum := by
      intro z hz
      have hzr : ‖z‖ < r := mem_ball_zero_iff.mp hz
      have hzR : ‖z‖ ≤ R := hzr.le.trans hr_hi
      by_cases hQz0 : P_poly.derivative.eval z = 0
      · -- At a zero of `P'`, `logNeg 0 = max 0 (-log 0) = 0 ≤ RHS`!
        simp [hQz0, logNeg]
        exact add_nonneg (by positivity) (Multiset.sum_nonneg fun x hx => by
          rcases Multiset.mem_map.mp hx with ⟨_, _, rfl⟩; exact le_max_left _ _)
      · have hP'_pos : 0 < ‖P_poly.derivative.eval z‖ := norm_pos_iff.mpr hQz0
        -- `logNeg ‖∏ (1 - z/c)‖ ≤ ∑ logNeg ‖1 - z/c‖`!
        have hsum_neg : -Real.log ‖P_poly.derivative.eval z‖ ≤
            ((criticalCopies P_poly).map (fun c => logNeg ‖1 - z / c‖)).sum := by
          rw [hP'_fac z]
          have hind : ∀ M : Multiset ℂ, (M.map (fun c => 1 - z / c)).prod ≠ 0 →
              -Real.log ‖(M.map (fun c => 1 - z / c)).prod‖ ≤ (M.map (fun c => logNeg ‖1 - z / c‖)).sum := by
            intro M
            induction M using Multiset.induction_on with
            | empty => intro _; simp
            | cons a M ih =>
              intro hne
              simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, norm_mul] at hne ⊢
              have ha_ne : 1 - z / a ≠ 0 := left_ne_zero_of_mul hne
              have hM_ne : (M.map (fun c => 1 - z / c)).prod ≠ 0 := right_ne_zero_of_mul hne
              rw [Real.log_mul (norm_pos_iff.mpr ha_ne).ne' (norm_pos_iff.mpr hM_ne).ne']
              have h1 : -Real.log ‖1 - z / a‖ ≤ logNeg ‖1 - z / a‖ := le_max_right _ _
              linarith [ih hM_ne]
          exact hind _ (by rw [← hP'_fac z]; exact hQz0)
        -- Split `criticalCopies` into `Sout` and `Sin`:
        have hpart : (criticalCopies P_poly) = Sout + Sin := by
          have h1 := Multiset.filter_add_not (fun c : ℂ => 2 * R < ‖c‖) (criticalCopies P_poly)
          have h2 : (criticalCopies P_poly).filter (fun c => ¬ (2 * R < ‖c‖)) = Sin := by
            dsimp [Sin]; congr 1; ext c; exact not_lt
          rw [h2] at h1; exact h1.symm
        -- On `Sout` (`2 R < ‖c‖`): `‖z / c‖ ≤ 1/2`, so `logNeg ‖1 - z/c‖ ≤ 2 R / ‖c‖`!
        have hout_le : (Sout.map (fun c => logNeg ‖1 - z / c‖)).sum ≤ 10 * C * Real.sqrt ((d : ℝ) * R) := by
          have h1 : (Sout.map (fun c => logNeg ‖1 - z / c‖)).sum ≤ (Sout.map (fun c => 2 * R / ‖c‖)).sum := by
            refine Multiset.sum_map_le_sum_map _ _ fun c hc => ?_
            have hc2R : 2 * R < ‖c‖ := (Multiset.mem_filter.mp hc).2
            have hc_pos : 0 < ‖c‖ := lt_trans (by positivity) hc2R
            have hq : ‖z‖ / ‖c‖ ≤ 1 / 2 := by rw [div_le_div_iff₀ hc_pos (by norm_num)]; linarith
            have h1mq : 1 / 2 ≤ 1 - ‖z‖ / ‖c‖ := by linarith
            have hlow : 1 - ‖z‖ / ‖c‖ ≤ ‖1 - z / c‖ := by
              have := norm_sub_norm_le (1 : ℂ) (z / c); rwa [norm_one, norm_div] at this
            have hlog : -Real.log ‖1 - z / c‖ ≤ 2 * (‖z‖ / ‖c‖) := by
              have hle := Real.log_le_log (by linarith : 0 < 1 - ‖z‖ / ‖c‖) hlow
              have hinv := Real.log_le_sub_one_of_pos (div_pos one_pos (by linarith : 0 < 1 - ‖z‖ / ‖c‖))
              rw [Real.log_div one_ne_zero (by linarith : 1 - ‖z‖ / ‖c‖ ≠ 0), Real.log_one, zero_sub] at hinv
              have hstep : 1 / (1 - ‖z‖ / ‖c‖) - 1 ≤ 2 * (‖z‖ / ‖c‖) := by
                rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]
                nlinarith [div_nonneg (norm_nonneg z) hc_pos.le]
              linarith
            have h2z : 2 * (‖z‖ / ‖c‖) ≤ 2 * R / ‖c‖ := by
              rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith) hc_pos.le
            exact max_le (by positivity) (hlog.trans h2z)
          exact h1.trans (dyadic_tail_reciprocal_sum_le_sqrt (criticalCopies P_poly) hC hR_pos hcount)
        -- On `Sin` (`‖c‖ ≤ 2 R`): `logNeg ‖1 - z/c‖ = logPos (‖c‖ / ‖z - c‖) ≤ logPos (2 R / ‖z - c‖)`!
        have hin_le : (Sin.map (fun c => logNeg ‖1 - z / c‖)).sum ≤
            (Sin.map (fun c => logPos (2 * R / ‖z - c‖))).sum := by
          refine Multiset.sum_map_le_sum_map _ _ fun c hc => ?_
          have hc_mem : c ∈ criticalCopies P_poly := (Multiset.mem_filter.mp hc).1
          have hc_le : ‖c‖ ≤ 2 * R := (Multiset.mem_filter.mp hc).2
          have hc_pos : 0 < ‖c‖ := hcrit_pos c hc_mem
          have hzc_ne : z - c ≠ 0 := by
            intro h0; apply hQz0
            have : z = c := sub_eq_zero.mp h0
            rw [this]; exact (Polynomial.mem_roots (by intro hz; have := congrArg (fun q : ℂ[X] => q.eval 0) hz; simp [hP.2.2] at this)).mp hc_mem
          have hnorm_eq : ‖1 - z / c‖ = ‖z - c‖ / ‖c‖ := by
            have heq : 1 - z / c = -(z - c) / c := by field_simp [hcrit_nz c hc_mem]; ring
            rw [heq, norm_div, norm_neg]
          rw [hnorm_eq]
          have hlog_eq : -Real.log (‖z - c‖ / ‖c‖) = Real.log (‖c‖ / ‖z - c‖) := by
            rw [Real.log_div (norm_pos_iff.mpr hzc_ne).ne' hc_pos.ne',
              Real.log_div hc_pos.ne' (norm_pos_iff.mpr hzc_ne).ne']; ring
          unfold logNeg logPos; rw [hlog_eq]
          exact max_le_max_left 0 (Real.log_le_log (div_pos hc_pos (norm_pos_iff.mpr hzc_ne))
            (div_le_div_of_nonneg_right hc_le (norm_nonneg _)))
        rw [hpart, Multiset.map_add, Multiset.sum_add] at hsum_neg
        exact max_le (add_nonneg (by positivity) (Multiset.sum_nonneg fun x hx => by
          rcases Multiset.mem_map.mp hx with ⟨_, _, rfl⟩; exact le_max_left _ _)) (by linarith)
    -- Now square and integrate `hpt_le` over `ball 0 r` via Cauchy–Schwarz on `(1 + Sin.card)` terms!
    -- Even simpler: by `(A + ∑_{c ∈ Sin} f_c)² ≤ (1 + k) (A² + ∑_{c ∈ Sin} f_c²)`? No! That loses `√k`!
    -- Use `L²` triangle inequality via `Cauchy-Schwarz`: for `a₀, a₁, …, a_k ≥ 0` with `∫ f_i² ≤ B²`,
    -- `∫ (A + ∑ f_i)² = A² * vol + 2 A ∑ ∫ f_i + ∑_{i, j} ∫ f_i f_j`
    -- and by Cauchy–Schwarz `∫ f_i f_j ≤ √(∫ f_i²) √(∫ f_j²) ≤ B²`, `∫ f_i ≤ √vol * B`!
    -- So `∫ (A + ∑ f_i)² ≤ (A √vol + k * B)²`!!
    -- Check the constant: `A = 10 C √(d R)`, `k = Sin.card ≤ C √(2 d R)`, `B / √vol ≤ √(((π/2)(4 R²)) / (π (R/16)²)) = √512 < 23`!
    -- `A + k * 23 ≤ (10 + 23 √2) C √(d R) < 43 C √(d R) ≤ 50 C √(d R)`!!
    -- OH!! THAT IS SO CLEAN AND EXACT!
    set A₀ : ℝ := 10 * C * Real.sqrt ((d : ℝ) * R)
    set vol : ℝ := Real.pi * r ^ 2
    have hvol_pos : 0 < vol := by positivity
    have hvol_eq : volume.real (Metric.ball (0 : ℂ) r) = vol := by
      rw [Measure.real, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal hr_pos.le, ENNReal.coe_toReal, NNReal.coe_real_pi]; ring
    have hvol_lt_top : volume (Metric.ball (0 : ℂ) r) < ⊤ := by
      rw [Complex.volume_ball]; exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) ENNReal.coe_lt_top
    haveI : IsFiniteMeasure (volume.restrict (Metric.ball (0 : ℂ) r)) := ⟨by simpa using hvol_lt_top⟩
    -- First show `f_c(z) := logPos (2 R / ‖z - c‖)` is `IntegrableOn` and `f_c * f_{c'}` is `IntegrableOn` on `ball 0 r`,
    -- with `∫_{ball 0 r} f_c² ≤ 2 π R²`!
    let fc : ℂ → ℂ → ℝ := fun c z => logPos (2 * R / ‖z - c‖)
    have hfc_sq_le : ∀ c : ℂ, (∫ z in Metric.ball (0 : ℂ) r, (fc c z) ^ 2) ≤ 2 * Real.pi * R ^ 2 := fun c => by
      have h1 := integral_ball_logPos_sq_le c hr_pos (show 0 < 2 * R by positivity)
      linarith
    -- Since `(logNeg ‖P'(z)‖)² ≤ (A₀ + ∑_{c ∈ Sin} fc c z)²` and `A₀ ≥ 0`, `fc ≥ 0`,
    -- expand `(A₀ + ∑_{c ∈ Sin} fc c z)² = A₀² + 2 A₀ ∑ fc + ∑_i ∑_j fc_i fc_j` and bound termwise!
    have hfc_int2 : ∀ c : ℂ, IntegrableOn (fun z => (fc c z) ^ 2) (Metric.ball (0 : ℂ) r) volume := by
      intro c
      -- Reuse `integral_ball_logPos_sq_le` proof? Better: `fc c` is measurable and `∫ (fc c)² < ∞`?
      -- Wait: if `∫ (fc c)²` were `0` by junk value, we need actual `IntegrableOn`!
      -- Let's prove `IntegrableOn (fun z => (fc c z) ^ 2) (ball 0 r)` cleanly via `MemLp` or direct `lintegral`!
      have hmeas : Measurable (fun z => (fc c z) ^ 2) := by
        unfold fc logPos
        exact (measurable_const.max (Real.measurable_log.comp
          (measurable_const.div (continuous_norm.comp (continuous_id.sub continuous_const)).measurable))).pow_const 2
      refine ⟨hmeas.aestronglyMeasurable, ?_⟩
      -- Bound `lintegral` on `ball 0 r` by `lintegral` on `ball c (2 R)`!
      -- Actually, simpler: `ball 0 r ⊆ ball c (3 R)` when `c ∈ Sin`? Even without `c ∈ Sin`, `fc c = 0` outside `ball c (2 R)`!
      -- Wait: we can bound `fc c z ^ 2 ≤ (2 R / ‖z - c‖) ^ (1/2)`? No, `log(u)² ≤ 16 * u^(1/2)` for all `u ≥ 1`!
      -- OH!! `(log u)² ≤ 16 √u` for ALL `u ≥ 1` (`log(u^(1/4)) ≤ u^(1/4)` → `log u ≤ 4 u^(1/4)` → `(log u)² ≤ 16 u^(1/2)`),
      -- and `‖z - c‖^(-1/2)` is trivially integrable on any ball in `ℝ²` (`∫_0^s ρ * ρ^(-1/2) dρ = (2/3) s^(3/2) < ∞`)!!
      -- Let's check: we ALREADY know `HasFiniteIntegral` from `‖·‖^(-1/2)` on `ball c (2 R)` in 8 lines!
      have hdom : ∀ z : ℂ, (fc c z) ^ 2 ≤ 16 * (2 * R) ^ (1 / 2 : ℝ) *
          (Metric.ball c (2 * R)).indicator (fun w => ‖w - c‖ ^ (-(1 / 2 : ℝ))) z := by
        intro z
        by_cases hz : z ∈ Metric.ball c (2 * R)
        · rw [Set.indicator_of_mem hz]
          by_cases hzc : z = c
          · simp [hzc, fc, logPos]
          · have hpos : 0 < ‖z - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzc)
            have hlt : ‖z - c‖ < 2 * R := by simpa [mem_ball, dist_eq_norm] using hz
            have hu1 : 1 ≤ 2 * R / ‖z - c‖ := (one_le_div hpos).mpr hlt.le
            have h2R_pos : 0 < 2 * R := by linarith
            have hlog_le : Real.log (2 * R / ‖z - c‖) ≤ 4 * (2 * R / ‖z - c‖) ^ (1 / 4 : ℝ) := by
              have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (div_pos h2R_pos hpos) (1 / 4 : ℝ))
              rw [Real.log_rpow (div_pos h2R_pos hpos)] at h1; linarith
            have hsq : (Real.log (2 * R / ‖z - c‖)) ^ 2 ≤ 16 * (2 * R / ‖z - c‖) ^ (1 / 2 : ℝ) := by
              have h1 := pow_le_pow_left₀ (Real.log_nonneg hu1) hlog_le 2
              rw [mul_pow, ← Real.rpow_natCast ((2 * R / ‖z - c‖) ^ (1 / 4 : ℝ)) 2,
                ← Real.rpow_mul (div_pos h2R_pos hpos).le] at h1
              norm_num at h1; exact h1
            have hrpow : (2 * R / ‖z - c‖) ^ (1 / 2 : ℝ) = (2 * R) ^ (1 / 2 : ℝ) * ‖z - c‖ ^ (-(1 / 2 : ℝ)) := by
              rw [Real.div_rpow h2R_pos.le hpos.le, Real.rpow_neg hpos.le, div_eq_mul_inv]
            dsimp [fc, logPos]; rw [max_eq_right (Real.log_nonneg hu1)]; rw [hrpow] at hsq; linarith
        · rw [Set.indicator_of_notMem hz, mul_zero]
          have hge : 2 * R ≤ ‖z - c‖ := not_lt.mp (by simpa [mem_ball, dist_eq_norm] using hz)
          have hle1 : 2 * R / ‖z - c‖ ≤ 1 := (div_le_one (lt_of_lt_of_le (by positivity) hge)).mpr hge
          simp [fc, logPos, max_eq_left (Real.log_nonpos (by positivity) hle1)]
      have hint_rpow : IntegrableOn (fun w : ℂ => ‖w - c‖ ^ (-(1 / 2 : ℝ))) (Metric.ball c (2 * R)) volume := by
        -- Shift to `0` and use Mathlib's `integrableOn_norm_rpow_ball` or polar coords!
        have hshift : IntegrableOn (fun w : ℂ => ‖w‖ ^ (-(1 / 2 : ℝ))) (Metric.ball (0 : ℂ) (2 * R)) volume := by
          have hfin : (∫⁻ w in Metric.ball (0 : ℂ) (2 * R), ‖‖w‖ ^ (-(1 / 2 : ℝ))‖ₑ) < ⊤ := by
            rw [← lintegral_indicator isOpen_ball.measurableSet, ← Complex.lintegral_comp_polarCoord_symm]
            have hle : (∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 *
                (Metric.ball (0 : ℂ) (2 * R)).indicator (fun w => ‖‖w‖ ^ (-(1 / 2 : ℝ))‖ₑ) (Complex.polarCoord.symm p)) ≤
                ENNReal.ofReal (2 * Real.pi * (2 * R) ^ (3 / 2 : ℝ)) := by
              have hpt : ∀ p ∈ polarCoord.target, ENNReal.ofReal p.1 *
                  (Metric.ball (0 : ℂ) (2 * R)).indicator (fun w => ‖‖w‖ ^ (-(1 / 2 : ℝ))‖ₑ) (Complex.polarCoord.symm p) ≤
                  (Set.Ioo 0 (2 * R) ×ˢ Set.Ioo (-Real.pi) Real.pi).indicator
                    (fun _ => ENNReal.ofReal ((2 * R) ^ (1 / 2 : ℝ))) p := by
                rintro ⟨ρ, θ⟩ ⟨hρ0, hθ⟩
                have hnorm : ‖Complex.polarCoord.symm (ρ, θ)‖ = ρ := by rw [Complex.norm_polarCoord_symm, abs_of_pos hρ0]
                by_cases hρ2R : ρ < 2 * R
                · have hmem1 : Complex.polarCoord.symm (ρ, θ) ∈ Metric.ball (0 : ℂ) (2 * R) := by
                    rw [mem_ball_zero_iff, hnorm]; exact hρ2R
                  have hmem2 : (ρ, θ) ∈ Set.Ioo 0 (2 * R) ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨⟨hρ0, hρ2R⟩, hθ⟩
                  rw [Set.indicator_of_mem hmem1, Set.indicator_of_mem hmem2, hnorm,
                    Real.enorm_eq_ofReal (Real.rpow_nonneg hρ0.le _), ← ENNReal.ofReal_mul hρ0.le]
                  apply ENNReal.ofReal_le_ofReal
                  have hprod : ρ * ρ ^ (-(1 / 2 : ℝ)) = ρ ^ (1 / 2 : ℝ) := by
                    conv_lhs => arg 1; rw [← Real.rpow_one ρ]
                    rw [← Real.rpow_add hρ0]; norm_num
                  rw [hprod]; exact Real.rpow_le_rpow hρ0.le hρ2R.le (by norm_num)
                · have hnot1 : Complex.polarCoord.symm (ρ, θ) ∉ Metric.ball (0 : ℂ) (2 * R) := by
                    rw [mem_ball_zero_iff, hnorm]; exact hρ2R
                  rw [Set.indicator_of_notMem hnot1, mul_zero]; exact bot_le
              have hptgt : polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := rfl
              rw [hptgt]
              refine (setLIntegral_mono' (measurableSet_Ioi.prod measurableSet_Ioo) hpt).trans ?_
              rw [setLIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
                Set.inter_eq_left.mpr (Set.prod_mono (fun _ h => h.1) Subset.rfl),
                setLIntegral_const, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
                sub_zero, sub_neg_eq_add, ← two_mul, ← ENNReal.ofReal_mul (by positivity),
                ← ENNReal.ofReal_mul (by positivity)]
              apply ENNReal.ofReal_le_ofReal
              have : (2 * R) ^ (1 / 2 : ℝ) * (2 * R * (2 * Real.pi)) = 2 * Real.pi * (2 * R) ^ (3 / 2 : ℝ) := by
                have h32 : (2 * R) ^ (1 / 2 : ℝ) * (2 * R) = (2 * R) ^ (3 / 2 : ℝ) := by
                  conv_lhs => arg 2; rw [← Real.rpow_one (2 * R)]
                  rw [← Real.rpow_add (by positivity : 0 < 2 * R)]; norm_num
                linear_combination 2 * Real.pi * h32
              linarith
            exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top
          exact ⟨(continuous_norm.measurable.pow_const _).aestronglyMeasurable, hfin⟩
        have h1 : Integrable ((Metric.ball (0 : ℂ) (2 * R)).indicator (fun w : ℂ => ‖w‖ ^ (-(1 / 2 : ℝ)))) volume :=
          (integrable_indicator_iff isOpen_ball.measurableSet).mpr hshift
        have h2 := h1.comp_sub_right c
        have heq : (fun z => (Metric.ball (0 : ℂ) (2 * R)).indicator (fun w : ℂ => ‖w‖ ^ (-(1 / 2 : ℝ))) (z - c)) =
            (Metric.ball c (2 * R)).indicator (fun w : ℂ => ‖w - c‖ ^ (-(1 / 2 : ℝ))) := by
          ext z; by_cases hz : z ∈ Metric.ball c (2 * R)
          · have hz' : z - c ∈ Metric.ball (0 : ℂ) (2 * R) := by simpa [mem_ball, dist_eq_norm] using hz
            rw [Set.indicator_of_mem hz', Set.indicator_of_mem hz]
          · have hz' : z - c ∉ Metric.ball (0 : ℂ) (2 * R) := by simpa [mem_ball, dist_eq_norm] using hz
            rw [Set.indicator_of_notMem hz', Set.indicator_of_notMem hz]
        exact (integrable_indicator_iff isOpen_ball.measurableSet).mp (heq ▸ h2)
      have hdom_int : Integrable (fun z => 16 * (2 * R) ^ (1 / 2 : ℝ) *
          (Metric.ball c (2 * R)).indicator (fun w => ‖w - c‖ ^ (-(1 / 2 : ℝ))) z) volume :=
        (hint_rpow.integrable_indicator isOpen_ball.measurableSet).const_mul _
      exact (hdom_int.mono' (hmeas.aestronglyMeasurable) (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hdom z)).integrableOn.2
    -- Use `MemLp (fc c) 2` (`L²` triangle inequality!) to bound `‖A₀ + ∑_{c ∈ Sin} fc c‖_{L²(ball 0 r)}`!
    have hfc_lp : ∀ c : ℂ, MemLp (fc c) 2 (volume.restrict (Metric.ball (0 : ℂ) r)) := fun c => by
      rw [memLp_two_iff_integrable_sq (by
        unfold fc logPos
        exact (measurable_const.max (Real.measurable_log.comp
          (measurable_const.div (continuous_norm.comp (continuous_id.sub continuous_const)).measurable))).aestronglyMeasurable)]
      exact hfc_int2 c
    have hfc_int1 : ∀ c : ℂ, IntegrableOn (fc c) (Metric.ball (0 : ℂ) r) volume := fun c =>
      (hfc_lp c).integrable one_le_two
    have hfc_prod_int : ∀ c₁ c₂ : ℂ, IntegrableOn (fun z => fc c₁ z * fc c₂ z) (Metric.ball (0 : ℂ) r) volume := fun c₁ c₂ =>
      (hfc_lp c₁).integrable_mul (hfc_lp c₂)
    -- Cauchy–Schwarz on `∫ fc c₁ * fc c₂ ≤ 2 π R²` and `∫ fc c ≤ √(vol * 2 π R²)`!
    have hcs_prod : ∀ c₁ c₂ : ℂ, (∫ z in Metric.ball (0 : ℂ) r, fc c₁ z * fc c₂ z) ≤ 2 * Real.pi * R ^ 2 := by
      intro c₁ c₂
      have hpt : ∀ z, fc c₁ z * fc c₂ z ≤ ((fc c₁ z) ^ 2 + (fc c₂ z) ^ 2) / 2 := fun z => by
        nlinarith [sq_nonneg (fc c₁ z - fc c₂ z)]
      have h1 := setIntegral_mono_on (hfc_prod_int c₁ c₂)
        (show IntegrableOn (fun z => ((fc c₁ z) ^ 2 + (fc c₂ z) ^ 2) / 2) (Metric.ball (0 : ℂ) r) volume from
          ((hfc_int2 c₁).add (hfc_int2 c₂)).div_const 2) isOpen_ball.measurableSet (fun z _ => hpt z)
      rw [integral_div, integral_add (hfc_int2 c₁) (hfc_int2 c₂)] at h1
      linarith [hfc_sq_le c₁, hfc_sq_le c₂]
    have hcs_single : ∀ c : ℂ, (∫ z in Metric.ball (0 : ℂ) r, fc c z) ≤
        Real.sqrt vol * Real.sqrt (2 * Real.pi * R ^ 2) := by
      intro c
      set B := Real.sqrt (2 * Real.pi * R ^ 2)
      set V := Real.sqrt vol
      have hB_pos : 0 < B := Real.sqrt_pos.mpr (by positivity)
      have hV_pos : 0 < V := Real.sqrt_pos.mpr hvol_pos
      have hpt : ∀ z, fc c z ≤ (B / (2 * V)) + (V / (2 * B)) * (fc c z) ^ 2 := fun z => by
        have hsq : 0 ≤ (Real.sqrt (B / (2 * V)) - Real.sqrt (V / (2 * B)) * fc c z) ^ 2 := sq_nonneg _
        have hprod : Real.sqrt (B / (2 * V)) * Real.sqrt (V / (2 * B)) = 1 / 2 := by
          rw [← Real.sqrt_mul (by positivity)]
          have : B / (2 * V) * (V / (2 * B)) = (1 / 2) ^ 2 := by field_simp [hB_pos.ne', hV_pos.ne']
          rw [this, Real.sqrt_sq (by norm_num)]
        have h1 : Real.sqrt (B / (2 * V)) ^ 2 = B / (2 * V) := Real.sq_sqrt (by positivity)
        have h2 : Real.sqrt (V / (2 * B)) ^ 2 = V / (2 * B) := Real.sq_sqrt (by positivity)
        have hexp : (Real.sqrt (B / (2 * V)) - Real.sqrt (V / (2 * B)) * fc c z) ^ 2 =
            B / (2 * V) - fc c z + (V / (2 * B)) * (fc c z) ^ 2 := by
          linear_combination h1 + (fc c z) ^ 2 * h2 - 2 * fc c z * hprod
        linarith
      have hc_int : IntegrableOn (fun _ : ℂ => B / (2 * V)) (Metric.ball (0 : ℂ) r) volume :=
        integrableOn_const hvol_lt_top.ne
      have h1 := setIntegral_mono_on (hfc_int1 c)
        (show IntegrableOn (fun z => (B / (2 * V)) + (V / (2 * B)) * (fc c z) ^ 2) (Metric.ball (0 : ℂ) r) volume from
          hc_int.add ((hfc_int2 c).const_mul _))
        isOpen_ball.measurableSet (fun z _ => hpt z)
      rw [integral_add hc_int ((hfc_int2 c).const_mul _),
        setIntegral_const, smul_eq_mul, hvol_eq, integral_const_mul] at h1
      have hV2 : V ^ 2 = vol := Real.sq_sqrt hvol_pos.le
      have hB2 : B ^ 2 = 2 * Real.pi * R ^ 2 := Real.sq_sqrt (by positivity)
      have hstep : vol * (B / (2 * V)) + (V / (2 * B)) * (2 * Real.pi * R ^ 2) = V * B := by
        rw [← hV2, ← hB2]; field_simp [hV_pos.ne', hB_pos.ne']; ring
      have h2 := mul_le_mul_of_nonneg_left (hfc_sq_le c) (show (0 : ℝ) ≤ V / (2 * B) by positivity)
      linarith
    -- Now integrate `(A₀ + ∑_{c ∈ Sin} fc c z)²` over `ball 0 r`!
    have hsum_lp : MemLp (fun z => (Sin.map (fun c => fc c z)).sum) 2 (volume.restrict (Metric.ball (0 : ℂ) r)) := by
      have hind : ∀ M : Multiset ℂ, MemLp (fun z => (M.map (fun c => fc c z)).sum) 2
          (volume.restrict (Metric.ball (0 : ℂ) r)) := by
        intro M; induction M using Multiset.induction_on with
        | empty => simpa using (memLp_const (0 : ℝ))
        | cons a M ih => simpa [Pi.add_def] using (hfc_lp a).add ih
      exact hind Sin
    have hrhs_int : IntegrableOn (fun z => (A₀ + (Sin.map (fun c => fc c z)).sum) ^ 2)
        (Metric.ball (0 : ℂ) r) volume :=
      (memLp_two_iff_integrable_sq ((memLp_const A₀).add hsum_lp).aestronglyMeasurable).mp
        ((memLp_const A₀).add hsum_lp)
    have hlhs_int : IntegrableOn (fun z => (logNeg ‖P_poly.derivative.eval z‖) ^ 2)
        (Metric.ball (0 : ℂ) r) volume := by
      have hmeas : AEStronglyMeasurable (fun z => (logNeg ‖P_poly.derivative.eval z‖) ^ 2)
          (volume.restrict (Metric.ball (0 : ℂ) r)) := by
        unfold logNeg
        exact ((measurable_const.max (Real.measurable_log.comp
          (continuous_norm.comp P_poly.derivative.continuous).measurable).neg).pow_const 2).aestronglyMeasurable
      refine hrhs_int.mono' hmeas ?_
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with z hz
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (le_max_left _ _) (hpt_le z hz) 2
    have hmono := setIntegral_mono_on hlhs_int hrhs_int isOpen_ball.measurableSet (fun z hz =>
      pow_le_pow_left₀ (le_max_left _ _) (hpt_le z hz) 2)
    -- Bound `∫ (A₀ + ∑_{c ∈ Sin} fc c)² ≤ (A₀ √vol + Sin.card * √(2 π R²))²`!
    have hexpand : (∫ z in Metric.ball (0 : ℂ) r, (A₀ + (Sin.map (fun c => fc c z)).sum) ^ 2) ≤
        (A₀ * Real.sqrt vol + (Sin.card : ℝ) * Real.sqrt (2 * Real.pi * R ^ 2)) ^ 2 := by
      have h1 : ∀ M : Multiset ℂ,
          (∫ z in Metric.ball (0 : ℂ) r, (M.map (fun c => fc c z)).sum) ≤
            (M.card : ℝ) * (Real.sqrt vol * Real.sqrt (2 * Real.pi * R ^ 2)) := by
        intro M; induction M using Multiset.induction_on with
        | empty => simp
        | cons a M ih =>
          have hM_int : IntegrableOn (fun z => (M.map (fun c => fc c z)).sum) (Metric.ball (0 : ℂ) r) volume := by
            have hind : ∀ N : Multiset ℂ, IntegrableOn (fun z => (N.map (fun c => fc c z)).sum)
                (Metric.ball (0 : ℂ) r) volume := by
              intro N; induction N using Multiset.induction_on with
              | empty => simp
              | cons b N ihN => simpa [Pi.add_def] using (hfc_int1 b).add ihN
            exact hind M
          simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
          rw [integral_add (hfc_int1 a) hM_int]
          linarith [hcs_single a]
      have h2 : ∀ M : Multiset ℂ,
          (∫ z in Metric.ball (0 : ℂ) r, ((M.map (fun c => fc c z)).sum) ^ 2) ≤
            ((M.card : ℝ) ^ 2) * (2 * Real.pi * R ^ 2) := by
        intro M; induction M using Multiset.induction_on with
        | empty => simp
        | cons a M ih =>
          have hM_lp : MemLp (fun z => (M.map (fun c => fc c z)).sum) 2 (volume.restrict (Metric.ball (0 : ℂ) r)) := by
            have hind : ∀ N : Multiset ℂ, MemLp (fun z => (N.map (fun c => fc c z)).sum) 2
                (volume.restrict (Metric.ball (0 : ℂ) r)) := by
              intro N; induction N using Multiset.induction_on with
              | empty => simpa using (memLp_const (0 : ℝ))
              | cons b N ihN => simpa [Pi.add_def] using (hfc_lp b).add ihN
            exact hind M
          have hM2_int : IntegrableOn (fun z => ((M.map (fun c => fc c z)).sum) ^ 2) (Metric.ball (0 : ℂ) r) volume :=
            (memLp_two_iff_integrable_sq hM_lp.aestronglyMeasurable).mp hM_lp
          have hcross_int : IntegrableOn (fun z => fc a z * (M.map (fun c => fc c z)).sum) (Metric.ball (0 : ℂ) r) volume :=
            (hfc_lp a).integrable_mul hM_lp
          have hcross_le : (∫ z in Metric.ball (0 : ℂ) r, fc a z * (M.map (fun c => fc c z)).sum) ≤
              (M.card : ℝ) * (2 * Real.pi * R ^ 2) := by
            have hind : ∀ N : Multiset ℂ,
                (∫ z in Metric.ball (0 : ℂ) r, fc a z * (N.map (fun c => fc c z)).sum) ≤
                  (N.card : ℝ) * (2 * Real.pi * R ^ 2) := by
              intro N; induction N using Multiset.induction_on with
              | empty => simp
              | cons b N ihN =>
                have hN_lp : MemLp (fun z => (N.map (fun c => fc c z)).sum) 2 (volume.restrict (Metric.ball (0 : ℂ) r)) := by
                  have h' : ∀ K : Multiset ℂ, MemLp (fun z => (K.map (fun c => fc c z)).sum) 2
                      (volume.restrict (Metric.ball (0 : ℂ) r)) := by
                    intro K; induction K using Multiset.induction_on with
                    | empty => simpa using (memLp_const (0 : ℝ))
                    | cons c K ihK => simpa [Pi.add_def] using (hfc_lp c).add ihK
                  exact h' N
                simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one, mul_add]
                have hN_prod : IntegrableOn (fun z => fc a z * (N.map (fun c => fc c z)).sum) (Metric.ball (0 : ℂ) r) volume :=
                  (hfc_lp a).integrable_mul hN_lp
                rw [integral_add (hfc_prod_int a b) hN_prod]
                linarith [hcs_prod a b]
            exact hind M
          simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
          have hsq_eq : (fun z => (fc a z + (M.map (fun c => fc c z)).sum) ^ 2) =
              fun z => (fc a z) ^ 2 + 2 * (fc a z * (M.map (fun c => fc c z)).sum) +
                ((M.map (fun c => fc c z)).sum) ^ 2 := by ext z; ring
          have h12_int : IntegrableOn (fun z => (fc a z) ^ 2 + 2 * (fc a z * (M.map (fun c => fc c z)).sum))
              (Metric.ball (0 : ℂ) r) volume := (hfc_int2 a).add (hcross_int.const_mul 2)
          rw [hsq_eq, integral_add h12_int hM2_int,
            integral_add (hfc_int2 a) (hcross_int.const_mul 2), integral_const_mul]
          linarith [hfc_sq_le a]
      have hSin1 : IntegrableOn (fun z => (Sin.map (fun c => fc c z)).sum) (Metric.ball (0 : ℂ) r) volume :=
        hsum_lp.integrable one_le_two
      have hSin2 : IntegrableOn (fun z => ((Sin.map (fun c => fc c z)).sum) ^ 2) (Metric.ball (0 : ℂ) r) volume :=
        (memLp_two_iff_integrable_sq hsum_lp.aestronglyMeasurable).mp hsum_lp
      have hsq_eq : (fun z => (A₀ + (Sin.map (fun c => fc c z)).sum) ^ 2) =
          fun z => A₀ ^ 2 + (2 * A₀) * (Sin.map (fun c => fc c z)).sum +
            ((Sin.map (fun c => fc c z)).sum) ^ 2 := by ext z; ring
      have hA_int : IntegrableOn (fun _ : ℂ => A₀ ^ 2) (Metric.ball (0 : ℂ) r) volume :=
        integrableOn_const hvol_lt_top.ne
      have hA1_int : IntegrableOn (fun z => A₀ ^ 2 + (2 * A₀) * (Sin.map (fun c => fc c z)).sum)
          (Metric.ball (0 : ℂ) r) volume := hA_int.add (hSin1.const_mul _)
      rw [hsq_eq, integral_add hA1_int hSin2,
        integral_add hA_int (hSin1.const_mul _),
        setIntegral_const, smul_eq_mul, hvol_eq, integral_const_mul]
      have hV2 : Real.sqrt vol ^ 2 = vol := Real.sq_sqrt hvol_pos.le
      have hB2 : Real.sqrt (2 * Real.pi * R ^ 2) ^ 2 = 2 * Real.pi * R ^ 2 := Real.sq_sqrt (by positivity)
      have hm1 := mul_le_mul_of_nonneg_left (h1 Sin) (show (0 : ℝ) ≤ 2 * A₀ by positivity)
      have hm2 := h2 Sin
      nlinarith
    -- Finally divide by `vol = π r²` (`r ≥ R / 16` → `2 π R² / vol ≤ 512 < 23²`!)
    have hcard_Sin : (Sin.card : ℝ) ≤ C * Real.sqrt ((d : ℝ) * (2 * R)) := hcount (2 * R) (by positivity)
    have hratio : Real.sqrt (2 * Real.pi * R ^ 2) / Real.sqrt vol ≤ 23 := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hvol_pos), Real.sqrt_le_left (by positivity)]
      rw [mul_pow, Real.sq_sqrt hvol_pos.le]
      have hr2 : (R / 16) ^ 2 ≤ r ^ 2 := by nlinarith
      dsimp [vol]; nlinarith [Real.pi_pos]
    have hA_plus : A₀ + (Sin.card : ℝ) * (Real.sqrt (2 * Real.pi * R ^ 2) / Real.sqrt vol) ≤
        50 * C * Real.sqrt ((d : ℝ) * R) := by
      have hrt2 : Real.sqrt ((d : ℝ) * (2 * R)) ≤ (3 / 2 : ℝ) * Real.sqrt ((d : ℝ) * R) := by
        have hrew : (d : ℝ) * (2 * R) = 2 * ((d : ℝ) * R) := by ring
        rw [hrew, Real.sqrt_mul (by norm_num)]
        have : Real.sqrt 2 ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
        exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
      have h1 : (Sin.card : ℝ) * (Real.sqrt (2 * Real.pi * R ^ 2) / Real.sqrt vol) ≤
          (C * ((3 / 2 : ℝ) * Real.sqrt ((d : ℝ) * R))) * 23 :=
        mul_le_mul (hcard_Sin.trans (mul_le_mul_of_nonneg_left hrt2 hC)) hratio (by positivity) (by positivity)
      have hnn : 0 ≤ C * Real.sqrt ((d : ℝ) * R) := by positivity
      dsimp [A₀]; linarith
    have hfinal : vol⁻¹ * ∫ z in Metric.ball (0 : ℂ) r, (logNeg ‖P_poly.derivative.eval z‖) ^ 2 ≤
        (50 * C * Real.sqrt ((d : ℝ) * R)) ^ 2 := by
      have hdiv : vol⁻¹ * (A₀ * Real.sqrt vol + (Sin.card : ℝ) * Real.sqrt (2 * Real.pi * R ^ 2)) ^ 2 =
          (A₀ + (Sin.card : ℝ) * (Real.sqrt (2 * Real.pi * R ^ 2) / Real.sqrt vol)) ^ 2 := by
        have hV2 : Real.sqrt vol ^ 2 = vol := Real.sq_sqrt hvol_pos.le
        have hVne : Real.sqrt vol ≠ 0 := (Real.sqrt_pos.mpr hvol_pos).ne'
        conv_lhs => arg 1; arg 1; rw [← hV2]
        field_simp [hVne]
      calc vol⁻¹ * ∫ z in Metric.ball (0 : ℂ) r, (logNeg ‖P_poly.derivative.eval z‖) ^ 2
          ≤ vol⁻¹ * (A₀ * Real.sqrt vol + (Sin.card : ℝ) * Real.sqrt (2 * Real.pi * R ^ 2)) ^ 2 :=
            mul_le_mul_of_nonneg_left (hmono.trans hexpand) (inv_nonneg.mpr hvol_pos.le)
        _ = (A₀ + (Sin.card : ℝ) * (Real.sqrt (2 * Real.pi * R ^ 2) / Real.sqrt vol)) ^ 2 := hdiv
        _ ≤ (50 * C * Real.sqrt ((d : ℝ) * R)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hA_plus 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hfinal
    linarith

end DualSmale.Proofs
end
end
