/-
DualSmale — sharp finite Blaschke hyperbolic-derivative and critical-product bounds (Lemma 2.3).
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import DualSmale.Defs.Basic
public import DualSmale.Proofs.Section2Extras
public import DualSmale.Proofs.Section2And3Deep
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

noncomputable section

namespace DualSmale.Proofs

open DualSmale Polynomial Filter Set
open scoped Topology BigOperators Classical

/-! ### Part 1: Elementary Finite Blaschke Product Properties -/

private lemma blaschke_factor_one_sub_norm_sq (a z : ℂ) (hden : 1 - star a * z ≠ 0) :
    1 - ‖(z - a) / (1 - star a * z)‖ ^ 2 =
      (1 - ‖z‖ ^ 2) * ((1 - ‖a‖ ^ 2) / ‖1 - star a * z‖ ^ 2) := by
  have hden_pos : 0 < ‖1 - star a * z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hden)
  have hdiff : ‖1 - star a * z‖ ^ 2 - ‖z - a‖ ^ 2 = (1 - ‖z‖ ^ 2) * (1 - ‖a‖ ^ 2) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im]
    ring
  rw [norm_div, div_pow, one_sub_div (ne_of_gt hden_pos), hdiff]
  ring

private lemma blaschke_factor_den_ne_zero {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    1 - star a * z ≠ 0 := by
  intro h0
  have h1 : star a * z = 1 := (sub_eq_zero.mp h0).symm
  have hn := congr_arg norm h1
  rw [norm_mul, norm_star, norm_one] at hn
  have hmul : ‖a‖ * ‖z‖ < 1 := by
    calc
      ‖a‖ * ‖z‖ ≤ ‖a‖ * 1 := mul_le_mul_of_nonneg_left hz (norm_nonneg a)
      _ = ‖a‖ := mul_one _
      _ < 1 := ha
  linarith

private lemma blaschke_factor_norm_lt_one {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    ‖(z - a) / (1 - star a * z)‖ < 1 := by
  have hden : 1 - star a * z ≠ 0 := blaschke_factor_den_ne_zero ha (le_of_lt hz)
  have hid := blaschke_factor_one_sub_norm_sq a z hden
  have hpos : 0 < (1 - ‖z‖ ^ 2) * ((1 - ‖a‖ ^ 2) / ‖1 - star a * z‖ ^ 2) := by
    refine mul_pos (by nlinarith [norm_nonneg z]) (div_pos (by nlinarith [norm_nonneg a]) ?_)
    exact sq_pos_of_pos (norm_pos_iff.mpr hden)
  have hsq : ‖(z - a) / (1 - star a * z)‖ ^ 2 < 1 := by linarith
  nlinarith [norm_nonneg ((z - a) / (1 - star a * z))]

private lemma exists_radius_gt_one_blaschke {ι : Type*} (S : Finset ι)
    (a : ι → ℂ) (ha : ∀ k ∈ S, ‖a k‖ < 1) :
    ∃ R : ℝ, 1 < R ∧ ∀ k ∈ S, ∀ z ∈ Metric.ball (0 : ℂ) R, 1 - star (a k) * z ≠ 0 := by
  by_cases hS : S.Nonempty
  · obtain ⟨k₀, hk₀, hk₀_max⟩ := S.exists_max_image (fun k => ‖a k‖) hS
    set r : ℝ := ‖a k₀‖
    have hr0 : 0 ≤ r := norm_nonneg _
    have hr1 : r < 1 := ha k₀ hk₀
    set R : ℝ := 1 + (1 - r) / 2
    have hR1 : 1 < R := by dsimp [R]; linarith
    refine ⟨R, hR1, ?_⟩
    intro k hk z hz h0
    have h1 : star (a k) * z = 1 := (sub_eq_zero.mp h0).symm
    have hn := congr_arg norm h1
    rw [norm_mul, norm_star, norm_one] at hn
    have hzr : ‖z‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have hak : ‖a k‖ ≤ r := hk₀_max k hk
    have hmul : ‖a k‖ * ‖z‖ < 1 := by
      have hprod : r * R < 1 := by
        dsimp [R]
        nlinarith [hr0, hr1]
      calc
        ‖a k‖ * ‖z‖ ≤ r * ‖z‖ := mul_le_mul_of_nonneg_right hak (norm_nonneg z)
        _ ≤ r * R := mul_le_mul_of_nonneg_left (le_of_lt hzr) hr0
        _ < 1 := hprod
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    refine ⟨2, by norm_num, ?_⟩
    intro k hk
    simp [hS] at hk

private lemma blaschke_differentiableOn_ball {ι : Type*} (S : Finset ι)
    (lam : ℂ) (a : ι → ℂ) {R : ℝ}
    (hden : ∀ k ∈ S, ∀ z ∈ Metric.ball (0 : ℂ) R, 1 - star (a k) * z ≠ 0) :
    DifferentiableOn ℂ (fun z => lam * ∏ k ∈ S, (z - a k) / (1 - star (a k) * z))
      (Metric.ball 0 R) := by
  refine (differentiableOn_const lam).mul ?_
  refine DifferentiableOn.fun_finsetProd (fun k hk => ?_)
  refine (differentiableOn_id.sub (differentiableOn_const (a k))).div ?_ (hden k hk)
  exact (differentiableOn_const (1 : ℂ)).sub ((differentiableOn_const (star (a k))).mul differentiableOn_id)

private lemma blaschke_norm_le_one {ι : Type*} (S : Finset ι)
    (lam : ℂ) (hlam : ‖lam‖ = 1) (a : ι → ℂ) (ha : ∀ k ∈ S, ‖a k‖ < 1)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖lam * ∏ k ∈ S, (z - a k) / (1 - star (a k) * z)‖ ≤ 1 := by
  have hz1 : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  rw [norm_mul, hlam, one_mul, norm_prod]
  exact Finset.prod_le_one₀ (fun k _ => norm_nonneg _)
    (fun k hk => le_of_lt (blaschke_factor_norm_lt_one (ha k hk) hz1))

private lemma blaschke_norm_lt_one {ι : Type*} (S : Finset ι) (hS : S.Nonempty)
    (lam : ℂ) (hlam : ‖lam‖ = 1) (a : ι → ℂ) (ha : ∀ k ∈ S, ‖a k‖ < 1)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖lam * ∏ k ∈ S, (z - a k) / (1 - star (a k) * z)‖ < 1 := by
  have hz1 : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  rw [norm_mul, hlam, one_mul, norm_prod]
  rcases hS with ⟨k₀, hk₀⟩
  rw [← Finset.mul_prod_erase _ _ hk₀]
  have h1 : ‖(z - a k₀) / (1 - star (a k₀) * z)‖ < 1 :=
    blaschke_factor_norm_lt_one (ha k₀ hk₀) hz1
  have h2 : ∏ k ∈ S.erase k₀, ‖(z - a k) / (1 - star (a k) * z)‖ ≤ 1 :=
    Finset.prod_le_one₀ (fun k _ => norm_nonneg _)
      (fun k hk => le_of_lt (blaschke_factor_norm_lt_one (ha k (Finset.mem_of_mem_erase hk)) hz1))
  have hnn : 0 ≤ ‖(z - a k₀) / (1 - star (a k₀) * z)‖ := norm_nonneg _
  calc
    ‖(z - a k₀) / (1 - star (a k₀) * z)‖ * ∏ k ∈ S.erase k₀, ‖(z - a k) / (1 - star (a k) * z)‖
        ≤ ‖(z - a k₀) / (1 - star (a k₀) * z)‖ * 1 := mul_le_mul_of_nonneg_left h2 hnn
    _ = ‖(z - a k₀) / (1 - star (a k₀) * z)‖ := mul_one _
    _ < 1 := h1

private lemma exists_continuous_one_sub_prod_div {ι : Type*} (S : Finset ι)
    (c : ι → ℂ → ℝ) (hc : ∀ k ∈ S, ContinuousOn (c k) (Metric.closedBall 0 1)) :
    ∃ Q : ℂ → ℝ, ContinuousOn Q (Metric.closedBall 0 1) ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) 1,
        1 - ∏ k ∈ S, (1 - (1 - ‖z‖ ^ 2) * c k z) = (1 - ‖z‖ ^ 2) * Q z) ∧
      (∀ ζ ∈ Metric.sphere (0 : ℂ) 1, Q ζ = ∑ k ∈ S, c k ζ) := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => 0, continuousOn_const, fun z _ => by simp, fun ζ _ => by simp⟩
  | @insert j s hjs ih =>
    have hcs : ∀ k ∈ s, ContinuousOn (c k) (Metric.closedBall 0 1) :=
      fun k hk => hc k (Finset.mem_insert_of_mem hk)
    obtain ⟨Qs, hQs_cont, hQs_eq, hQs_sph⟩ := ih hcs
    have hcj : ContinuousOn (c j) (Metric.closedBall 0 1) := hc j (Finset.mem_insert_self j s)
    let Q : ℂ → ℝ := fun z =>
      c j z * (∏ k ∈ s, (1 - (1 - ‖z‖ ^ 2) * c k z)) + Qs z
    have hprod_cont : ContinuousOn (fun z : ℂ => ∏ k ∈ s, (1 - (1 - ‖z‖ ^ 2) * c k z))
        (Metric.closedBall 0 1) := by
      refine continuousOn_finset_prod s (fun k hk => ?_)
      have ht : ContinuousOn (fun z : ℂ => 1 - ‖z‖ ^ 2) (Metric.closedBall 0 1) :=
        continuousOn_const.sub ((continuous_norm.pow 2).continuousOn)
      exact continuousOn_const.sub (ht.mul (hcs k hk))
    refine ⟨Q, (hcj.mul hprod_cont).add hQs_cont, ?_, ?_⟩
    · intro z hz
      rw [Finset.prod_insert hjs]
      have hs := hQs_eq z hz
      dsimp [Q]
      linarith [mul_add (1 - ‖z‖ ^ 2) (c j z * ∏ k ∈ s, (1 - (1 - ‖z‖ ^ 2) * c k z)) (Qs z)]
    · intro ζ hζ
      have hζ1 : ‖ζ‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hζ
      dsimp [Q]
      rw [Finset.sum_insert hjs, hQs_sph ζ hζ]
      have hp1 : ∏ k ∈ s, (1 - (1 - ‖ζ‖ ^ 2) * c k ζ) = 1 := by
        apply Finset.prod_eq_one
        intro k _
        rw [hζ1]
        ring
      rw [hp1, mul_one]

/-! ### Part 2: Schwarz–Pick Derivative Inequality on `𝔻` -/

private lemma schwarz_pick_deriv {f : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hf_maps : MapsTo f (Metric.ball 0 1) (Metric.closedBall 0 1))
    {z₀ : ℂ} (hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 1) :
    ‖deriv f z₀‖ ≤ (1 - ‖f z₀‖ ^ 2) / (1 - ‖z₀‖ ^ 2) := by
  have hz₀1 : ‖z₀‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz₀
  have hfz₀_le : ‖f z₀‖ ≤ 1 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hf_maps hz₀
  rcases eq_or_lt_of_le hfz₀_le with hfz₀_eq | hfz₀_lt
  · have hmax : IsMaxOn (norm ∘ f) (Metric.ball (0 : ℂ) 1) z₀ := by
      intro u hu
      simp only [Function.comp_apply, hfz₀_eq]
      simpa [Metric.mem_closedBall, dist_zero_right] using hf_maps hu
    have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
      (convex_ball (0 : ℂ) 1).isPreconnected Metric.isOpen_ball hf_diff hz₀ hmax
    have hderiv0 : deriv f z₀ = 0 := by
      have hev : f =ᶠ[𝓝 z₀] fun _ => f z₀ :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz₀) hconst
      rw [hev.deriv_eq, deriv_const]
    rw [hderiv0, norm_zero, hfz₀_eq]
    simp
  · set w₀ : ℂ := f z₀
    set φ : ℂ → ℂ := fun u => (u + z₀) / (1 + star z₀ * u)
    set ψ : ℂ → ℂ := fun v => (v - w₀) / (1 - star w₀ * v)
    set F : ℂ → ℂ := fun u => ψ (f (φ u))
    have hφ_den : ∀ u ∈ Metric.ball (0 : ℂ) 1, 1 + star z₀ * u ≠ 0 := by
      intro u hu
      have hu1 : ‖u‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hu
      have hneg : 1 - star (-z₀) * u ≠ 0 :=
        blaschke_factor_den_ne_zero (by simpa using hz₀1) (le_of_lt hu1)
      simpa [star_neg, neg_mul, sub_neg_eq_add] using hneg
    have hφ_maps : MapsTo φ (Metric.ball 0 1) (Metric.ball 0 1) := by
      intro u hu
      have hu1 : ‖u‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hu
      rw [Metric.mem_ball, dist_zero_right]
      have hlt := blaschke_factor_norm_lt_one (a := -z₀) (z := u) (by simpa using hz₀1) hu1
      simpa [φ, sub_neg_eq_add, star_neg, neg_mul] using hlt
    have hψ_den : ∀ v ∈ Metric.closedBall (0 : ℂ) 1, 1 - star w₀ * v ≠ 0 := fun v hv =>
      blaschke_factor_den_ne_zero hfz₀_lt (by simpa [Metric.mem_closedBall, dist_zero_right] using hv)
    have hψ_maps : MapsTo ψ (Metric.closedBall 0 1) (Metric.closedBall 0 1) := by
      intro v hv
      rw [Metric.mem_closedBall, dist_zero_right] at hv ⊢
      have hden := blaschke_factor_den_ne_zero hfz₀_lt hv
      have hid := blaschke_factor_one_sub_norm_sq w₀ v hden
      have hnn : 0 ≤ (1 - ‖v‖ ^ 2) * ((1 - ‖w₀‖ ^ 2) / ‖1 - star w₀ * v‖ ^ 2) :=
        mul_nonneg (by nlinarith [norm_nonneg v]) (div_nonneg (by nlinarith [norm_nonneg w₀]) (sq_nonneg _))
      have hsq : ‖ψ v‖ ^ 2 ≤ 1 := by change ‖(v - w₀) / (1 - star w₀ * v)‖ ^ 2 ≤ 1; linarith
      nlinarith [norm_nonneg (ψ v)]
    have hφ_diff : DifferentiableOn ℂ φ (Metric.ball 0 1) := by
      refine (differentiableOn_id.add (differentiableOn_const z₀)).div ?_ hφ_den
      exact (differentiableOn_const (1 : ℂ)).add ((differentiableOn_const (star z₀)).mul differentiableOn_id)
    have hψ_diff : DifferentiableOn ℂ ψ (Metric.closedBall 0 1) := by
      refine (differentiableOn_id.sub (differentiableOn_const w₀)).div ?_ hψ_den
      exact (differentiableOn_const (1 : ℂ)).sub ((differentiableOn_const (star w₀)).mul differentiableOn_id)
    have hF_diff : DifferentiableOn ℂ F (Metric.ball 0 1) :=
      hψ_diff.comp (hf_diff.comp hφ_diff hφ_maps) (fun u hu => hf_maps (hφ_maps hu))
    have hF_maps : MapsTo F (Metric.ball 0 1) (Metric.closedBall 0 1) :=
      fun u hu => hψ_maps (hf_maps (hφ_maps hu))
    have hφ0 : φ 0 = z₀ := by simp [φ]
    have hF0 : F 0 = 0 := by simp [F, ψ, hφ0, w₀]
    have hnormF' : ‖deriv F 0‖ ≤ 1 :=
      Complex.norm_deriv_le_one_of_mapsTo_ball hF_diff (by simpa [hF0] using hF_maps) zero_lt_one
    have hφ_at : HasDerivAt φ (1 - star z₀ * z₀) 0 := by
      have h1 : HasDerivAt (fun u : ℂ => u + z₀) 1 0 := (hasDerivAt_id (0 : ℂ)).add_const z₀
      have h2 : HasDerivAt (fun u : ℂ => 1 + star z₀ * u) (star z₀) 0 := by
        simpa [mul_one] using ((hasDerivAt_id (0 : ℂ)).const_mul (star z₀)).const_add (1 : ℂ)
      have hq := h1.div h2 (by simp)
      convert hq using 1
      ring
    have hf_at : HasDerivAt f (deriv f z₀) z₀ :=
      (hf_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hz₀)).hasDerivAt
    have hψ_at : HasDerivAt ψ ((1 - star w₀ * w₀)⁻¹) w₀ := by
      have hden_w₀ : 1 - star w₀ * w₀ ≠ 0 :=
        hψ_den w₀ (by simpa [Metric.mem_closedBall, dist_zero_right] using hfz₀_le)
      have h1 : HasDerivAt (fun v : ℂ => v - w₀) 1 w₀ := (hasDerivAt_id w₀).sub_const w₀
      have h2 : HasDerivAt (fun v : ℂ => 1 - star w₀ * v) (-star w₀) w₀ := by
        simpa [mul_one] using HasDerivAt.const_sub (1 : ℂ) ((hasDerivAt_id w₀).const_mul (star w₀))
      have hq := h1.div h2 hden_w₀
      convert hq using 1
      field_simp [hden_w₀]
      ring
    have hF_at : HasDerivAt F ((1 - star w₀ * w₀)⁻¹ * (deriv f z₀ * (1 - star z₀ * z₀))) 0 := by
      have hf_at' : HasDerivAt f (deriv f z₀) (φ 0) := by rwa [hφ0]
      have hc1 : HasDerivAt (fun u => f (φ u)) (deriv f z₀ * (1 - star z₀ * z₀)) 0 :=
        hf_at'.comp (0 : ℂ) hφ_at
      have hψ_at' : HasDerivAt ψ ((1 - star w₀ * w₀)⁻¹) (f (φ 0)) := by rwa [hφ0]
      exact hψ_at'.comp (0 : ℂ) hc1
    have hstar_z : 1 - star z₀ * z₀ = (((1 - ‖z₀‖ ^ 2 : ℝ)) : ℂ) := by
      have h1 := Complex.mul_conj z₀
      rw [mul_comm, Complex.normSq_eq_norm_sq] at h1
      rw [Complex.star_def, h1, Complex.ofReal_sub, Complex.ofReal_one]
    have hstar_w : 1 - star w₀ * w₀ = (((1 - ‖w₀‖ ^ 2 : ℝ)) : ℂ) := by
      have h1 := Complex.mul_conj w₀
      rw [mul_comm, Complex.normSq_eq_norm_sq] at h1
      rw [Complex.star_def, h1, Complex.ofReal_sub, Complex.ofReal_one]
    have h1z_pos : 0 < 1 - ‖z₀‖ ^ 2 := by nlinarith [norm_nonneg z₀]
    have h1w_pos : 0 < 1 - ‖w₀‖ ^ 2 := by nlinarith [norm_nonneg w₀]
    rw [hF_at.deriv, hstar_w, hstar_z, norm_mul, norm_inv, norm_mul,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (le_of_lt h1w_pos),
      Real.norm_of_nonneg (le_of_lt h1z_pos)] at hnormF'
    rw [le_div_iff₀ h1z_pos]
    have hmul := mul_le_mul_of_nonneg_left hnormF' (le_of_lt h1w_pos)
    have hcancel : (1 - ‖w₀‖ ^ 2) * ((1 - ‖w₀‖ ^ 2)⁻¹ * (‖deriv f z₀‖ * (1 - ‖z₀‖ ^ 2))) =
        ‖deriv f z₀‖ * (1 - ‖z₀‖ ^ 2) := by
      field_simp [ne_of_gt h1w_pos]
    linarith [hmul, hcancel]

/-! ### Part 3: Second-Derivative Test and Complex Laplacian Master Identity -/

private lemma second_deriv_nonneg_of_isLocalMin {f f' : ℝ → ℝ} {f'' : ℝ}
    (hmin : IsLocalMin f 0)
    (hf : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt f (f' t) t)
    (hf' : HasDerivAt f' f'' 0) :
    0 ≤ f'' := by
  have hf'0 : f' 0 = 0 := hmin.hasDerivAt_eq_zero hf.self_of_nhds
  by_contra hlt
  push Not at hlt
  have hslope : Tendsto (fun t : ℝ => (f' t - f' 0) / (t - 0)) (𝓝[≠] 0) (𝓝 f'') :=
    hasDerivAt_iff_tendsto_slope_zero.mp hf' |>.congr' (by
      filter_upwards [self_mem_nhdsWithin] with t _
      simp [div_eq_inv_mul])
  have hneg_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, f' t < 0 := by
    have h1 : ∀ᶠ t : ℝ in 𝓝[>] 0, (f' t - f' 0) / (t - 0) < 0 :=
      (hslope.mono_left (nhdsWithin_mono 0 (fun t ht => ne_of_gt ht))).eventually (Iio_mem_nhds hlt)
    filter_upwards [h1, self_mem_nhdsWithin] with t ht htpos
    rw [hf'0, sub_zero, sub_zero] at ht
    exact (div_neg_iff.mp ht).resolve_left (fun h => not_lt_of_gt htpos h.2) |>.1
  have hmin_ev : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), f 0 ≤ f t := hmin
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.eventually_nhds_iff_ball.mp (hmin_ev.and hf)
  obtain ⟨δ₂, hδ₂, h2⟩ := (nhdsGT_basis 0).eventually_iff.mp hneg_ev
  set δ : ℝ := min (δ₁ / 2) (δ₂ / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₁) (half_pos hδ₂)
  have hδ_lt1 : δ < δ₁ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₁)
  have hδ_lt2 : δ < δ₂ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ₂)
  have hcont : ContinuousOn f (Set.Icc 0 δ) := by
    intro t ht
    have ht_ball : t ∈ Metric.ball (0 : ℝ) δ₁ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      linarith [ht.2]
    exact (h1 t ht_ball).2.continuousAt.continuousWithinAt
  have hderiv_Ioo : ∀ t ∈ Set.Ioo 0 δ, HasDerivAt f (f' t) t := by
    intro t ht
    have ht_ball : t ∈ Metric.ball (0 : ℝ) δ₁ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (le_of_lt ht.1)]
      linarith [ht.2]
    exact (h1 t ht_ball).2
  obtain ⟨ξ, hξ, hslope_eq⟩ := exists_hasDerivAt_eq_slope f f' hδ_pos hcont hderiv_Ioo
  have hfδ_ge : f 0 ≤ f δ := (h1 δ (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (le_of_lt hδ_pos)]; exact hδ_lt1)).1
  have hξ_neg : f' ξ < 0 := h2 ⟨hξ.1, lt_trans hξ.2 hδ_lt2⟩
  have hslope_nn : 0 ≤ (f δ - f 0) / (δ - 0) := div_nonneg (by linarith) (by linarith)
  linarith

private lemma hasDerivAt_complex_line {f : ℂ → ℂ} {z₀ v : ℂ} (hf : AnalyticAt ℂ f z₀) :
    (∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
      HasDerivAt (fun s : ℝ => (f (z₀ + (s : ℂ) * v)).re) ((deriv f (z₀ + (t : ℂ) * v) * v).re) t ∧
      HasDerivAt (fun s : ℝ => (f (z₀ + (s : ℂ) * v)).im) ((deriv f (z₀ + (t : ℂ) * v) * v).im) t) ∧
    HasDerivAt (fun s : ℝ => (deriv f (z₀ + (s : ℂ) * v) * v).re) ((deriv (deriv f) z₀ * v ^ 2).re) 0 ∧
    HasDerivAt (fun s : ℝ => (deriv f (z₀ + (s : ℂ) * v) * v).im) ((deriv (deriv f) z₀ * v ^ 2).im) 0 := by
  have hline_cont : Continuous (fun s : ℝ => z₀ + (s : ℂ) * v) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hline_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => z₀ + (s : ℂ) * v) v t := fun t => by
    have h1 : HasDerivAt (fun s : ℝ => ((s : ℝ) : ℂ)) 1 t := by
      simpa using (hasDerivAt_id t).ofReal_comp
    have h2 : HasDerivAt (fun s : ℝ => (s : ℂ) * v) v t := by
      simpa [one_mul] using h1.mul_const v
    exact h2.const_add z₀
  have hline0 : z₀ + ((0 : ℝ) : ℂ) * v = z₀ := by simp
  have hcomp_deriv : ∀ {g : ℂ → ℂ} {t : ℝ}, DifferentiableAt ℂ g (z₀ + (t : ℂ) * v) →
      HasDerivAt (fun s : ℝ => (g (z₀ + (s : ℂ) * v)).re) ((deriv g (z₀ + (t : ℂ) * v) * v).re) t ∧
      HasDerivAt (fun s : ℝ => (g (z₀ + (s : ℂ) * v)).im) ((deriv g (z₀ + (t : ℂ) * v) * v).im) t := by
    intro g t hg
    have hgR : HasFDerivAt g ((deriv g (z₀ + (t : ℂ) * v)) • (1 : ℂ →L[ℝ] ℂ)) (z₀ + (t : ℂ) * v) :=
      hg.hasDerivAt.complexToReal_fderiv
    have hc : HasDerivAt (fun s : ℝ => g (z₀ + (s : ℂ) * v)) (deriv g (z₀ + (t : ℂ) * v) * v) t := by
      have h1 := hgR.comp_hasDerivAt t (hline_deriv t)
      simpa [Function.comp_def, smul_eq_mul] using h1
    exact ⟨by simpa [Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hc,
      by simpa [Function.comp_def] using Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hc⟩
  have hev_diff : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), DifferentiableAt ℂ f (z₀ + (t : ℂ) * v) := by
    have h1 : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ f z :=
      hf.eventually_analyticAt.mono (fun z hz => hz.differentiableAt)
    have ht : Tendsto (fun s : ℝ => z₀ + (s : ℂ) * v) (𝓝 (0 : ℝ)) (𝓝 z₀) := by
      simpa [hline0] using hline_cont.tendsto 0
    exact ht.eventually h1
  have hderiv_diff : DifferentiableAt ℂ (deriv f) z₀ := hf.deriv.differentiableAt
  have h2 := hcomp_deriv (g := fun z => deriv f z * v) (t := 0)
    (by simpa [hline0] using hderiv_diff.mul_const v)
  have hd_eq : deriv (fun z => deriv f z * v) z₀ * v = deriv (deriv f) z₀ * v ^ 2 := by
    rw [deriv_mul_const hderiv_diff]
    ring
  rw [hline0, hd_eq] at h2
  exact ⟨hev_diff.mono (fun t ht => hcomp_deriv ht), h2.1, h2.2⟩

private lemma laplacian_comp_norm_sq {f : ℂ → ℂ} {z₀ : ℂ} (hf : AnalyticAt ℂ f z₀)
    {φ φ' : ℝ → ℝ} {φ'' : ℝ}
    (hφ : ∀ᶠ r in 𝓝 (‖f z₀‖ ^ 2), HasDerivAt φ (φ' r) r)
    (hφ' : HasDerivAt φ' φ'' (‖f z₀‖ ^ 2)) :
    ∃ (d1 d2 : ℝ → ℝ) (dd1 dd2 : ℝ),
      (∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun s : ℝ => φ (‖f (z₀ + (s : ℂ))‖ ^ 2)) (d1 t) t) ∧
      HasDerivAt d1 dd1 0 ∧
      (∀ᶠ t in 𝓝 (0 : ℝ),
        HasDerivAt (fun s : ℝ => φ (‖f (z₀ + (s : ℂ) * Complex.I)‖ ^ 2)) (d2 t) t) ∧
      HasDerivAt d2 dd2 0 ∧
      dd1 + dd2 = 4 * ‖deriv f z₀‖ ^ 2 * (‖f z₀‖ ^ 2 * φ'' + φ' (‖f z₀‖ ^ 2)) := by
  have hdir : ∀ v : ℂ,
      ∃ (d : ℝ → ℝ) (dd : ℝ),
        (∀ᶠ t in 𝓝 (0 : ℝ),
          HasDerivAt (fun s : ℝ => φ (‖f (z₀ + (s : ℂ) * v)‖ ^ 2)) (d t) t) ∧
        HasDerivAt d dd 0 ∧
        dd = φ'' * (2 * ((f z₀).re * (deriv f z₀ * v).re + (f z₀).im * (deriv f z₀ * v).im)) ^ 2 +
          φ' (‖f z₀‖ ^ 2) *
            (2 * (‖deriv f z₀ * v‖ ^ 2 +
              (f z₀).re * (deriv (deriv f) z₀ * v ^ 2).re +
              (f z₀).im * (deriv (deriv f) z₀ * v ^ 2).im)) := by
    intro v
    obtain ⟨hev_f, hdre, hdim⟩ := hasDerivAt_complex_line (v := v) hf
    set g : ℝ → ℝ := fun s => ‖f (z₀ + (s : ℂ) * v)‖ ^ 2
    set g' : ℝ → ℝ := fun s =>
      2 * ((f (z₀ + (s : ℂ) * v)).re * (deriv f (z₀ + (s : ℂ) * v) * v).re +
        (f (z₀ + (s : ℂ) * v)).im * (deriv f (z₀ + (s : ℂ) * v) * v).im)
    have hg_eq : ∀ s : ℝ, g s = (f (z₀ + (s : ℂ) * v)).re ^ 2 + (f (z₀ + (s : ℂ) * v)).im ^ 2 := by
      intro s
      dsimp [g]
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    have hg_deriv : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt g (g' t) t := by
      filter_upwards [hev_f] with t ⟨hre, him⟩
      have h1 : HasDerivAt (fun s : ℝ => (f (z₀ + (s : ℂ) * v)).re ^ 2 + (f (z₀ + (s : ℂ) * v)).im ^ 2)
          (2 * (f (z₀ + (t : ℂ) * v)).re * (deriv f (z₀ + (t : ℂ) * v) * v).re +
            2 * (f (z₀ + (t : ℂ) * v)).im * (deriv f (z₀ + (t : ℂ) * v) * v).im) t := by
        have ha := hre.fun_pow 2
        have hb := him.fun_pow 2
        convert ha.fun_add hb using 1
        ring
      have hfun : g = fun s : ℝ => (f (z₀ + (s : ℂ) * v)).re ^ 2 + (f (z₀ + (s : ℂ) * v)).im ^ 2 :=
        funext hg_eq
      rw [hfun]
      convert h1 using 1
      dsimp [g']
      ring
    have hg0 : g 0 = ‖f z₀‖ ^ 2 := by simp [g]
    have hg_cont0 : ContinuousAt g 0 := hg_deriv.self_of_nhds.continuousAt
    have hφ_ev : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt φ (φ' (g t)) (g t) := by
      have ht : Tendsto g (𝓝 (0 : ℝ)) (𝓝 (‖f z₀‖ ^ 2)) := by
        simpa [hg0] using hg_cont0.tendsto
      exact ht.eventually hφ
    set d : ℝ → ℝ := fun s => φ' (g s) * g' s
    have hd_ev : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun s => φ (g s)) (d t) t := by
      filter_upwards [hφ_ev, hg_deriv] with t hφt hgt
      exact hφt.comp t hgt
    have hf0_re := hev_f.self_of_nhds.1
    have hf0_im := hev_f.self_of_nhds.2
    have hline0 : z₀ + ((0 : ℝ) : ℂ) * v = z₀ := by simp
    have hg'0 : g' 0 = 2 * ((f z₀).re * (deriv f z₀ * v).re + (f z₀).im * (deriv f z₀ * v).im) := by
      simp [g', hline0]
    have hg'' : HasDerivAt g'
        (2 * (‖deriv f z₀ * v‖ ^ 2 +
          (f z₀).re * (deriv (deriv f) z₀ * v ^ 2).re +
          (f z₀).im * (deriv (deriv f) z₀ * v ^ 2).im)) 0 := by
      have hmul1 := hf0_re.mul hdre
      have hmul2 := hf0_im.mul hdim
      have hsum := (hmul1.add hmul2).const_mul 2
      convert hsum using 1
      rw [hline0, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    have hφ'g : HasDerivAt (fun s => φ' (g s)) (φ'' * g' 0) 0 :=
      (hg0.symm ▸ hφ').comp 0 hg_deriv.self_of_nhds
    have hdd : HasDerivAt d
        (φ'' * (g' 0) ^ 2 +
          φ' (‖f z₀‖ ^ 2) *
            (2 * (‖deriv f z₀ * v‖ ^ 2 +
              (f z₀).re * (deriv (deriv f) z₀ * v ^ 2).re +
              (f z₀).im * (deriv (deriv f) z₀ * v ^ 2).im))) 0 := by
      have hprod := hφ'g.mul hg''
      convert hprod using 1
      rw [hg0]
      ring
    exact ⟨d, _, hd_ev, hdd, by rw [hg'0]⟩
  obtain ⟨d1, dd1, hd1_ev, hdd1, hdd1_eq⟩ := hdir 1
  obtain ⟨d2, dd2, hd2_ev, hdd2, hdd2_eq⟩ := hdir Complex.I
  refine ⟨d1, d2, dd1, dd2, ?_, hdd1, hd2_ev, hdd2, ?_⟩
  · simpa [mul_one] using hd1_ev
  · rw [hdd1_eq, hdd2_eq]
    have h1 : ‖deriv f z₀ * 1‖ ^ 2 = ‖deriv f z₀‖ ^ 2 := by simp
    have h2 : ‖deriv f z₀ * Complex.I‖ ^ 2 = ‖deriv f z₀‖ ^ 2 := by
      rw [norm_mul, Complex.norm_I, mul_one]
    have h3 : Complex.I ^ 2 = -1 := Complex.I_sq
    simp only [h1, h2, h3, one_pow, mul_one, mul_neg_one, Complex.neg_re, Complex.neg_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    rw [← Complex.normSq_eq_norm_sq (f z₀), ← Complex.normSq_eq_norm_sq (deriv f z₀),
      Complex.normSq_apply, Complex.normSq_apply]
    ring

/-! ### Part 4: Sharp Finite Blaschke Hyperbolic Derivative Inequality (`eq:blaschke`) -/

/-- Lemma 2.3 (`lem:blaschke`), first inequality (`eq:blaschke`): for any finite Blaschke product
    `B` of degree `≥ 1` and finite Blaschke product `C` whose zeros in `𝔻` are the critical points
    of `B` with multiplicity (`B' = C * q` with `q` holomorphic and nonvanishing on `𝔻`),
    `2 |C(z)| / (1 + |C(z)|²) ≤ (1 - |z|²) |B'(z)| / (1 - |B(z)|²)` for every `z ∈ 𝔻`. -/
theorem lemma_2_3_blaschke_hyperbolic_deriv {ι κ : Type*} (S : Finset ι) (hS : S.Nonempty)
    (lam : ℂ) (hlam : ‖lam‖ = 1) (a : ι → ℂ) (ha : ∀ k ∈ S, ‖a k‖ < 1)
    (T : Finset κ) (lamC : ℂ) (hlamC : ‖lamC‖ = 1) (u : κ → ℂ) (hu : ∀ j ∈ T, ‖u j‖ < 1)
    (q : ℂ → ℂ) (hq_diff : DifferentiableOn ℂ q (Metric.ball 0 1))
    (hq_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, q z ≠ 0)
    (hfac : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      deriv (fun w => lam * ∏ k ∈ S, (w - a k) / (1 - star (a k) * w)) z =
        (lamC * ∏ j ∈ T, (z - u j) / (1 - star (u j) * z)) * q z) :
    let B : ℂ → ℂ := fun z => lam * ∏ k ∈ S, (z - a k) / (1 - star (a k) * z)
    let C : ℂ → ℂ := fun z => lamC * ∏ j ∈ T, (z - u j) / (1 - star (u j) * z)
    ∀ z ∈ Metric.ball (0 : ℂ) 1,
      2 * ‖C z‖ / (1 + ‖C z‖ ^ 2) ≤ (1 - ‖z‖ ^ 2) * ‖deriv B z‖ / (1 - ‖B z‖ ^ 2) := by
  dsimp only
  set B : ℂ → ℂ := fun z => lam * ∏ k ∈ S, (z - a k) / (1 - star (a k) * z)
  set C : ℂ → ℂ := fun z => lamC * ∏ j ∈ T, (z - u j) / (1 - star (u j) * z)
  obtain ⟨RB, hRB1, hB_den⟩ := exists_radius_gt_one_blaschke S a ha
  obtain ⟨RC, hRC1, hC_den⟩ := exists_radius_gt_one_blaschke T u hu
  have hB_diff_R : DifferentiableOn ℂ B (Metric.ball 0 RB) :=
    blaschke_differentiableOn_ball S lam a hB_den
  have hC_diff_R : DifferentiableOn ℂ C (Metric.ball 0 RC) :=
    blaschke_differentiableOn_ball T lamC u hC_den
  have hB_an_R : AnalyticOnNhd ℂ B (Metric.ball 0 RB) := hB_diff_R.analyticOnNhd Metric.isOpen_ball
  have hC_an_R : AnalyticOnNhd ℂ C (Metric.ball 0 RC) := hC_diff_R.analyticOnNhd Metric.isOpen_ball
  have hB'_cont_cl : ContinuousOn (deriv B) (Metric.closedBall 0 1) :=
    (hB_an_R.deriv.continuousOn).mono (Metric.closedBall_subset_ball hRB1)
  have hC_cont_cl : ContinuousOn C (Metric.closedBall 0 1) :=
    hC_diff_R.continuousOn.mono (Metric.closedBall_subset_ball hRC1)
  -- Continuous quotient `Q(z) = (1 - ‖B z‖²) / (1 - ‖z‖²)` on `closedBall 0 1`
  set c_fac : ι → ℂ → ℝ := fun k z => (1 - ‖a k‖ ^ 2) / ‖1 - star (a k) * z‖ ^ 2
  have hc_cont : ∀ k ∈ S, ContinuousOn (c_fac k) (Metric.closedBall 0 1) := by
    intro k hk
    refine continuousOn_const.div ?_ (fun z hz =>
      pow_ne_zero 2 (norm_ne_zero_iff.mpr (blaschke_factor_den_ne_zero (ha k hk)
        (by simpa [Metric.mem_closedBall, dist_zero_right] using hz))))
    exact ((continuous_const.sub (continuous_const.mul continuous_id)).norm.pow 2).continuousOn
  obtain ⟨Q, hQ_cont, hQ_eq, hQ_sph⟩ := exists_continuous_one_sub_prod_div S c_fac hc_cont
  have hQ_B : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, 1 - ‖B z‖ ^ 2 = (1 - ‖z‖ ^ 2) * Q z := by
    intro z hz
    have hz1 : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hBsq : ‖B z‖ ^ 2 = ∏ k ∈ S, (1 - (1 - ‖z‖ ^ 2) * c_fac k z) := by
      dsimp [B]
      rw [norm_mul, hlam, one_mul, norm_prod, ← Finset.prod_pow]
      refine Finset.prod_congr rfl (fun k hk => ?_)
      have hden := blaschke_factor_den_ne_zero (ha k hk) hz1
      have hid := blaschke_factor_one_sub_norm_sq (a k) z hden
      dsimp [c_fac]
      rw [← Complex.star_def]
      linarith
    rw [hBsq, hQ_eq z hz]
  have hQ_pos_ball : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < Q z := by
    intro z hz
    have hz1 : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have hB1 : ‖B z‖ < 1 := blaschke_norm_lt_one S hS lam hlam a ha hz
    have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    have h1B : 0 < 1 - ‖B z‖ ^ 2 := by nlinarith [norm_nonneg (B z)]
    have heq := hQ_B z (Metric.ball_subset_closedBall hz)
    nlinarith
  have hQ_sph_eq : ∀ ζ ∈ Metric.sphere (0 : ℂ) 1, Q ζ = ‖deriv B ζ‖ ∧ 0 < ‖deriv B ζ‖ := by
    intro ζ hζ
    have hζ1 : ‖ζ‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hζ
    have hbd := lemma_2_3_blaschke_boundary_modulus_and_deriv S lam hlam a ha ζ hζ1
    have hQζ : Q ζ = ∑ k ∈ S, (1 - ‖a k‖ ^ 2) / ‖ζ - a k‖ ^ 2 := by
      rw [hQ_sph ζ hζ]
      refine Finset.sum_congr rfl (fun k hk => ?_)
      dsimp [c_fac]
      have hζ_mul : ζ * star ζ = 1 := by
        have h1 := Complex.mul_conj ζ
        rw [Complex.normSq_eq_norm_sq, hζ1, one_pow, Complex.ofReal_one] at h1
        exact h1
      have hden_eq : 1 - star (a k) * ζ = ζ * star (ζ - a k) := by
        rw [star_sub, mul_sub, hζ_mul]; ring
      rw [← Complex.star_def, hden_eq, norm_mul, hζ1, one_mul, norm_star]
    have hpos : 0 < ∑ k ∈ S, (1 - ‖a k‖ ^ 2) / ‖ζ - a k‖ ^ 2 := by
      refine Finset.sum_pos (fun k hk => ?_) hS
      have hak : ‖a k‖ < 1 := ha k hk
      have hne : ζ - a k ≠ 0 := by
        intro h0
        have h1 : ζ = a k := sub_eq_zero.mp h0
        rw [h1] at hζ1; linarith
      exact div_pos (by nlinarith [norm_nonneg (a k)]) (sq_pos_of_pos (norm_pos_iff.mpr hne))
    exact ⟨by rw [hQζ, hbd.2], by rw [hbd.2]; exact hpos⟩
  -- Define smooth function `U` on `closedBall 0 1` equal to `log((1-|z|²)|q|/(1-|B|²) * (1+|C|²)/2)` on `𝔻` and `0` on `𝕋`
  let U : ℂ → ℝ := fun z =>
    if z ∈ Metric.ball (0 : ℂ) 1 then
      Real.log (1 - ‖z‖ ^ 2) + Real.log ‖q z‖ - Real.log (1 - ‖B z‖ ^ 2) +
        Real.log (1 + ‖C z‖ ^ 2) - Real.log 2
    else 0
  have hU_eq_ball : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      U z = Real.log (‖q z‖ / Q z * ((1 + ‖C z‖ ^ 2) / 2)) := by
    intro z hz
    dsimp [U]
    rw [if_pos hz]
    have hz1 : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    have hQz : 0 < Q z := hQ_pos_ball z hz
    have hqz : 0 < ‖q z‖ := norm_pos_iff.mpr (hq_ne z hz)
    have hCpos : 0 < 1 + ‖C z‖ ^ 2 := by positivity
    rw [hQ_B z (Metric.ball_subset_closedBall hz),
      Real.log_mul (ne_of_gt h1z) (ne_of_gt hQz),
      Real.log_mul (ne_of_gt (div_pos hqz hQz)) (ne_of_gt (div_pos hCpos two_pos)),
      Real.log_div (ne_of_gt hqz) (ne_of_gt hQz),
      Real.log_div (ne_of_gt hCpos) (by norm_num)]
    ring
  have hU_cont : ContinuousOn U (Metric.closedBall 0 1) := by
    intro z hz
    by_cases hz_ball : z ∈ Metric.ball (0 : ℂ) 1
    · have h1 : ContinuousAt (fun w => Real.log (1 - ‖w‖ ^ 2) + Real.log ‖q w‖ -
          Real.log (1 - ‖B w‖ ^ 2) + Real.log (1 + ‖C w‖ ^ 2) - Real.log 2) z := by
        have hz1 : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz_ball
        have hB1 : ‖B z‖ < 1 := blaschke_norm_lt_one S hS lam hlam a ha hz_ball
        have hc1 : ContinuousAt (fun w : ℂ => Real.log (1 - ‖w‖ ^ 2)) z :=
          (continuousAt_const.sub (continuous_norm.continuousAt.pow 2)).log
            (ne_of_gt (show 0 < 1 - ‖z‖ ^ 2 by nlinarith [norm_nonneg z]))
        have hc2 : ContinuousAt (fun w : ℂ => Real.log ‖q w‖) z :=
          ((hq_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hz_ball)).continuousAt.norm).log
            (ne_of_gt (norm_pos_iff.mpr (hq_ne z hz_ball)))
        have hc3 : ContinuousAt (fun w : ℂ => Real.log (1 - ‖B w‖ ^ 2)) z :=
          (continuousAt_const.sub
            (((hB_diff_R.differentiableAt (Metric.isOpen_ball.mem_nhds
              (Metric.ball_subset_ball (le_of_lt hRB1) hz_ball))).continuousAt.norm).pow 2)).log
            (ne_of_gt (show 0 < 1 - ‖B z‖ ^ 2 by nlinarith [norm_nonneg (B z)]))
        have hc4 : ContinuousAt (fun w : ℂ => Real.log (1 + ‖C w‖ ^ 2)) z :=
          (continuousAt_const.add
            (((hC_diff_R.differentiableAt (Metric.isOpen_ball.mem_nhds
              (Metric.ball_subset_ball (le_of_lt hRC1) hz_ball))).continuousAt.norm).pow 2)).log
            (ne_of_gt (show 0 < 1 + ‖C z‖ ^ 2 by positivity))
        exact (((hc1.add hc2).sub hc3).add hc4).sub continuousAt_const
      have hev : U =ᶠ[𝓝 z] fun w => Real.log (1 - ‖w‖ ^ 2) + Real.log ‖q w‖ -
          Real.log (1 - ‖B w‖ ^ 2) + Real.log (1 + ‖C w‖ ^ 2) - Real.log 2 :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz_ball) (fun w hw => by
          dsimp [U]; rw [if_pos hw])
      exact (h1.congr hev.symm).continuousWithinAt
    · have hz_sph : z ∈ Metric.sphere (0 : ℂ) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right] at hz
        rw [Metric.mem_ball, dist_zero_right] at hz_ball
        rw [Metric.mem_sphere, dist_zero_right]
        linarith
      have hUz : U z = 0 := by dsimp [U]; rw [if_neg hz_ball]
      have hζ1 : ‖z‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hz_sph
      have hCz_norm : ‖C z‖ = 1 := (lemma_2_3_blaschke_boundary_modulus_and_deriv T lamC hlamC u hu z hζ1).1
      have hQ_z := hQ_sph_eq z hz_sph
      -- Show `U w → 0` as `w → z` within `closedBall 0 1`
      rw [ContinuousWithinAt, hUz, Metric.tendsto_nhds]
      intro ε hε
      have hlim_aux : Tendsto (fun w : ℂ =>
          Real.log ((‖deriv B w‖ / ‖C w‖) / Q w * ((1 + ‖C w‖ ^ 2) / 2)))
          (𝓝[Metric.closedBall 0 1] z) (𝓝 0) := by
        have h1 : Tendsto (fun w : ℂ => ‖deriv B w‖) (𝓝[Metric.closedBall 0 1] z) (𝓝 ‖deriv B z‖) :=
          (hB'_cont_cl z hz).norm
        have h2 : Tendsto (fun w : ℂ => ‖C w‖) (𝓝[Metric.closedBall 0 1] z) (𝓝 1) := by
          have ht : Tendsto (fun w : ℂ => ‖C w‖) (𝓝[Metric.closedBall 0 1] z) (𝓝 ‖C z‖) :=
            (hC_cont_cl z hz).norm
          rwa [hCz_norm] at ht
        have h3 : Tendsto Q (𝓝[Metric.closedBall 0 1] z) (𝓝 ‖deriv B z‖) := by
          have ht : Tendsto Q (𝓝[Metric.closedBall 0 1] z) (𝓝 (Q z)) := hQ_cont z hz
          rwa [hQ_z.1] at ht
        have h4 : Tendsto (fun w : ℂ => (‖deriv B w‖ / ‖C w‖) / Q w * ((1 + ‖C w‖ ^ 2) / 2))
            (𝓝[Metric.closedBall 0 1] z) (𝓝 1) := by
          have hq1 := h1.div h2 one_ne_zero
          have hq2 := hq1.div h3 (ne_of_gt hQ_z.2)
          have hq3 := (((tendsto_const_nhds (x := (1 : ℝ))).add (h2.pow 2)).div_const 2)
          have hprod := hq2.mul hq3
          have hval : ‖deriv B z‖ / 1 / ‖deriv B z‖ * ((1 + (1 : ℝ) ^ 2) / 2) = 1 := by
            field_simp [ne_of_gt hQ_z.2]; norm_num
          rwa [hval] at hprod
        simpa [Function.comp_def, Real.log_one] using (Real.continuousAt_log one_ne_zero).tendsto.comp h4
      have hC_ne_ev : ∀ᶠ w in 𝓝[Metric.closedBall 0 1] z, C w ≠ 0 := by
        have h2 : Tendsto (fun w : ℂ => ‖C w‖) (𝓝[Metric.closedBall 0 1] z) (𝓝 1) := by
          have ht : Tendsto (fun w : ℂ => ‖C w‖) (𝓝[Metric.closedBall 0 1] z) (𝓝 ‖C z‖) :=
            (hC_cont_cl z hz).norm
          rwa [hCz_norm] at ht
        exact (h2.eventually (Ioi_mem_nhds zero_lt_one)).mono (fun w hw => norm_pos_iff.mp hw)
      filter_upwards [hlim_aux.eventually (Metric.ball_mem_nhds (0 : ℝ) hε), hC_ne_ev] with w hw_eps hwC
      by_cases hw_ball : w ∈ Metric.ball (0 : ℂ) 1
      · have hq_eq : ‖q w‖ = ‖deriv B w‖ / ‖C w‖ := by
          have hf := congr_arg norm (hfac w hw_ball)
          rw [norm_mul] at hf
          have hCw_pos : 0 < ‖C w‖ := norm_pos_iff.mpr hwC
          field_simp [ne_of_gt hCw_pos]
          linarith
        rw [hU_eq_ball w hw_ball, hq_eq]
        exact Metric.mem_ball.mp hw_eps
      · have hUw : U w = 0 := by dsimp [U]; rw [if_neg hw_ball]
        rw [hUw, dist_self]
        exact hε
  -- Main minimum-principle argument: show `0 ≤ U z` for all `z ∈ ball 0 1`
  have hU_nonneg : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 ≤ U z := by
    intro zstar hzstar
    by_contra hneg
    push Not at hneg
    have hzstar1 : ‖zstar‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hzstar
    have h1zstar : 0 < 1 - ‖zstar‖ ^ 2 := by nlinarith [norm_nonneg zstar]
    set ε : ℝ := (-U zstar) / (2 * (1 - ‖zstar‖ ^ 2))
    have hε_pos : 0 < ε := div_pos (by linarith) (by positivity)
    set V : ℂ → ℝ := fun z => U z + ε * (1 - ‖z‖ ^ 2)
    have hV_cont : ContinuousOn V (Metric.closedBall 0 1) :=
      hU_cont.add (continuousOn_const.mul (continuousOn_const.sub (continuous_norm.pow 2).continuousOn))
    have hV_zstar : V zstar < 0 := by
      dsimp [V, ε]
      have hmul : (-U zstar) / (2 * (1 - ‖zstar‖ ^ 2)) * (1 - ‖zstar‖ ^ 2) = (-U zstar) / 2 := by
        field_simp [ne_of_gt h1zstar]
      linarith
    obtain ⟨z₀, hz₀_cb, hz₀_min⟩ :=
      (isCompact_closedBall (0 : ℂ) 1).exists_isMinOn
        ⟨0, Metric.mem_closedBall_self zero_le_one⟩ hV_cont
    have hVz₀_neg : V z₀ < 0 := lt_of_le_of_lt (hz₀_min (Metric.ball_subset_closedBall hzstar)) hV_zstar
    have hz₀_ball : z₀ ∈ Metric.ball (0 : ℂ) 1 := by
      by_contra hnot
      have hU0 : U z₀ = 0 := by dsimp [U]; rw [if_neg hnot]
      have hz₀_norm : ‖z₀‖ = 1 := by
        rw [Metric.mem_closedBall, dist_zero_right] at hz₀_cb
        rw [Metric.mem_ball, dist_zero_right] at hnot
        linarith
      have hV0 : V z₀ = 0 := by dsimp [V]; rw [hU0, hz₀_norm]; ring
      linarith
    have hz₀1 : ‖z₀‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz₀_ball
    have h1z₀ : 0 < 1 - ‖z₀‖ ^ 2 := by nlinarith [norm_nonneg z₀]
    have hUz₀_neg : U z₀ < 0 := by
      have : 0 < ε * (1 - ‖z₀‖ ^ 2) := mul_pos hε_pos h1z₀
      dsimp [V] at hVz₀_neg
      linarith
    -- From `U z₀ < 0`, deduce `β(z₀) ≤ h(z₀)`
    have hB0_lt1 : ‖B z₀‖ < 1 := blaschke_norm_lt_one S hS lam hlam a ha hz₀_ball
    have h1B₀ : 0 < 1 - ‖B z₀‖ ^ 2 := by nlinarith [norm_nonneg (B z₀)]
    have h1C₀ : 0 < 1 + ‖C z₀‖ ^ 2 := by positivity
    have hq₀_pos : 0 < ‖q z₀‖ := norm_pos_iff.mpr (hq_ne z₀ hz₀_ball)
    have hexp_lt1 : (1 - ‖z₀‖ ^ 2) * ‖q z₀‖ / (1 - ‖B z₀‖ ^ 2) * ((1 + ‖C z₀‖ ^ 2) / 2) < 1 := by
      have hlog_eq : U z₀ =
          Real.log ((1 - ‖z₀‖ ^ 2) * ‖q z₀‖ / (1 - ‖B z₀‖ ^ 2) * ((1 + ‖C z₀‖ ^ 2) / 2)) := by
        dsimp [U]
        rw [if_pos hz₀_ball,
          Real.log_mul (ne_of_gt (div_pos (mul_pos h1z₀ hq₀_pos) h1B₀))
            (ne_of_gt (div_pos h1C₀ two_pos)),
          Real.log_div (ne_of_gt (mul_pos h1z₀ hq₀_pos)) (ne_of_gt h1B₀),
          Real.log_mul (ne_of_gt h1z₀) (ne_of_gt hq₀_pos),
          Real.log_div (ne_of_gt h1C₀) (by norm_num)]
        ring
      have hpos_arg : 0 < (1 - ‖z₀‖ ^ 2) * ‖q z₀‖ / (1 - ‖B z₀‖ ^ 2) * ((1 + ‖C z₀‖ ^ 2) / 2) :=
        mul_pos (div_pos (mul_pos h1z₀ hq₀_pos) h1B₀) (div_pos h1C₀ two_pos)
      rw [hlog_eq] at hUz₀_neg
      exact (Real.log_neg_iff hpos_arg).mp hUz₀_neg
    have hβ_le_h :
        (1 - ‖z₀‖ ^ 2) * ‖deriv B z₀‖ / (1 - ‖B z₀‖ ^ 2) ≤ 2 * ‖C z₀‖ / (1 + ‖C z₀‖ ^ 2) := by
      have hfac0 : ‖deriv B z₀‖ = ‖C z₀‖ * ‖q z₀‖ := by
        rw [hfac z₀ hz₀_ball, norm_mul]
      have hratio : (1 - ‖z₀‖ ^ 2) * ‖q z₀‖ / (1 - ‖B z₀‖ ^ 2) < 2 / (1 + ‖C z₀‖ ^ 2) := by
        have hmul := mul_lt_mul_of_pos_right hexp_lt1 (div_pos two_pos h1C₀)
        have hsimp :
            (1 - ‖z₀‖ ^ 2) * ‖q z₀‖ / (1 - ‖B z₀‖ ^ 2) * ((1 + ‖C z₀‖ ^ 2) / 2) *
              (2 / (1 + ‖C z₀‖ ^ 2)) =
            (1 - ‖z₀‖ ^ 2) * ‖q z₀‖ / (1 - ‖B z₀‖ ^ 2) := by
          field_simp [ne_of_gt h1B₀, ne_of_gt h1C₀]
        linarith [hmul, hsimp]
      rw [hfac0]
      have h1 := mul_le_mul_of_nonneg_left (le_of_lt hratio) (norm_nonneg (C z₀))
      calc
        (1 - ‖z₀‖ ^ 2) * (‖C z₀‖ * ‖q z₀‖) / (1 - ‖B z₀‖ ^ 2)
            = ‖C z₀‖ * ((1 - ‖z₀‖ ^ 2) * ‖q z₀‖ / (1 - ‖B z₀‖ ^ 2)) := by ring
        _ ≤ ‖C z₀‖ * (2 / (1 + ‖C z₀‖ ^ 2)) := h1
        _ = 2 * ‖C z₀‖ / (1 + ‖C z₀‖ ^ 2) := by ring
    -- Compute Laplacian of `V` at `z₀` via `laplacian_comp_norm_sq` on each of the 5 terms
    -- Term 1: `log (1 - ‖z‖²)`
    have hT1 := laplacian_comp_norm_sq (f := fun z : ℂ => z) (z₀ := z₀) analyticAt_id
      (φ := fun r => Real.log (1 - r)) (φ' := fun r => -(1 - r)⁻¹) (φ'' := -((1 - ‖z₀‖ ^ 2) ^ 2)⁻¹)
      (by
        filter_upwards [Iio_mem_nhds (show ‖z₀‖ ^ 2 < 1 by nlinarith [norm_nonneg z₀])] with r hr
        have h1r : 1 - r ≠ 0 := ne_of_gt (sub_pos.mpr hr)
        have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) r := (hasDerivAt_id' r).const_sub 1
        convert h1.log h1r using 1
        field_simp [h1r])
      (by
        have h1r : 1 - ‖z₀‖ ^ 2 ≠ 0 := ne_of_gt h1z₀
        have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) (‖z₀‖ ^ 2) := (hasDerivAt_id' _).const_sub 1
        have h2 := (h1.fun_inv h1r).fun_neg
        convert h2 using 1
        field_simp [h1r])
    -- Term 2: `log ‖q z‖ = (1/2) * log (‖q z‖²)`
    have hq_an : AnalyticAt ℂ q z₀ := (hq_diff.analyticOnNhd Metric.isOpen_ball) z₀ hz₀_ball
    have hT2 := laplacian_comp_norm_sq (f := q) (z₀ := z₀) hq_an
      (φ := fun r => (1 / 2 : ℝ) * Real.log r) (φ' := fun r => (2 * r)⁻¹)
      (φ'' := -((2 * (‖q z₀‖ ^ 2) ^ 2)⁻¹))
      (by
        filter_upwards [Ioi_mem_nhds (sq_pos_of_pos hq₀_pos)] with r hr
        have h1 := ((hasDerivAt_id' r).log (ne_of_gt (Set.mem_Ioi.mp hr))).const_mul (1 / 2 : ℝ)
        convert h1 using 1
        field_simp [ne_of_gt (Set.mem_Ioi.mp hr)])
      (by
        have hr0 : 0 < ‖q z₀‖ ^ 2 := sq_pos_of_pos hq₀_pos
        have h1 : HasDerivAt (fun s : ℝ => 2 * s) 2 (‖q z₀‖ ^ 2) := by
          simpa [mul_one] using (hasDerivAt_id' (‖q z₀‖ ^ 2)).const_mul (2 : ℝ)
        have h2 := h1.fun_inv (by positivity)
        convert h2 using 1
        field_simp [ne_of_gt hr0])
    -- Term 3: `-log (1 - ‖B z‖²)`
    have hB_an : AnalyticAt ℂ B z₀ := hB_an_R z₀ (Metric.ball_subset_ball (le_of_lt hRB1) hz₀_ball)
    have hT3 := laplacian_comp_norm_sq (f := B) (z₀ := z₀) hB_an
      (φ := fun r => -Real.log (1 - r)) (φ' := fun r => (1 - r)⁻¹) (φ'' := ((1 - ‖B z₀‖ ^ 2) ^ 2)⁻¹)
      (by
        filter_upwards [Iio_mem_nhds (show ‖B z₀‖ ^ 2 < 1 by nlinarith [norm_nonneg (B z₀)])] with r hr
        have h1r : 1 - r ≠ 0 := ne_of_gt (sub_pos.mpr hr)
        have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) r := (hasDerivAt_id' r).const_sub 1
        convert (h1.log h1r).fun_neg using 1
        field_simp [h1r])
      (by
        have h1r : 1 - ‖B z₀‖ ^ 2 ≠ 0 := ne_of_gt h1B₀
        have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) (‖B z₀‖ ^ 2) := (hasDerivAt_id' _).const_sub 1
        have h2 := h1.fun_inv h1r
        convert h2 using 1
        field_simp [h1r])
    -- Term 4: `log (1 + ‖C z‖²)`
    have hC_an : AnalyticAt ℂ C z₀ := hC_an_R z₀ (Metric.ball_subset_ball (le_of_lt hRC1) hz₀_ball)
    have hT4 := laplacian_comp_norm_sq (f := C) (z₀ := z₀) hC_an
      (φ := fun r => Real.log (1 + r)) (φ' := fun r => (1 + r)⁻¹) (φ'' := -((1 + ‖C z₀‖ ^ 2) ^ 2)⁻¹)
      (by
        filter_upwards [Ioi_mem_nhds (show (-1 : ℝ) < ‖C z₀‖ ^ 2 by nlinarith [sq_nonneg ‖C z₀‖])] with r hr
        have h1r : 1 + r ≠ 0 := ne_of_gt (by linarith [Set.mem_Ioi.mp hr])
        have h1 : HasDerivAt (fun s : ℝ => 1 + s) 1 r := (hasDerivAt_id' r).const_add 1
        convert h1.log h1r using 1
        field_simp [h1r])
      (by
        have h1r : 1 + ‖C z₀‖ ^ 2 ≠ 0 := ne_of_gt h1C₀
        have h1 : HasDerivAt (fun s : ℝ => 1 + s) 1 (‖C z₀‖ ^ 2) := (hasDerivAt_id' _).const_add 1
        have h2 := h1.fun_inv h1r
        convert h2 using 1
        field_simp [h1r])
    -- Term 5: `ε * (1 - ‖z‖²)`
    have hT5 := laplacian_comp_norm_sq (f := fun z : ℂ => z) (z₀ := z₀) analyticAt_id
      (φ := fun r => ε * (1 - r)) (φ' := fun _ => -ε) (φ'' := 0)
      (Filter.Eventually.of_forall fun r => by
        have h1 := ((hasDerivAt_id' r).const_sub 1).const_mul ε
        convert h1 using 1; ring)
      (hasDerivAt_const _ (-ε))
    rcases hT1 with ⟨a1, b1, da1, db1, ha1, hda1, hb1, hdb1, hsum1⟩
    rcases hT2 with ⟨a2, b2, da2, db2, ha2, hda2, hb2, hdb2, hsum2⟩
    rcases hT3 with ⟨a3, b3, da3, db3, ha3, hda3, hb3, hdb3, hsum3⟩
    rcases hT4 with ⟨a4, b4, da4, db4, ha4, hda4, hb4, hdb4, hsum4⟩
    rcases hT5 with ⟨a5, b5, da5, db5, ha5, hda5, hb5, hdb5, hsum5⟩
    -- Local min along real and imaginary lines through `z₀`
    have hV_locMin : IsLocalMin V z₀ := by
      refine Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz₀_ball) ?_
      intro z hz
      exact hz₀_min (Metric.ball_subset_closedBall hz)
    have ht1 : Tendsto (fun s : ℝ => z₀ + (s : ℂ)) (𝓝 (0 : ℝ)) (𝓝 z₀) := by
      simpa using (continuous_const.fun_add Complex.continuous_ofReal).tendsto 0
    have ht2 : Tendsto (fun s : ℝ => z₀ + (s : ℂ) * Complex.I) (𝓝 (0 : ℝ)) (𝓝 z₀) := by
      simpa using (continuous_const.fun_add (Complex.continuous_ofReal.fun_mul continuous_const)).tendsto 0
    have hV1_min : IsLocalMin (fun s : ℝ => V (z₀ + (s : ℂ))) 0 := by
      rw [IsLocalMin, IsMinFilter]
      simpa using ht1.eventually hV_locMin
    have hV2_min : IsLocalMin (fun s : ℝ => V (z₀ + (s : ℂ) * Complex.I)) 0 := by
      rw [IsLocalMin, IsMinFilter]
      simpa using ht2.eventually hV_locMin
    have hV1_ev : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
        HasDerivAt (fun s : ℝ => V (z₀ + (s : ℂ)))
          (a1 t + a2 t + a3 t + a4 t + a5 t) t := by
      have hball_ev : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), z₀ + (t : ℂ) ∈ Metric.ball (0 : ℂ) 1 :=
        ht1.eventually (Metric.isOpen_ball.mem_nhds hz₀_ball)
      filter_upwards [ha1, ha2, ha3, ha4, ha5, hball_ev.eventually_nhds] with t h1 h2 h3 h4 h5 hmem
      have hcomb : HasDerivAt
          (fun s : ℝ => Real.log (1 - ‖z₀ + (s : ℂ)‖ ^ 2) + (1 / 2 : ℝ) * Real.log (‖q (z₀ + (s : ℂ))‖ ^ 2) +
            (-Real.log (1 - ‖B (z₀ + (s : ℂ))‖ ^ 2)) + Real.log (1 + ‖C (z₀ + (s : ℂ))‖ ^ 2) - Real.log 2 +
            ε * (1 - ‖z₀ + (s : ℂ)‖ ^ 2))
          (a1 t + a2 t + a3 t + a4 t + a5 t) t := by
        simpa [sub_zero] using ((((h1.fun_add h2).fun_add h3).fun_add h4).fun_sub (hasDerivAt_const t (Real.log 2))).fun_add h5
      refine hcomb.congr_of_eventuallyEq ?_
      filter_upwards [hmem] with s hs
      dsimp [V, U]
      rw [if_pos hs, Real.log_pow]
      push_cast
      ring
    have hV2_ev : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
        HasDerivAt (fun s : ℝ => V (z₀ + (s : ℂ) * Complex.I))
          (b1 t + b2 t + b3 t + b4 t + b5 t) t := by
      have hball_ev : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), z₀ + (t : ℂ) * Complex.I ∈ Metric.ball (0 : ℂ) 1 :=
        ht2.eventually (Metric.isOpen_ball.mem_nhds hz₀_ball)
      filter_upwards [hb1, hb2, hb3, hb4, hb5, hball_ev.eventually_nhds] with t h1 h2 h3 h4 h5 hmem
      have hcomb : HasDerivAt
          (fun s : ℝ => Real.log (1 - ‖z₀ + (s : ℂ) * Complex.I‖ ^ 2) + (1 / 2 : ℝ) * Real.log (‖q (z₀ + (s : ℂ) * Complex.I)‖ ^ 2) +
            (-Real.log (1 - ‖B (z₀ + (s : ℂ) * Complex.I)‖ ^ 2)) + Real.log (1 + ‖C (z₀ + (s : ℂ) * Complex.I)‖ ^ 2) - Real.log 2 +
            ε * (1 - ‖z₀ + (s : ℂ) * Complex.I‖ ^ 2))
          (b1 t + b2 t + b3 t + b4 t + b5 t) t := by
        simpa [sub_zero] using ((((h1.fun_add h2).fun_add h3).fun_add h4).fun_sub (hasDerivAt_const t (Real.log 2))).fun_add h5
      refine hcomb.congr_of_eventuallyEq ?_
      filter_upwards [hmem] with s hs
      dsimp [V, U]
      rw [if_pos hs, Real.log_pow]
      push_cast
      ring
    have hdd1_ge : 0 ≤ da1 + da2 + da3 + da4 + da5 :=
      second_deriv_nonneg_of_isLocalMin hV1_min hV1_ev
        ((((hda1.add hda2).add hda3).add hda4).add hda5)
    have hdd2_ge : 0 ≤ db1 + db2 + db3 + db4 + db5 :=
      second_deriv_nonneg_of_isLocalMin hV2_min hV2_ev
        ((((hdb1.add hdb2).add hdb3).add hdb4).add hdb5)
    have hlap_ge : 0 ≤ (da1 + db1) + (da2 + db2) + (da3 + db3) + (da4 + db4) + (da5 + db5) := by
      linarith
    -- Evaluate each term explicitly
    have hs1 : da1 + db1 = -4 / (1 - ‖z₀‖ ^ 2) ^ 2 := by
      rw [hsum1, deriv_id'', norm_one, one_pow, mul_one]
      field_simp [ne_of_gt h1z₀]
      ring
    have hs2 : da2 + db2 = 0 := by
      rw [hsum2]
      have hq2_ne : ‖q z₀‖ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hq₀_pos)
      have hz0 : ‖q z₀‖ ^ 2 * -(2 * (‖q z₀‖ ^ 2) ^ 2)⁻¹ + (2 * ‖q z₀‖ ^ 2)⁻¹ = 0 := by
        field_simp [hq2_ne]
        ring
      rw [hz0, mul_zero]
    have hs3 : da3 + db3 = 4 * ‖deriv B z₀‖ ^ 2 / (1 - ‖B z₀‖ ^ 2) ^ 2 := by
      rw [hsum3]
      field_simp [ne_of_gt h1B₀]
      ring
    have hs4 : da4 + db4 = 4 * ‖deriv C z₀‖ ^ 2 / (1 + ‖C z₀‖ ^ 2) ^ 2 := by
      rw [hsum4]
      field_simp [ne_of_gt h1C₀]
      ring
    have hs5 : da5 + db5 = -4 * ε := by
      rw [hsum5, deriv_id'', norm_one, one_pow, mul_one]
      ring
    -- Apply Schwarz–Pick to `C` at `z₀`
    have hC_sp : ‖deriv C z₀‖ ≤ (1 - ‖C z₀‖ ^ 2) / (1 - ‖z₀‖ ^ 2) :=
      schwarz_pick_deriv
        (hC_diff_R.mono (Metric.ball_subset_ball (le_of_lt hRC1)))
        (fun w hw => by
          rw [Metric.mem_closedBall, dist_zero_right]
          exact blaschke_norm_le_one T lamC hlamC u hu hw)
        hz₀_ball
    have hC_term_le :
        4 * ‖deriv C z₀‖ ^ 2 / (1 + ‖C z₀‖ ^ 2) ^ 2 ≤
          4 * (1 - (2 * ‖C z₀‖ / (1 + ‖C z₀‖ ^ 2)) ^ 2) / (1 - ‖z₀‖ ^ 2) ^ 2 := by
      have hsq : ‖deriv C z₀‖ ^ 2 ≤ ((1 - ‖C z₀‖ ^ 2) / (1 - ‖z₀‖ ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hC_sp 2
      have hdiv : 4 * ‖deriv C z₀‖ ^ 2 / (1 + ‖C z₀‖ ^ 2) ^ 2 ≤
          4 * ((1 - ‖C z₀‖ ^ 2) / (1 - ‖z₀‖ ^ 2)) ^ 2 / (1 + ‖C z₀‖ ^ 2) ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num)) (sq_nonneg _)
      have hid : 4 * ((1 - ‖C z₀‖ ^ 2) / (1 - ‖z₀‖ ^ 2)) ^ 2 / (1 + ‖C z₀‖ ^ 2) ^ 2 =
          4 * (1 - (2 * ‖C z₀‖ / (1 + ‖C z₀‖ ^ 2)) ^ 2) / (1 - ‖z₀‖ ^ 2) ^ 2 := by
        field_simp [ne_of_gt h1z₀, ne_of_gt h1C₀]
        ring
      linarith
    have hβ_sq_le :
        4 * ‖deriv B z₀‖ ^ 2 / (1 - ‖B z₀‖ ^ 2) ^ 2 ≤
          4 * (2 * ‖C z₀‖ / (1 + ‖C z₀‖ ^ 2)) ^ 2 / (1 - ‖z₀‖ ^ 2) ^ 2 := by
      have hβ_nn : 0 ≤ (1 - ‖z₀‖ ^ 2) * ‖deriv B z₀‖ / (1 - ‖B z₀‖ ^ 2) :=
        div_nonneg (mul_nonneg (le_of_lt h1z₀) (norm_nonneg _)) (le_of_lt h1B₀)
      have hsq := pow_le_pow_left₀ hβ_nn hβ_le_h 2
      have hdiv := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 4))
        (sq_nonneg (1 - ‖z₀‖ ^ 2))
      have hid : 4 * ((1 - ‖z₀‖ ^ 2) * ‖deriv B z₀‖ / (1 - ‖B z₀‖ ^ 2)) ^ 2 / (1 - ‖z₀‖ ^ 2) ^ 2 =
          4 * ‖deriv B z₀‖ ^ 2 / (1 - ‖B z₀‖ ^ 2) ^ 2 := by
        field_simp [ne_of_gt h1z₀, ne_of_gt h1B₀]
      linarith
    have hcancel : -4 / (1 - ‖z₀‖ ^ 2) ^ 2 +
        4 * (2 * ‖C z₀‖ / (1 + ‖C z₀‖ ^ 2)) ^ 2 / (1 - ‖z₀‖ ^ 2) ^ 2 +
        4 * (1 - (2 * ‖C z₀‖ / (1 + ‖C z₀‖ ^ 2)) ^ 2) / (1 - ‖z₀‖ ^ 2) ^ 2 = 0 := by
      field_simp [ne_of_gt h1z₀, ne_of_gt h1C₀]
      ring
    linarith [hlap_ge, hs1, hs2, hs3, hs4, hs5, hC_term_le, hβ_sq_le, hcancel, hε_pos]
  -- Deduce `eq:blaschke` from `0 ≤ U z`
  intro z hz
  have hUz := hU_nonneg z hz
  have hz1 : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hB1 : ‖B z‖ < 1 := blaschke_norm_lt_one S hS lam hlam a ha hz
  have h1B : 0 < 1 - ‖B z‖ ^ 2 := by nlinarith [norm_nonneg (B z)]
  have h1C : 0 < 1 + ‖C z‖ ^ 2 := by positivity
  have hqz : 0 < ‖q z‖ := norm_pos_iff.mpr (hq_ne z hz)
  have hlog_eq : U z =
      Real.log ((1 - ‖z‖ ^ 2) * ‖q z‖ / (1 - ‖B z‖ ^ 2) * ((1 + ‖C z‖ ^ 2) / 2)) := by
    dsimp [U]
    rw [if_pos hz,
      Real.log_mul (ne_of_gt (div_pos (mul_pos h1z hqz) h1B)) (ne_of_gt (div_pos h1C two_pos)),
      Real.log_div (ne_of_gt (mul_pos h1z hqz)) (ne_of_gt h1B),
      Real.log_mul (ne_of_gt h1z) (ne_of_gt hqz),
      Real.log_div (ne_of_gt h1C) (by norm_num)]
    ring
  rw [hlog_eq] at hUz
  have hpos_arg : 0 < (1 - ‖z‖ ^ 2) * ‖q z‖ / (1 - ‖B z‖ ^ 2) * ((1 + ‖C z‖ ^ 2) / 2) :=
    mul_pos (div_pos (mul_pos h1z hqz) h1B) (div_pos h1C two_pos)
  have hge1 : 1 ≤ (1 - ‖z‖ ^ 2) * ‖q z‖ / (1 - ‖B z‖ ^ 2) * ((1 + ‖C z‖ ^ 2) / 2) :=
    (Real.log_nonneg_iff hpos_arg).mp hUz
  have hratio : 2 / (1 + ‖C z‖ ^ 2) ≤ (1 - ‖z‖ ^ 2) * ‖q z‖ / (1 - ‖B z‖ ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_right hge1 (le_of_lt (div_pos two_pos h1C))
    have hsimp :
        (1 - ‖z‖ ^ 2) * ‖q z‖ / (1 - ‖B z‖ ^ 2) * ((1 + ‖C z‖ ^ 2) / 2) * (2 / (1 + ‖C z‖ ^ 2)) =
        (1 - ‖z‖ ^ 2) * ‖q z‖ / (1 - ‖B z‖ ^ 2) := by
      field_simp [ne_of_gt h1B, ne_of_gt h1C]
    linarith [hmul, hsimp]
  have hfacz : ‖deriv B z‖ = ‖C z‖ * ‖q z‖ := by rw [hfac z hz, norm_mul]
  rw [hfacz]
  have hmul := mul_le_mul_of_nonneg_left hratio (norm_nonneg (C z))
  calc
    2 * ‖C z‖ / (1 + ‖C z‖ ^ 2) = ‖C z‖ * (2 / (1 + ‖C z‖ ^ 2)) := by ring
    _ ≤ ‖C z‖ * ((1 - ‖z‖ ^ 2) * ‖q z‖ / (1 - ‖B z‖ ^ 2)) := hmul
    _ = (1 - ‖z‖ ^ 2) * (‖C z‖ * ‖q z‖) / (1 - ‖B z‖ ^ 2) := by ring

/-! ### Part 5: Explicit Critical Factorization, Rouché Counting & Critical-Product Bound (`eq:blaschke-prod`) -/

private lemma poly_logderiv_eq_sum_roots (p : ℂ[X]) (hp : p ≠ 0) (z : ℂ) (hz : p.eval z ≠ 0) :
    p.derivative.eval z / p.eval z = (p.roots.map (fun r : ℂ => (z - r)⁻¹)).sum := by
  have hcard : p.roots.card = p.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hfac : p = C p.leadingCoeff * (p.roots.map (fun r => X - C r)).prod :=
    (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcard).symm
  have hlead : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  have haux : ∀ (s : Multiset ℂ) (a : ℂ), a ≠ 0 →
      (∀ r ∈ s, z - r ≠ 0) →
      let q : ℂ[X] := C a * (s.map (fun r => X - C r)).prod
      q.derivative.eval z / q.eval z = (s.map (fun r => (z - r)⁻¹)).sum := by
    intro s
    induction s using Multiset.induction_on with
    | empty =>
      intro a ha _
      simp [Polynomial.derivative_C]
    | @cons r s ih =>
      intro a ha hne
      dsimp only
      have hzr : z - r ≠ 0 := hne r (Multiset.mem_cons_self r s)
      have hnes : ∀ r' ∈ s, z - r' ≠ 0 := fun r' hr' => hne r' (Multiset.mem_cons_of_mem hr')
      set qs : ℂ[X] := C a * (s.map (fun r' => X - C r')).prod
      have hqs_ne : qs.eval z ≠ 0 := by
        dsimp [qs]
        rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod]
        refine mul_ne_zero ha (Multiset.prod_ne_zero ?_)
        intro hx
        rcases Multiset.mem_map.mp hx with ⟨p', hp', h0⟩
        rcases Multiset.mem_map.mp hp' with ⟨r', hr', rfl⟩
        exact hnes r' hr' (by simpa using h0)
      have hq_eq : C a * ((r ::ₘ s).map (fun r' => X - C r')).prod = (X - C r) * qs := by
        simp [qs, Multiset.map_cons, Multiset.prod_cons]
        ring
      rw [hq_eq, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
        Polynomial.derivative_C, sub_zero, one_mul,
        Multiset.map_cons, Multiset.sum_cons]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C]
      have hih := ih a ha hnes
      change qs.derivative.eval z / qs.eval z = (s.map (fun r => (z - r)⁻¹)).sum at hih
      rw [← hih]
      field_simp [hzr, hqs_ne]
  have hne_roots : ∀ r ∈ p.roots, z - r ≠ 0 := by
    intro r hr h0
    have hzr : z = r := sub_eq_zero.mp h0
    rw [hzr] at hz
    exact hz ((Polynomial.mem_roots hp).mp hr)
  have hres := haux p.roots p.leadingCoeff hlead hne_roots
  dsimp only at hres
  rwa [← hfac] at hres

private lemma two_le_count_roots_of_eval_and_deriv_zero {p : ℂ[X]} (hp : p ≠ 0) {c : ℂ}
    (h1 : p.eval c = 0) (h2 : p.derivative.eval c = 0) :
    2 ≤ p.roots.count c := by
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr h1
  have hq_ne : q ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hq; exact hp hq
  have hq_eval : q.eval c = 0 := by
    have hd := congr_arg (fun r => r.derivative.eval c) hq
    simp [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, h2] at hd
    exact hd.symm
  obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.mpr hq_eval
  have hr_ne : r ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hr; exact hq_ne hr
  have hp_eq : p = (X - C c) * ((X - C c) * r) := by rw [hq, hr]
  have hmul1 : (X - C c) * r ≠ 0 := mul_ne_zero (Polynomial.X_sub_C_ne_zero c) hr_ne
  rw [hp_eq, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero c) hmul1),
    Polynomial.roots_mul hmul1, Polynomial.roots_X_sub_C]
  simp only [Multiset.count_add, Multiset.count_singleton_self]
  omega

private lemma blaschke_rational_repr {ι : Type*} (S : Finset ι)
    (lam : ℂ) (a : ι → ℂ) (ha : ∀ k ∈ S, ‖a k‖ < 1) :
    let B : ℂ → ℂ := fun z => lam * ∏ k ∈ S, (z - a k) / (1 - star (a k) * z)
    let PB : ℂ[X] := C lam * ∏ k ∈ S, (X - C (a k))
    let QB : ℂ[X] := ∏ k ∈ S, (1 - C (star (a k)) * X)
    let NB : ℂ[X] := PB.derivative * QB - PB * QB.derivative
    (∀ z ∈ Metric.closedBall (0 : ℂ) 1, QB.eval z ≠ 0) ∧
    (∀ z ∈ Metric.closedBall (0 : ℂ) 1, B z = PB.eval z / QB.eval z) ∧
    (∀ z ∈ Metric.closedBall (0 : ℂ) 1, deriv B z = NB.eval z / (QB.eval z) ^ 2) := by
  dsimp only
  set B : ℂ → ℂ := fun z => lam * ∏ k ∈ S, (z - a k) / (1 - star (a k) * z)
  set PB : ℂ[X] := C lam * ∏ k ∈ S, (X - C (a k))
  set QB : ℂ[X] := ∏ k ∈ S, (1 - C (star (a k)) * X)
  set NB : ℂ[X] := PB.derivative * QB - PB * QB.derivative
  obtain ⟨R, hR1, hden_R⟩ := exists_radius_gt_one_blaschke S a ha
  have hQB_ne_R : ∀ z ∈ Metric.ball (0 : ℂ) R, QB.eval z ≠ 0 := by
    intro z hz
    dsimp [QB]
    rw [Polynomial.eval_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun k hk => by simpa using hden_R k hk z hz)
  have hB_eq_R : ∀ z ∈ Metric.ball (0 : ℂ) R, B z = PB.eval z / QB.eval z := by
    intro z _
    dsimp [B, PB, QB]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_prod,
      Finset.prod_div_distrib, mul_div_assoc]
    congr 2 <;> refine Finset.prod_congr rfl (fun k _ => by simp)
  refine ⟨fun z hz => hQB_ne_R z (Metric.closedBall_subset_ball hR1 hz),
    fun z hz => hB_eq_R z (Metric.closedBall_subset_ball hR1 hz), ?_⟩
  intro z hz
  have hz_R : z ∈ Metric.ball (0 : ℂ) R := Metric.closedBall_subset_ball hR1 hz
  have hev : B =ᶠ[𝓝 z] fun w => PB.eval w / QB.eval w :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz_R) hB_eq_R
  rw [hev.deriv_eq]
  have hd : HasDerivAt (fun w => PB.eval w / QB.eval w)
      ((PB.derivative.eval z * QB.eval z - PB.eval z * QB.derivative.eval z) / (QB.eval z) ^ 2) z :=
    (PB.hasDerivAt z).div (QB.hasDerivAt z) (hQB_ne_R z hz_R)
  rw [hd.deriv]
  simp [NB]

/-- Explicit critical-point multiset factorization of any finite Blaschke product `B` on `𝔻`:
    there exists a finite tuple `u : Fin m → ℂ` of critical copies in `𝔻` (counted with
    multiplicity in `B'`) and a holomorphic nonvanishing `q` on `𝔻` with `B' = C * q`,
    where `C(z) = ∏ j, (z - u j) / (1 - star (u j) * z)`. -/
theorem blaschke_critical_factorization {ι : Type*} (S : Finset ι) (hS : S.Nonempty)
    (lam : ℂ) (hlam : ‖lam‖ = 1) (a : ι → ℂ) (ha : ∀ k ∈ S, ‖a k‖ < 1) :
    let B : ℂ → ℂ := fun z => lam * ∏ k ∈ S, (z - a k) / (1 - star (a k) * z)
    ∃ (m : ℕ) (u : Fin m → ℂ) (q : ℂ → ℂ),
      (∀ j, ‖u j‖ < 1) ∧
      DifferentiableOn ℂ q (Metric.ball 0 1) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, q z ≠ 0) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        deriv B z = (∏ j : Fin m, (z - u j) / (1 - star (u j) * z)) * q z) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, deriv B z = 0 ↔ ∃ j, u j = z) := by
  dsimp only
  set B : ℂ → ℂ := fun z => lam * ∏ k ∈ S, (z - a k) / (1 - star (a k) * z)
  set PB : ℂ[X] := C lam * ∏ k ∈ S, (X - C (a k))
  set QB : ℂ[X] := ∏ k ∈ S, (1 - C (star (a k)) * X)
  set NB : ℂ[X] := PB.derivative * QB - PB * QB.derivative
  obtain ⟨hQB_ne, _, hB'_eq⟩ := blaschke_rational_repr S lam a ha
  change ∀ z ∈ Metric.closedBall (0 : ℂ) 1, QB.eval z ≠ 0 at hQB_ne
  change ∀ z ∈ Metric.closedBall (0 : ℂ) 1, deriv B z = NB.eval z / (QB.eval z) ^ 2 at hB'_eq
  have hNB_ne : NB ≠ 0 := by
    intro h0
    have h1 : (1 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by simp
    have hderiv1 : deriv B 1 = 0 := by
      rw [hB'_eq 1 h1, h0, Polynomial.eval_zero, zero_div]
    have hbd := lemma_2_3_blaschke_boundary_modulus_and_deriv S lam hlam a ha 1 (by simp)
    have hpos : 0 < ∑ k ∈ S, (1 - ‖a k‖ ^ 2) / ‖(1 : ℂ) - a k‖ ^ 2 := by
      refine Finset.sum_pos (fun k hk => ?_) hS
      have hak := ha k hk
      have hne : (1 : ℂ) - a k ≠ 0 := by
        intro heq
        have : a k = 1 := (sub_eq_zero.mp heq).symm
        rw [this, norm_one] at hak
        exact lt_irrefl 1 hak
      exact div_pos (by nlinarith [norm_nonneg (a k)]) (sq_pos_of_pos (norm_pos_iff.mpr hne))
    have hnorm1 : ‖deriv B 1‖ = 0 := by rw [hderiv1, norm_zero]
    linarith [hbd.2]
  have hcard : NB.roots.card = NB.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hNB_fac : NB = C NB.leadingCoeff * (NB.roots.map (fun r => X - C r)).prod :=
    (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcard).symm
  set crit : Multiset ℂ := NB.roots.filter (fun r => ‖r‖ < 1)
  set outer : Multiset ℂ := NB.roots.filter (fun r => ¬ ‖r‖ < 1)
  have hroots_split : NB.roots = crit + outer := (Multiset.filter_add_not _ NB.roots).symm
  obtain ⟨L, hL⟩ := Quotient.exists_rep crit
  set m : ℕ := L.length
  set u : Fin m → ℂ := fun j => L.get j
  have hu_multiset : ((List.ofFn u : List ℂ) : Multiset ℂ) = crit := by
    have hof : List.ofFn u = L := List.ofFn_get L
    rw [hof]
    exact hL
  have hu_lt : ∀ j : Fin m, ‖u j‖ < 1 := by
    intro j
    have hj_mem : u j ∈ crit := by
      rw [← hu_multiset]
      exact Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨j, rfl⟩)
    exact (Multiset.mem_filter.mp hj_mem).2
  set q : ℂ → ℂ := fun z =>
    NB.leadingCoeff * (∏ j : Fin m, (1 - star (u j) * z)) *
      (outer.map (fun r => z - r)).prod / (QB.eval z) ^ 2
  have hq_diff : DifferentiableOn ℂ q (Metric.ball 0 1) := by
    dsimp [q]
    have h1 : DifferentiableOn ℂ (fun z => ∏ j : Fin m, (1 - star (u j) * z)) (Metric.ball 0 1) :=
      DifferentiableOn.fun_finsetProd (fun j _ =>
        (differentiableOn_const (1 : ℂ)).fun_sub ((differentiableOn_const (star (u j))).fun_mul differentiableOn_id))
    have h2 : DifferentiableOn ℂ (fun z => (outer.map (fun r => z - r)).prod) (Metric.ball 0 1) := by
      have hpoly : (fun z : ℂ => (outer.map (fun r => z - r)).prod) =
          fun z => (outer.map (fun r => X - C r)).prod.eval z := by
        ext z
        rw [Polynomial.eval_multiset_prod, Multiset.map_map]
        congr 1
        exact Multiset.map_congr rfl (fun r _ => by simp)
      rw [hpoly]
      exact (outer.map (fun r => X - C r)).prod.differentiable.differentiableOn
    refine (((differentiableOn_const NB.leadingCoeff).mul h1).mul h2).div
      ((QB.differentiable.differentiableOn).pow 2) ?_
    intro z hz
    exact pow_ne_zero 2 (hQB_ne z (Metric.ball_subset_closedBall hz))
  have hq_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, q z ≠ 0 := by
    intro z hz
    have hz1 : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    dsimp [q]
    refine div_ne_zero (mul_ne_zero (mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hNB_ne) ?_) ?_)
      (pow_ne_zero 2 (hQB_ne z (Metric.ball_subset_closedBall hz)))
    · exact Finset.prod_ne_zero_iff.mpr (fun j _ =>
        blaschke_factor_den_ne_zero (hu_lt j) (le_of_lt hz1))
    · refine Multiset.prod_ne_zero ?_
      intro hx
      rcases Multiset.mem_map.mp hx with ⟨r, hr, h0⟩
      have hr1 : 1 ≤ ‖r‖ := not_lt.mp (Multiset.mem_filter.mp hr).2
      have hzr : z = r := sub_eq_zero.mp h0
      rw [hzr] at hz1
      linarith
  have hfac : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      deriv B z = (∏ j : Fin m, (z - u j) / (1 - star (u j) * z)) * q z := by
    intro z hz
    have hz1 : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    rw [hB'_eq z (Metric.ball_subset_closedBall hz)]
    have hprod_cancel :
        (∏ j : Fin m, (z - u j) / (1 - star (u j) * z)) * (∏ j : Fin m, (1 - star (u j) * z)) =
          ∏ j : Fin m, (z - u j) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun j _ => ?_)
      exact div_mul_cancel₀ _ (blaschke_factor_den_ne_zero (hu_lt j) (le_of_lt hz1))
    have hcrit_prod : (∏ j : Fin m, (z - u j)) = (crit.map (fun r => z - r)).prod := by
      rw [← hu_multiset]
      simp [Multiset.map_coe, Multiset.prod_coe, List.prod_ofFn]
    have hNB_eval : NB.eval z =
        NB.leadingCoeff * (crit.map (fun r => z - r)).prod * (outer.map (fun r => z - r)).prod := by
      conv_lhs => rw [hNB_fac]
      rw [Polynomial.eval_mul, Polynomial.eval_C, hroots_split, Multiset.map_add,
        Multiset.prod_add, Polynomial.eval_mul, Polynomial.eval_multiset_prod,
        Polynomial.eval_multiset_prod, Multiset.map_map, Multiset.map_map, mul_assoc]
      congr 2
      · congr 1; exact Multiset.map_congr rfl (fun r _ => by simp)
      · congr 1; exact Multiset.map_congr rfl (fun r _ => by simp)
    dsimp [q]
    rw [hNB_eval, ← hcrit_prod, ← hprod_cancel]
    simp only [Complex.star_def]
    ring
  refine ⟨m, u, q, hu_lt, hq_diff, hq_ne, hfac, ?_⟩
  intro z hz
  have hz1 : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  rw [hfac z hz, mul_eq_zero]
  constructor
  · intro h0
    have hprod0 := h0.resolve_right (hq_ne z hz)
    rcases Finset.prod_eq_zero_iff.mp hprod0 with ⟨j, _, hj⟩
    have hnum0 := (div_eq_zero_iff.mp hj).resolve_right
      (blaschke_factor_den_ne_zero (hu_lt j) (le_of_lt hz1))
    exact ⟨j, (sub_eq_zero.mp hnum0).symm⟩
  · rintro ⟨j, rfl⟩
    left
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)

/-- Lemma 2.3 (`lem:blaschke`), critical-product bound (`eq:blaschke-prod`):
    if a finite Blaschke product `B` with `B(0) = 0` has a continuous radial lift along `[0, σ)`
    (`0 < σ < 1`) converging to a critical point `c ∈ 𝔻` (`B'(c) = 0`), then its critical copies
    `u : Fin m → ℂ` in `𝔻` (counted with multiplicity) satisfy `∏ j, ‖u j‖ ≤ √σ` and
    `∏ j, ‖u j‖² ≤ σ`. -/
theorem lemma_2_3_blaschke_critical_product {ι : Type*} (S : Finset ι) (hS : S.Nonempty)
    (lam : ℂ) (hlam : ‖lam‖ = 1) (a : ι → ℂ) (ha : ∀ k ∈ S, ‖a k‖ < 1)
    (hB0 : (lam * ∏ k ∈ S, ((0 : ℂ) - a k) / (1 - star (a k) * 0)) = 0)
    (σ : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (γ : ℝ → ℂ) (hγ_cont : ContinuousOn γ (Set.Ico 0 1))
    (hγ_ball : ∀ t ∈ Set.Ico (0 : ℝ) 1, γ t ∈ Metric.ball (0 : ℂ) 1)
    (hγ0 : γ 0 = 0)
    (hγ_val : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      (lam * ∏ k ∈ S, (γ t - a k) / (1 - star (a k) * γ t)) = (t : ℂ) * (σ : ℂ))
    (c : ℂ) (hc_ball : c ∈ Metric.ball (0 : ℂ) 1)
    (hγ_lim : Tendsto γ (𝓝[<] 1) (𝓝 c))
    (hc_crit : deriv (fun z => lam * ∏ k ∈ S, (z - a k) / (1 - star (a k) * z)) c = 0) :
    let B : ℂ → ℂ := fun z => lam * ∏ k ∈ S, (z - a k) / (1 - star (a k) * z)
    ∃ (m : ℕ) (u : Fin m → ℂ) (q : ℂ → ℂ),
      (∀ j, ‖u j‖ < 1) ∧
      DifferentiableOn ℂ q (Metric.ball 0 1) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, q z ≠ 0) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        deriv B z = (∏ j : Fin m, (z - u j) / (1 - star (u j) * z)) * q z) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, deriv B z = 0 ↔ ∃ j, u j = z) ∧
      (∏ j : Fin m, ‖u j‖) ≤ Real.sqrt σ ∧
      (∏ j : Fin m, ‖u j‖ ^ 2) ≤ σ := by
  dsimp only
  set B : ℂ → ℂ := fun z => lam * ∏ k ∈ S, (z - a k) / (1 - star (a k) * z)
  set PB : ℂ[X] := C lam * ∏ k ∈ S, (X - C (a k))
  set QB : ℂ[X] := ∏ k ∈ S, (1 - C (star (a k)) * X)
  obtain ⟨hQB_ne, hB_rat, hB'_rat⟩ := blaschke_rational_repr S lam a ha
  change ∀ z ∈ Metric.closedBall (0 : ℂ) 1, QB.eval z ≠ 0 at hQB_ne
  change ∀ z ∈ Metric.closedBall (0 : ℂ) 1, B z = PB.eval z / QB.eval z at hB_rat
  change ∀ z ∈ Metric.closedBall (0 : ℂ) 1, deriv B z = (PB.derivative * QB - PB * QB.derivative).eval z / (QB.eval z) ^ 2 at hB'_rat
  change B 0 = 0 at hB0
  change ∀ t ∈ Set.Ico (0 : ℝ) 1, B (γ t) = (t : ℂ) * (σ : ℂ) at hγ_val
  obtain ⟨RB, hRB1, hB_den⟩ := exists_radius_gt_one_blaschke S a ha
  have hB_diff_R : DifferentiableOn ℂ B (Metric.ball 0 RB) :=
    blaschke_differentiableOn_ball S lam a hB_den
  have hB_diff : DifferentiableOn ℂ B (Metric.ball 0 1) :=
    hB_diff_R.mono (Metric.ball_subset_ball (le_of_lt hRB1))
  have hB_maps : MapsTo B (Metric.ball 0 1) (Metric.closedBall 0 1) := fun z hz => by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact blaschke_norm_le_one S lam hlam a ha hz
  -- Step 1: Prove `‖deriv B 0‖ ≤ 2 r / (1 + r²)` where `r = √σ`
  set r : ℝ := Real.sqrt σ
  have hr0 : 0 < r := Real.sqrt_pos.mpr hσ0
  have hr1 : r < 1 := by
    have : Real.sqrt σ < Real.sqrt 1 := Real.sqrt_lt_sqrt (le_of_lt hσ0) hσ1
    simpa [r] using this
  have hr_sq : r ^ 2 = σ := Real.sq_sqrt (le_of_lt hσ0)
  have hderiv0_le : ‖deriv B 0‖ ≤ 2 * r / (1 + r ^ 2) := by
    by_contra hgt
    push Not at hgt
    -- Apply `lemma_2_3_blaschke_schwarz_pick_lower` to `g = dslope B 0`
    set g : ℂ → ℂ := dslope B 0
    have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) :=
      (Complex.differentiableOn_dslope (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))).mpr hB_diff
    have hg_maps : MapsTo g (Metric.ball 0 1) (Metric.closedBall 0 1) := by
      intro z hz
      rw [Metric.mem_closedBall, dist_zero_right]
      have hle := Complex.norm_dslope_le_div_of_mapsTo_ball hB_diff (by simpa [hB0] using hB_maps) hz
      simpa [g] using hle
    have hg0 : g 0 = deriv B 0 := dslope_same B 0
    have hsp := lemma_2_3_blaschke_schwarz_pick_lower g hg_diff hg_maps r hr0 hr1 (by rwa [hg0])
    have hB_eq_zg : ∀ z : ℂ, B z = z * g z := fun z => by
      by_cases hz0 : z = 0
      · simp [hz0, hB0]
      · simp [g, dslope_of_ne _ hz0, slope_def_field, hB0, mul_div_cancel₀ _ hz0]
    have hB_sph_gt : ∀ z ∈ Metric.sphere (0 : ℂ) r, σ < ‖B z‖ := by
      intro z hz
      rw [hB_eq_zg z, ← hr_sq]
      exact hsp.2 z hz
    -- Uniform margin `2 * ε` on `sphere 0 r`
    have hB_cont_sph : ContinuousOn (fun z => ‖B z‖) (Metric.sphere 0 r) :=
      (hB_diff.continuousOn.mono (Metric.sphere_subset_closedBall.trans
        (Metric.closedBall_subset_ball hr1))).norm
    obtain ⟨zmin, hzmin_sph, hzmin⟩ :=
      (isCompact_sphere (0 : ℂ) r).exists_isMinOn (NormedSpace.sphere_nonempty.mpr (le_of_lt hr0)) hB_cont_sph
    set ε : ℝ := (‖B zmin‖ - σ) / 2
    have hε_pos : 0 < ε := half_pos (sub_pos.mpr (hB_sph_gt zmin hzmin_sph))
    have hB_sph_margin : ∀ z ∈ Metric.sphere (0 : ℂ) r, σ + 2 * ε ≤ ‖B z‖ := by
      intro z hz
      have hle : ‖B zmin‖ ≤ ‖B z‖ := hzmin hz
      dsimp [ε]
      linarith
    -- Continuous/Lipschitz integer-valued root counter via `circleIntegral` on `ball 0 (σ + ε)`
    have hB'_cont_sph : ContinuousOn (fun z => ‖deriv B z‖) (Metric.sphere 0 r) :=
      (((hB_diff_R.analyticOnNhd Metric.isOpen_ball).deriv.continuousOn).mono
        (Metric.sphere_subset_closedBall.trans (Metric.closedBall_subset_ball (lt_trans hr1 hRB1)))).norm
    obtain ⟨zmax, _, hzmax⟩ :=
      (isCompact_sphere (0 : ℂ) r).exists_isMaxOn (NormedSpace.sphere_nonempty.mpr (le_of_lt hr0)) hB'_cont_sph
    set M : ℝ := ‖deriv B zmax‖
    have hM_nn : 0 ≤ M := norm_nonneg _
    have hB'_le_M : ∀ z ∈ Metric.sphere (0 : ℂ) r, ‖deriv B z‖ ≤ M := fun z hz => hzmax hz
    set Pw : ℂ → ℂ[X] := fun w => PB - C w * QB
    have hPw_count : ∀ w ∈ Metric.ball (0 : ℂ) (σ + ε),
        (2 * Real.pi * Complex.I)⁻¹ * (∮ z in C(0, r), deriv B z / (B z - w)) =
          (((Pw w).roots.filter (fun α => ‖α‖ < r)).card : ℂ) := by
      intro w hw
      have hw_lt : ‖w‖ < σ + ε := by simpa [Metric.mem_ball, dist_zero_right] using hw
      have hBw_ne : ∀ z ∈ Metric.sphere (0 : ℂ) r, B z - w ≠ 0 := by
        intro z hz h0
        have heq : B z = w := sub_eq_zero.mp h0
        have := hB_sph_margin z hz
        rw [heq] at this
        linarith
      have hPw_ne_sph : ∀ z ∈ Metric.sphere (0 : ℂ) r, (Pw w).eval z ≠ 0 := by
        intro z hz h0
        have hz_cb : z ∈ Metric.closedBall (0 : ℂ) 1 :=
          Metric.sphere_subset_closedBall.trans (Metric.closedBall_subset_closedBall (le_of_lt hr1)) hz
        have h1 : B z - w = (Pw w).eval z / QB.eval z := by
          rw [hB_rat z hz_cb]
          dsimp [Pw]
          simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
          field_simp [hQB_ne z hz_cb]
        exact hBw_ne z hz (by rw [h1, h0, zero_div])
      have hPw_ne : Pw w ≠ 0 := by
        intro h0
        have hz₀ : ((r : ℂ)) ∈ Metric.sphere (0 : ℂ) r := by
          rw [Metric.mem_sphere, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr0)]
        exact hPw_ne_sph (r : ℂ) hz₀ (by rw [h0, Polynomial.eval_zero])
      have hQB_poly_ne : QB ≠ 0 := by
        intro h0
        exact hQB_ne 0 (Metric.mem_closedBall_self zero_le_one) (by rw [h0, Polynomial.eval_zero])
      have hintegrand : ∀ z ∈ Metric.sphere (0 : ℂ) r,
          deriv B z / (B z - w) =
            ((Pw w).roots.map (fun α => (z - α)⁻¹)).sum -
              (QB.roots.map (fun β => (z - β)⁻¹)).sum := by
        intro z hz
        have hz_cb : z ∈ Metric.closedBall (0 : ℂ) 1 :=
          Metric.sphere_subset_closedBall.trans (Metric.closedBall_subset_closedBall (le_of_lt hr1)) hz
        have hlog1 := poly_logderiv_eq_sum_roots (Pw w) hPw_ne z (hPw_ne_sph z hz)
        have hlog2 := poly_logderiv_eq_sum_roots QB hQB_poly_ne z (hQB_ne z hz_cb)
        rw [← hlog1, ← hlog2, hB_rat z hz_cb, hB'_rat z hz_cb]
        have hQ_ne := hQB_ne z hz_cb
        have hP_ne := hPw_ne_sph z hz
        have hPw_eval : (Pw w).eval z = PB.eval z - w * QB.eval z := by simp [Pw]
        have hPw'_eval : (Pw w).derivative.eval z =
            PB.derivative.eval z - w * QB.derivative.eval z := by
          simp [Pw, Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_C]
        rw [hPw_eval] at hP_ne
        have hP_ne' : PB.eval z - QB.eval z * w ≠ 0 := by rwa [mul_comm (QB.eval z) w]
        rw [hPw_eval, hPw'_eval]
        simp only [Polynomial.eval_sub, Polynomial.eval_mul]
        field_simp [hQ_ne, hP_ne, hP_ne']
        ring
      have h2pi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
        exact_mod_cast Real.pi_ne_zero
      -- Helper: integrability & integral of sum of `(z - α)⁻¹` over `C(0, r)`
      have hci_ms : ∀ s : Multiset ℂ, (∀ α ∈ s, ‖α‖ ≠ r) →
          CircleIntegrable (fun z : ℂ => (s.map (fun α => (z - α)⁻¹)).sum) 0 r := by
        intro s hs_ne
        refine ContinuousOn.circleIntegrable (le_of_lt hr0) ?_
        revert hs_ne
        induction s using Multiset.induction_on with
        | empty =>
          intro _; simpa using continuousOn_const
        | @cons β t iht =>
          intro hs_ne
          have hβ_ne : ‖β‖ ≠ r := hs_ne β (Multiset.mem_cons_self β t)
          have ht_ne : ∀ γ ∈ t, ‖γ‖ ≠ r := fun γ hγ => hs_ne γ (Multiset.mem_cons_of_mem hγ)
          have hcβ : ContinuousOn (fun z : ℂ => (z - β)⁻¹) (Metric.sphere 0 r) := by
            refine (continuousOn_id.sub continuousOn_const).inv₀ (fun z hz h0 => ?_)
            have hzb : z = β := sub_eq_zero.mp h0
            have hz_r : ‖z‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hz
            rw [hzb] at hz_r
            exact hβ_ne hz_r
          simpa [Multiset.map_cons, Multiset.sum_cons] using hcβ.fun_add (iht ht_ne)
      have hint_multiset : ∀ s : Multiset ℂ, (∀ α ∈ s, ‖α‖ ≠ r) →
          (∮ z in C(0, r), (s.map (fun α => (z - α)⁻¹)).sum) =
            (2 * Real.pi * Complex.I) * (((s.filter (fun α => ‖α‖ < r)).card : ℂ)) := by
        intro s
        induction s using Multiset.induction_on with
        | empty =>
          intro _
          simp [circleIntegral]
        | @cons α s ih =>
          intro hne
          have hα_ne : ‖α‖ ≠ r := hne α (Multiset.mem_cons_self α s)
          have hs_ne : ∀ β ∈ s, ‖β‖ ≠ r := fun β hβ => hne β (Multiset.mem_cons_of_mem hβ)
          have hci1 : CircleIntegrable (fun z : ℂ => (z - α)⁻¹) 0 r := by
            refine ContinuousOn.circleIntegrable (le_of_lt hr0) ?_
            refine continuousOn_id.sub continuousOn_const |>.inv₀ (fun z hz => ?_)
            intro h0
            have hza : z = α := sub_eq_zero.mp h0
            have hz_r : ‖z‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hz
            rw [hza] at hz_r
            exact hα_ne hz_r
          have hci2 : CircleIntegrable (fun z : ℂ => (s.map (fun β => (z - β)⁻¹)).sum) 0 r :=
            hci_ms s hs_ne
          have hcongr_add :
              (∮ z in C(0, r), ((α ::ₘ s).map (fun β => (z - β)⁻¹)).sum) =
                (∮ z in C(0, r), (z - α)⁻¹) +
                  (∮ z in C(0, r), (s.map (fun β => (z - β)⁻¹)).sum) := by
            simpa [Multiset.map_cons, Multiset.sum_cons] using circleIntegral.integral_add hci1 hci2
          rw [hcongr_add, ih hs_ne, Multiset.filter_cons]
          by_cases hlt : ‖α‖ < r
          · rw [if_pos hlt, Multiset.card_add, Multiset.card_singleton]
            have hball : α ∈ Metric.ball (0 : ℂ) r := by simpa [Metric.mem_ball, dist_zero_right] using hlt
            rw [circleIntegral.integral_sub_inv_of_mem_ball hball]
            push_cast
            ring
          · rw [if_neg hlt, zero_add]
            have hgt : r < ‖α‖ := lt_of_le_of_ne (not_lt.mp hlt) hα_ne.symm
            have hdiff_cb : DifferentiableOn ℂ (fun z : ℂ => (z - α)⁻¹) (Metric.closedBall 0 r) := by
              refine (differentiableOn_id.sub (differentiableOn_const α)).inv (fun z hz h0 => ?_)
              have hza : z = α := sub_eq_zero.mp h0
              have hz_le : ‖z‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
              rw [hza] at hz_le
              linarith
            have hzero : (∮ z in C(0, r), (z - α)⁻¹) = 0 :=
              (hdiff_cb.mono Metric.closure_ball_subset_closedBall).diffContOnCl.circleIntegral_eq_zero
                (le_of_lt hr0)
            rw [hzero, zero_add]
      have hPw_roots_ne : ∀ α ∈ (Pw w).roots, ‖α‖ ≠ r := by
        intro α hα heq
        have hsph : α ∈ Metric.sphere (0 : ℂ) r := by simpa [Metric.mem_sphere, dist_zero_right] using heq
        exact hPw_ne_sph α hsph ((Polynomial.mem_roots hPw_ne).mp hα)
      have hQB_roots_gt : ∀ β ∈ QB.roots, r < ‖β‖ := by
        intro β hβ
        by_contra hle
        push Not at hle
        have hcb : β ∈ Metric.closedBall (0 : ℂ) 1 := by
          rw [Metric.mem_closedBall, dist_zero_right]; linarith
        exact hQB_ne β hcb ((Polynomial.mem_roots hQB_poly_ne).mp hβ)
      have hQB_filter_empty : QB.roots.filter (fun β => ‖β‖ < r) = 0 := by
        rw [Multiset.filter_eq_nil]
        intro β hβ
        exact not_lt.mpr (le_of_lt (hQB_roots_gt β hβ))
      have hci_P : CircleIntegrable (fun z : ℂ => ((Pw w).roots.map (fun α => (z - α)⁻¹)).sum) 0 r :=
        hci_ms (Pw w).roots hPw_roots_ne
      have hci_Q : CircleIntegrable (fun z : ℂ => (QB.roots.map (fun β => (z - β)⁻¹)).sum) 0 r :=
        hci_ms QB.roots (fun β hβ => ne_of_gt (hQB_roots_gt β hβ))
      have hint_eq : (∮ z in C(0, r), deriv B z / (B z - w)) =
          (∮ z in C(0, r), ((Pw w).roots.map (fun α => (z - α)⁻¹)).sum) -
            (∮ z in C(0, r), (QB.roots.map (fun β => (z - β)⁻¹)).sum) := by
        rw [← circleIntegral.integral_sub hci_P hci_Q]
        exact circleIntegral.integral_congr (le_of_lt hr0) hintegrand
      rw [hint_eq, hint_multiset _ hPw_roots_ne,
        hint_multiset _ (fun β hβ => ne_of_gt (hQB_roots_gt β hβ)), hQB_filter_empty]
      simp only [Multiset.card_zero, Nat.cast_zero, mul_zero, sub_zero]
      field_simp [h2pi_ne]
    -- Lipschitz estimate on the root count along `[0, σ]`
    set Nnat : ℂ → ℕ := fun w => ((Pw w).roots.filter (fun α => ‖α‖ < r)).card
    have hLip : ∀ w₁ ∈ Metric.ball (0 : ℂ) (σ + ε), ∀ w₂ ∈ Metric.ball (0 : ℂ) (σ + ε),
        ‖(Nnat w₁ : ℂ) - (Nnat w₂ : ℂ)‖ ≤ (r * M / ε ^ 2) * ‖w₁ - w₂‖ := by
      intro w₁ hw₁ w₂ hw₂
      rw [← hPw_count w₁ hw₁, ← hPw_count w₂ hw₂, ← mul_sub]
      have hci : ∀ w ∈ Metric.ball (0 : ℂ) (σ + ε),
          CircleIntegrable (fun z => deriv B z / (B z - w)) 0 r := by
        intro w hw
        refine ContinuousOn.circleIntegrable (le_of_lt hr0) ?_
        have hw_lt : ‖w‖ < σ + ε := by simpa [Metric.mem_ball, dist_zero_right] using hw
        refine (((hB_diff_R.analyticOnNhd Metric.isOpen_ball).deriv.continuousOn).mono
          (Metric.sphere_subset_closedBall.trans (Metric.closedBall_subset_ball (lt_trans hr1 hRB1)))).div
          ((hB_diff.continuousOn.mono (Metric.sphere_subset_closedBall.trans
            (Metric.closedBall_subset_ball hr1))).sub continuousOn_const) ?_
        intro z hz h0
        have heq : B z = w := sub_eq_zero.mp h0
        have := hB_sph_margin z hz
        rw [heq] at this
        linarith
      rw [← circleIntegral.integral_sub (hci w₁ hw₁) (hci w₂ hw₂)]
      have hbound : ∀ z ∈ Metric.sphere (0 : ℂ) r,
          ‖deriv B z / (B z - w₁) - deriv B z / (B z - w₂)‖ ≤ M / ε ^ 2 * ‖w₁ - w₂‖ := by
        intro z hz
        have hw₁_lt : ‖w₁‖ < σ + ε := by simpa [Metric.mem_ball, dist_zero_right] using hw₁
        have hw₂_lt : ‖w₂‖ < σ + ε := by simpa [Metric.mem_ball, dist_zero_right] using hw₂
        have hm := hB_sph_margin z hz
        have h1 : ε ≤ ‖B z - w₁‖ := by
          have := norm_sub_norm_le (B z) w₁
          linarith
        have h2 : ε ≤ ‖B z - w₂‖ := by
          have := norm_sub_norm_le (B z) w₂
          linarith
        have hne1 : B z - w₁ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hε_pos h1)
        have hne2 : B z - w₂ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hε_pos h2)
        have hid : deriv B z / (B z - w₁) - deriv B z / (B z - w₂) =
            deriv B z * (w₁ - w₂) / ((B z - w₁) * (B z - w₂)) := by
          field_simp [hne1, hne2]; ring
        rw [hid, norm_div, norm_mul, norm_mul]
        have hden_ge : ε ^ 2 ≤ ‖B z - w₁‖ * ‖B z - w₂‖ := by nlinarith
        calc
          ‖deriv B z‖ * ‖w₁ - w₂‖ / (‖B z - w₁‖ * ‖B z - w₂‖)
              ≤ M * ‖w₁ - w₂‖ / (ε ^ 2) := by
                refine div_le_div₀ (mul_nonneg hM_nn (norm_nonneg _))
                  (mul_le_mul_of_nonneg_right (hB'_le_M z hz) (norm_nonneg _))
                  (sq_pos_of_pos hε_pos) hden_ge
          _ = M / ε ^ 2 * ‖w₁ - w₂‖ := by ring
      have hint_le := circleIntegral.norm_integral_le_of_norm_le_const (le_of_lt hr0) hbound
      rw [norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt Real.pi_pos), Complex.norm_I, mul_one]
      have h2pi_pos : 0 < 2 * Real.pi := by positivity
      calc
        (2 * Real.pi)⁻¹ * ‖∮ z in C(0, r), (deriv B z / (B z - w₁) - deriv B z / (B z - w₂))‖
            ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * r * (M / ε ^ 2 * ‖w₁ - w₂‖)) :=
              mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr (le_of_lt h2pi_pos))
        _ = r * M / ε ^ 2 * ‖w₁ - w₂‖ := by field_simp [ne_of_gt h2pi_pos]
    -- Step from `0` to `σ` in `K` equal increments so `Nnat σ = Nnat 0`
    obtain ⟨K, hK⟩ := exists_nat_gt ((r * M / ε ^ 2) * σ + 1)
    have hK_pos : 0 < K := by
      have hpos : 0 < (r * M / ε ^ 2) * σ + 1 := by positivity
      exact_mod_cast lt_trans hpos hK
    have hstep_eq : ∀ j : ℕ, j ≤ K → Nnat (((j : ℝ) / (K : ℝ) * σ : ℝ) : ℂ) = Nnat 0 := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        have hprev := ih (Nat.le_of_succ_le hj)
        set w1 : ℂ := ((((j + 1 : ℕ) : ℝ) / (K : ℝ) * σ : ℝ) : ℂ)
        set w0 : ℂ := (((j : ℝ) / (K : ℝ) * σ : ℝ) : ℂ)
        have hw1_ball : w1 ∈ Metric.ball (0 : ℂ) (σ + ε) := by
          rw [Metric.mem_ball, dist_zero_right, Complex.norm_real,
            Real.norm_of_nonneg (by positivity)]
          have hjK : ((j + 1 : ℕ) : ℝ) / (K : ℝ) ≤ 1 :=
            (div_le_one (by exact_mod_cast hK_pos)).mpr (by exact_mod_cast hj)
          nlinarith [hσ0, hε_pos]
        have hw0_ball : w0 ∈ Metric.ball (0 : ℂ) (σ + ε) := by
          rw [Metric.mem_ball, dist_zero_right, Complex.norm_real,
            Real.norm_of_nonneg (by positivity)]
          have hjK : (j : ℝ) / (K : ℝ) ≤ 1 :=
            (div_le_one (by exact_mod_cast hK_pos)).mpr (by exact_mod_cast Nat.le_of_succ_le hj)
          nlinarith [hσ0, hε_pos]
        have hdiff_norm : ‖w1 - w0‖ = σ / (K : ℝ) := by
          have hsub : w1 - w0 = (((σ / (K : ℝ) : ℝ)) : ℂ) := by
            dsimp [w1, w0]
            rw [← Complex.ofReal_sub]
            congr 1
            push_cast
            field_simp [ne_of_gt (show (0 : ℝ) < (K : ℝ) by exact_mod_cast hK_pos)]
            ring
          rw [hsub, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have hlt1 : ‖(Nnat w1 : ℂ) - (Nnat w0 : ℂ)‖ < 1 := by
          have h1 := hLip w1 hw1_ball w0 hw0_ball
          rw [hdiff_norm] at h1
          have hK_real : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
          have h2 : (r * M / ε ^ 2) * (σ / (K : ℝ)) < 1 := by
            rw [show (r * M / ε ^ 2) * (σ / (K : ℝ)) = ((r * M / ε ^ 2) * σ) / (K : ℝ) by ring,
              div_lt_one hK_real]
            linarith
          linarith
        have heq_nat : Nnat w1 = Nnat w0 := by
          have hreal : |((Nnat w1 : ℝ) - (Nnat w0 : ℝ))| < 1 := by
            rwa [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_sub,
              Complex.norm_real, Real.norm_eq_abs] at hlt1
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt'
          · have h1 : (Nnat w1 : ℝ) + 1 ≤ (Nnat w0 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
            rw [abs_of_neg (by linarith)] at hreal
            linarith
          · have h1 : (Nnat w0 : ℝ) + 1 ≤ (Nnat w1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt'
            rw [abs_of_pos (by linarith)] at hreal
            linarith
        exact heq_nat.trans hprev
    have hNσ_eq_N0 : Nnat (σ : ℂ) = Nnat 0 := by
      have h := hstep_eq K le_rfl
      have hK_ne : (K : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hK_pos
      simpa [div_self hK_ne, one_mul] using h
    -- Compute `Nnat 0 = 1`
    have hN0_eq1 : Nnat 0 = 1 := by
      dsimp [Nnat, Pw]
      simp only [map_zero, zero_mul, sub_zero]
      have hPB_ne : PB ≠ 0 := by
        intro h0
        have h1 : B zmin = 0 := by
          rw [hB_rat zmin (Metric.sphere_subset_closedBall.trans
            (Metric.closedBall_subset_closedBall (le_of_lt hr1)) hzmin_sph), h0,
            Polynomial.eval_zero, zero_div]
        have := hB_sph_gt zmin hzmin_sph
        rw [h1, norm_zero] at this
        linarith
      have hPB0 : PB.eval 0 = 0 := by
        have h1 := hB_rat 0 (Metric.mem_closedBall_self zero_le_one)
        rw [hB0] at h1
        exact (div_eq_zero_iff.mp h1.symm).resolve_right (hQB_ne 0 (Metric.mem_closedBall_self zero_le_one))
      have hPB'0_ne : PB.derivative.eval 0 ≠ 0 := by
        intro h0
        have hd0 := hB'_rat 0 (Metric.mem_closedBall_self zero_le_one)
        have hNB0 : (PB.derivative * QB - PB * QB.derivative).eval 0 = 0 := by
          simp [h0, hPB0]
        rw [hNB0, zero_div] at hd0
        have hpos : 0 < 2 * r / (1 + r ^ 2) := by positivity
        rw [hd0, norm_zero] at hgt
        linarith
      have honly0 : ∀ α ∈ PB.roots.filter (fun α => ‖α‖ < r), α = 0 := by
        intro α hα
        rcases Multiset.mem_filter.mp hα with ⟨hroot, hlt⟩
        have hα_cb : α ∈ Metric.closedBall (0 : ℂ) r := by
          rw [Metric.mem_closedBall, dist_zero_right]; exact le_of_lt hlt
        have hα_cb1 : α ∈ Metric.closedBall (0 : ℂ) 1 :=
          Metric.closedBall_subset_closedBall (le_of_lt hr1) hα_cb
        have hBα : B α = 0 := by
          rw [hB_rat α hα_cb1, (Polynomial.mem_roots hPB_ne).mp hroot, zero_div]
        rw [hB_eq_zg α, mul_eq_zero] at hBα
        exact hBα.resolve_right (hsp.1 α hα_cb).2
      have hcount0_eq1 : PB.roots.count 0 = 1 := by
        obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hPB0
        have hq_ne : q ≠ 0 := by intro h0; rw [h0, mul_zero] at hq; exact hPB_ne hq
        have hq0_ne : q.eval 0 ≠ 0 := by
          intro h0
          have hd := congr_arg (fun p => p.derivative.eval 0) hq
          simp [Polynomial.derivative_mul, h0] at hd
          exact hPB'0_ne hd
        rw [hq, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero 0) hq_ne),
          Polynomial.roots_X_sub_C, Multiset.count_add, Multiset.count_singleton_self]
        have hq_count0 : q.roots.count 0 = 0 :=
          Multiset.count_eq_zero.mpr (fun hmem => hq0_ne ((Polynomial.mem_roots hq_ne).mp hmem))
        omega
      have hfilt_eq : PB.roots.filter (fun α => ‖α‖ < r) = {0} := by
        ext α
        by_cases hα0 : α = 0
        · subst hα0
          rw [Multiset.count_filter_of_pos (by simpa using hr0), hcount0_eq1,
            Multiset.count_singleton_self]
        · rw [Multiset.count_singleton, if_neg hα0, Multiset.count_eq_zero]
          intro hmem
          exact hα0 (honly0 α hmem)
      rw [hfilt_eq, Multiset.card_singleton]
    -- Meanwhile, radial lift `γ` stays inside `ball 0 r`, so `c ∈ ball 0 r` is a double root of `Pw σ`!
    have hγ_stay : ∀ t ∈ Set.Ico (0 : ℝ) 1, γ t ∈ Metric.ball (0 : ℂ) r := by
      have hconn : IsConnected (γ '' Set.Ico (0 : ℝ) 1) :=
        (isConnected_Ico zero_lt_one).image γ hγ_cont
      set U₁ : Set ℂ := Metric.ball 0 r
      set U₂ : Set ℂ := (Metric.closedBall 0 r)ᶜ
      have hcov : γ '' Set.Ico (0 : ℝ) 1 ⊆ U₁ ∪ U₂ := by
        rintro _ ⟨t, ht, rfl⟩
        by_cases hlt : ‖γ t‖ < r
        · exact Or.inl (by simpa [U₁, Metric.mem_ball, dist_zero_right] using hlt)
        · right
          dsimp [U₂]
          rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right]
          intro hle
          have hsph : γ t ∈ Metric.sphere (0 : ℂ) r := by
            rw [Metric.mem_sphere, dist_zero_right]; linarith
          have hgt_B := hB_sph_gt (γ t) hsph
          have hval : ‖B (γ t)‖ = t * σ := by
            rw [hγ_val t ht, norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg ht.1, Real.norm_of_nonneg (le_of_lt hσ0)]
          nlinarith [ht.2, hσ0]
      have hsub : γ '' Set.Ico (0 : ℝ) 1 ⊆ U₁ := by
        by_contra hnot
        obtain ⟨z₂, hz₂_im, hz₂_n1⟩ := Set.not_subset.mp hnot
        have hz₂_2 : z₂ ∈ U₂ := (hcov hz₂_im).resolve_left hz₂_n1
        have hne1 : ((γ '' Set.Ico (0 : ℝ) 1) ∩ U₁).Nonempty :=
          ⟨0, ⟨0, ⟨le_rfl, zero_lt_one⟩, hγ0⟩, Metric.mem_ball_self hr0⟩
        have hne2 : ((γ '' Set.Ico (0 : ℝ) 1) ∩ U₂).Nonempty := ⟨z₂, hz₂_im, hz₂_2⟩
        rcases hconn.isPreconnected U₁ U₂ Metric.isOpen_ball Metric.isClosed_closedBall.isOpen_compl
            hcov hne1 hne2 with ⟨z, _, hz1, hz2⟩
        exact hz2 (Metric.ball_subset_closedBall hz1)
      intro t ht
      exact hsub ⟨t, ht, rfl⟩
    have hc_cb_r : c ∈ Metric.closedBall (0 : ℂ) r := by
      have hev : ∀ᶠ t : ℝ in 𝓝[<] 1, γ t ∈ Metric.closedBall (0 : ℂ) r :=
        Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) (fun t ht =>
          Metric.ball_subset_closedBall (hγ_stay t ⟨le_of_lt ht.1, ht.2⟩))
      exact Metric.isClosed_closedBall.mem_of_tendsto hγ_lim hev
    have hBc_eq : B c = (σ : ℂ) := by
      have h1 : Tendsto (fun t : ℝ => B (γ t)) (𝓝[<] 1) (𝓝 (B c)) :=
        ((hB_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hc_ball)).continuousAt.tendsto).comp hγ_lim
      have h2 : Tendsto (fun t : ℝ => B (γ t)) (𝓝[<] 1) (𝓝 (σ : ℂ)) := by
        have hev : (fun t : ℝ => B (γ t)) =ᶠ[𝓝[<] 1] fun t : ℝ => (t : ℂ) * (σ : ℂ) :=
          Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) (fun t ht =>
            hγ_val t ⟨le_of_lt ht.1, ht.2⟩)
        have hlim : Tendsto (fun t : ℝ => (t : ℂ) * (σ : ℂ)) (𝓝[<] 1) (𝓝 (σ : ℂ)) := by
          simpa [one_mul] using
            ((Complex.continuous_ofReal.fun_mul continuous_const).tendsto 1).mono_left nhdsWithin_le_nhds
        exact hlim.congr' hev.symm
      exact tendsto_nhds_unique h1 h2
    have hc_ball_r : c ∈ Metric.ball (0 : ℂ) r := by
      rw [Metric.mem_closedBall, dist_zero_right] at hc_cb_r
      rw [Metric.mem_ball, dist_zero_right]
      rcases lt_or_eq_of_le hc_cb_r with hlt | heq
      · exact hlt
      · exfalso
        have hsph : c ∈ Metric.sphere (0 : ℂ) r := by simpa [Metric.mem_sphere, dist_zero_right] using heq
        have hgt_B := hB_sph_gt c hsph
        rw [hBc_eq, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hσ0)] at hgt_B
        exact lt_irrefl σ hgt_B
    have hPσ_ne : Pw (σ : ℂ) ≠ 0 := by
      intro h0
      have h1 := hB_rat zmin (Metric.sphere_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall (le_of_lt hr1)) hzmin_sph)
      have hev0 : PB.eval zmin - (σ : ℂ) * QB.eval zmin = 0 := by
        have := congr_arg (Polynomial.eval zmin) h0
        simpa [Pw] using this
      have hBzmin : B zmin = (σ : ℂ) := by
        rw [h1]
        have hQne := hQB_ne zmin (Metric.sphere_subset_closedBall.trans
          (Metric.closedBall_subset_closedBall (le_of_lt hr1)) hzmin_sph)
        rw [div_eq_iff hQne]
        linear_combination hev0
      have hgt_B := hB_sph_gt zmin hzmin_sph
      rw [hBzmin, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hσ0)] at hgt_B
      exact lt_irrefl σ hgt_B
    have hc_cb1 : c ∈ Metric.closedBall (0 : ℂ) 1 := Metric.ball_subset_closedBall hc_ball
    have hPσ_c : (Pw (σ : ℂ)).eval c = 0 := by
      have h1 := hB_rat c hc_cb1
      rw [hBc_eq] at h1
      have h2 := (div_eq_iff (hQB_ne c hc_cb1)).mp h1.symm
      simp only [Pw, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
      linear_combination h2
    have hPσ'_c : (Pw (σ : ℂ)).derivative.eval c = 0 := by
      have hd := hB'_rat c hc_cb1
      rw [hc_crit] at hd
      have hNB_c : (PB.derivative * QB - PB * QB.derivative).eval c = 0 :=
        (div_eq_zero_iff.mp hd.symm).resolve_right (pow_ne_zero 2 (hQB_ne c hc_cb1))
      have hPB_c : PB.eval c = (σ : ℂ) * QB.eval c := by
        have h1 := hB_rat c hc_cb1
        rw [hBc_eq] at h1
        exact (div_eq_iff (hQB_ne c hc_cb1)).mp h1.symm
      have hQ_ne := hQB_ne c hc_cb1
      simp only [Polynomial.eval_sub, Polynomial.eval_mul] at hNB_c
      have hfac_zero : (PB.derivative.eval c - (σ : ℂ) * QB.derivative.eval c) * QB.eval c = 0 := by
        rw [hPB_c] at hNB_c
        linear_combination hNB_c
      have hdiff0 := (mul_eq_zero.mp hfac_zero).resolve_right hQ_ne
      simpa [Pw, Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_C] using hdiff0
    have hmult2 : 2 ≤ (Pw (σ : ℂ)).roots.count c :=
      two_le_count_roots_of_eval_and_deriv_zero hPσ_ne hPσ_c hPσ'_c
    have hle_card : (Pw (σ : ℂ)).roots.count c ≤ Nnat (σ : ℂ) := by
      dsimp [Nnat]
      have hlt_r : ‖c‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hc_ball_r
      have hcnt : ((Pw (σ : ℂ)).roots.filter (fun α => ‖α‖ < r)).count c = (Pw (σ : ℂ)).roots.count c :=
        Multiset.count_filter_of_pos hlt_r
      rw [← hcnt]
      exact Multiset.count_le_card c _
    omega
  -- Step 2: Combine critical factorization + `lemma_2_3_blaschke_hyperbolic_deriv` at `0` + `lemma_2_3_blaschke_monotone`
  obtain ⟨m, u, q, hu_lt, hq_diff, hq_ne, hfac, hcrit_iff⟩ :=
    blaschke_critical_factorization S hS lam hlam a ha
  have hhyp := lemma_2_3_blaschke_hyperbolic_deriv S hS lam hlam a ha
    Finset.univ (1 : ℂ) (by simp) u (fun j _ => hu_lt j) q hq_diff hq_ne
    (by simpa [one_mul] using hfac) 0 (Metric.mem_ball_self zero_lt_one)
  have hC0_norm : ‖(1 : ℂ) * ∏ j : Fin m, ((0 : ℂ) - u j) / (1 - star (u j) * 0)‖ = ∏ j : Fin m, ‖u j‖ := by
    rw [one_mul, norm_prod]
    exact Finset.prod_congr rfl (fun j _ => by simp)
  change 2 * ‖(1 : ℂ) * ∏ j : Fin m, ((0 : ℂ) - u j) / (1 - star (u j) * 0)‖ /
      (1 + ‖(1 : ℂ) * ∏ j : Fin m, ((0 : ℂ) - u j) / (1 - star (u j) * 0)‖ ^ 2) ≤
      (1 - ‖(0 : ℂ)‖ ^ 2) * ‖deriv B 0‖ / (1 - ‖B 0‖ ^ 2) at hhyp
  rw [hC0_norm, hB0, norm_zero, zero_pow two_ne_zero, sub_zero, one_mul, div_one] at hhyp
  set p : ℝ := ∏ j : Fin m, ‖u j‖
  have hp0 : 0 ≤ p := Finset.prod_nonneg (fun j _ => norm_nonneg _)
  have hp1 : p ≤ 1 := Finset.prod_le_one₀ (fun j _ => norm_nonneg _) (fun j _ => le_of_lt (hu_lt j))
  have hle_r : p ≤ r :=
    lemma_2_3_blaschke_monotone hp0 hp1 (le_of_lt hr0) (le_of_lt hr1)
      (le_trans hhyp (by simpa [hr_sq] using hderiv0_le))
  have hsq_le : (∏ j : Fin m, ‖u j‖ ^ 2) ≤ σ := by
    rw [Finset.prod_pow, ← hr_sq]
    exact pow_le_pow_left₀ hp0 hle_r 2
  exact ⟨m, u, q, hu_lt, hq_diff, hq_ne, hfac, hcrit_iff, hle_r, hsq_le⟩

end DualSmale.Proofs
end
end
