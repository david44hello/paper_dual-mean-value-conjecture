/-
DualSmale — continuum Markov bound, scale-ratio deduction, and final asymptotic contradiction core.
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import DualSmale.Defs.Basic
public import DualSmale.Proofs.AffineAndEquality
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

noncomputable section

namespace DualSmale.Proofs

open DualSmale Polynomial Filter Set
open scoped Topology BigOperators Classical

/-! ### Part 1: Section 6 Final Asymptotic Contradiction Core -/

/-- Final two-phase contradiction core in the proof of Theorem 1.1:
    comparing `1 + (3/2 + C ϱ₁ + o(1)) k / N` against `(1 - o(k/N)) (N + k + 1)² / (N + 1 + |v_c|)²`. -/
theorem thm_1_1_final_contradiction_core
    (N k : ℕ → ℕ) (vc errU errL : ℕ → ℝ) (C ϱ₁ : ℝ)
    (hCϱ : C * ϱ₁ < 1 / 4)
    (hN_pos : ∀ᶠ m in atTop, 0 < N m)
    (hk_inf : Tendsto (fun m => (k m : ℝ)) atTop atTop)
    (hk_oN : Tendsto (fun m => (k m : ℝ) / (N m : ℝ)) atTop (𝓝 0))
    (hvc_nonneg : ∀ m, 0 ≤ vc m)
    (hvc_zero : Tendsto vc atTop (𝓝 0))
    (herrU : Tendsto errU atTop (𝓝 0))
    (herrL : Tendsto errL atTop (𝓝 0))
    (hineq : ∀ᶠ m in atTop,
      (1 - errL m * ((k m : ℝ) / (N m : ℝ))) *
        (((N m + k m + 1 : ℕ) : ℝ) ^ 2 / (((N m + 1 : ℕ) : ℝ) + vc m) ^ 2) ≤
      1 + (3 / 2 + C * ϱ₁ + errU m) * ((k m : ℝ) / (N m : ℝ))) :
    False := by
  set δ : ℝ := min (1 / 32) ((1 / 4 - C * ϱ₁) / 8)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ_le32 : δ ≤ 1 / 32 := min_le_left _ _
  have hδ_leC : δ ≤ (1 / 4 - C * ϱ₁) / 8 := min_le_right _ _
  have hk_large : ∀ᶠ m in atTop, 16 / δ ≤ (k m : ℝ) :=
    hk_inf.eventually (Filter.eventually_ge_atTop (16 / δ))
  have hr_small : ∀ᶠ m in atTop, (k m : ℝ) / (N m : ℝ) < min (1 / 4) (δ / 16) := by
    have hlt : 0 < min (1 / 4) (δ / 16) := lt_min (by norm_num) (by positivity)
    exact hk_oN.eventually (Iio_mem_nhds hlt)
  have hvc_small : ∀ᶠ m in atTop, vc m < δ / 16 :=
    hvc_zero.eventually (Iio_mem_nhds (by positivity))
  have herrU_small : ∀ᶠ m in atTop, |errU m| < δ := by
    have hmem : Metric.ball (0 : ℝ) δ ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 hδ_pos
    exact (herrU.eventually hmem).mono (fun m hm => by simpa [Real.dist_eq] using hm)
  have herrL_small : ∀ᶠ m in atTop, |errL m| < δ := by
    have hmem : Metric.ball (0 : ℝ) δ ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 hδ_pos
    exact (herrL.eventually hmem).mono (fun m hm => by simpa [Real.dist_eq] using hm)
  have hall := hN_pos.and (hk_large.and (hr_small.and (hvc_small.and
    (herrU_small.and (herrL_small.and hineq)))))
  obtain ⟨m, hNm, hkm, hrm, hvcm, herrUm, herrLm, hineqm⟩ := hall.exists
  set Nv : ℝ := (N m : ℝ)
  set kv : ℝ := (k m : ℝ)
  set vv : ℝ := vc m
  set rv : ℝ := kv / Nv
  have hNv_pos : 0 < Nv := Nat.cast_pos.mpr hNm
  have hkv_ge1 : 1 ≤ kv := by
    have : 1 ≤ 16 / δ := by
      rw [one_le_div hδ_pos]
      linarith
    linarith
  have hkv_pos : 0 < kv := by linarith
  have hrv_pos : 0 < rv := div_pos hkv_pos hNv_pos
  have hrv_lt14 : rv < 1 / 4 := lt_of_lt_of_le hrm (min_le_left _ _)
  have hrv_ltδ : rv < δ / 16 := lt_of_lt_of_le hrm (min_le_right _ _)
  have hNv_ge : 16 / δ ≤ Nv := by
    have h1 : kv < (δ / 16) * Nv := (div_lt_iff₀ hNv_pos).mp hrv_ltδ
    have h2 : 1 < (δ / 16) * Nv := lt_of_le_of_lt hkv_ge1 h1
    rw [div_le_iff₀ hδ_pos]
    linarith
  have hkv_le_Nv : kv ≤ Nv := by
    have h1 : kv < (1 / 4) * Nv := (div_lt_iff₀ hNv_pos).mp hrv_lt14
    linarith
  have hvv0 : 0 ≤ vv := hvc_nonneg m
  have hvv_lt1 : vv < 1 := by linarith
  set D : ℝ := Nv + 1 + vv
  have hD_pos : 0 < D := by linarith
  set Q : ℝ := (Nv + kv + 1) ^ 2 / D ^ 2
  have hQ_eq : (((N m + k m + 1 : ℕ) : ℝ) ^ 2 / (((N m + 1 : ℕ) : ℝ) + vc m) ^ 2) = Q := by
    dsimp [Q, D, Nv, kv, vv]
    push_cast
    ring
  rw [hQ_eq] at hineqm
  have hQ_le4 : Q ≤ 4 := by
    dsimp [Q]
    rw [div_le_iff₀ (by positivity)]
    have hle : Nv + kv + 1 ≤ 2 * D := by dsimp [D]; linarith
    nlinarith
  have hQ_ge : 1 + (2 - 2 * δ) * rv ≤ Q := by
    dsimp [Q, rv]
    have hgoal : (1 + (2 - 2 * δ) * (kv / Nv)) * D ^ 2 ≤ (Nv + kv + 1) ^ 2 := by
      -- Cross-multiply by Nv > 0
      suffices hmul : (Nv + (2 - 2 * δ) * kv) * D ^ 2 ≤ Nv * (Nv + kv + 1) ^ 2 by
        have hrew : (1 + (2 - 2 * δ) * (kv / Nv)) * D ^ 2 =
            ((Nv + (2 - 2 * δ) * kv) * D ^ 2) / Nv := by
          field_simp [ne_of_gt hNv_pos]
        rw [hrew, div_le_iff₀ hNv_pos]
        linarith
      have hdiff :
          Nv * (Nv + kv + 1) ^ 2 - (Nv + (2 - 2 * δ) * kv) * D ^ 2 =
            2 * (Nv + 1) * (δ * kv * Nv - (1 - δ) * kv - Nv * vv - (2 - 2 * δ) * kv * vv) +
            Nv * (kv ^ 2 - vv ^ 2) - (2 - 2 * δ) * kv * vv ^ 2 := by
        dsimp [D]
        ring
      have hkv_δ : 16 ≤ δ * kv := by
        have := mul_le_mul_of_nonneg_left hkm (le_of_lt hδ_pos)
        rwa [mul_div_cancel₀ _ (ne_of_gt hδ_pos)] at this
      have hNv_δ : 16 ≤ δ * Nv := by
        have := mul_le_mul_of_nonneg_left hNv_ge (le_of_lt hδ_pos)
        rwa [mul_div_cancel₀ _ (ne_of_gt hδ_pos)] at this
      have hNv_ge1 : 1 ≤ Nv := le_trans hkv_ge1 hkv_le_Nv
      have ht1 : (1 - δ) * kv ≤ (1 / 16) * (δ * kv * Nv) := by
        have h1 : 1 - δ ≤ 1 := by linarith only [hδ_pos]
        have h2 : 1 ≤ (1 / 16) * (δ * Nv) := by linarith only [hNv_δ]
        have h3 : (1 - δ) * kv ≤ 1 * kv := mul_le_mul_of_nonneg_right h1 (le_of_lt hkv_pos)
        have h4 : 1 * kv ≤ (1 / 16) * (δ * Nv) * kv := mul_le_mul_of_nonneg_right h2 (le_of_lt hkv_pos)
        linarith only [h3, h4]
      have ht2 : Nv * vv ≤ (1 / 16) * (δ * kv * Nv) := by
        have h1 : vv ≤ (1 / 16) * (δ * kv) := by nlinarith only [hvcm, hkv_ge1, hδ_pos]
        have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hNv_pos)
        linarith only [h2]
      have ht3 : (2 - 2 * δ) * kv * vv ≤ (1 / 8) * (δ * kv * Nv) := by
        have h1 : (2 - 2 * δ) * vv ≤ (1 / 8) * δ := by
          have h2m : 2 - 2 * δ ≤ 2 := by linarith only [hδ_pos]
          have h2p : 0 ≤ 2 - 2 * δ := by linarith only [hδ_le32]
          nlinarith only [hvcm, hvv0, h2m, h2p]
        have h2 : (1 / 8) * δ ≤ (1 / 8) * (δ * Nv) := by
          nlinarith only [hNv_ge1, hδ_pos]
        have h3 : (2 - 2 * δ) * vv ≤ (1 / 8) * (δ * Nv) := le_trans h1 h2
        have h4 := mul_le_mul_of_nonneg_right h3 (le_of_lt hkv_pos)
        linarith only [h4]
      have hinner : (1 / 2) * (δ * kv * Nv) ≤
          δ * kv * Nv - (1 - δ) * kv - Nv * vv - (2 - 2 * δ) * kv * vv := by
        have hpos : 0 ≤ δ * kv * Nv := by positivity
        linarith only [ht1, ht2, ht3, hpos]
      have hsq_pos : 0 ≤ Nv * (kv ^ 2 - vv ^ 2) := by
        have hsub : 0 ≤ kv ^ 2 - vv ^ 2 := by nlinarith only [hkv_ge1, hvv0, hvv_lt1]
        exact mul_nonneg (le_of_lt hNv_pos) hsub
      have hvv_sq : (2 - 2 * δ) * kv * vv ^ 2 ≤ (Nv + 1) * (δ * kv * Nv) := by
        have hvv2 : vv ^ 2 ≤ vv := by nlinarith only [hvv0, hvv_lt1]
        have hstep1 : (2 - 2 * δ) * kv * vv ^ 2 ≤ (2 - 2 * δ) * kv * vv := by
          have h2p : 0 ≤ (2 - 2 * δ) * kv := by nlinarith only [hδ_le32, hkv_pos]
          exact mul_le_mul_of_nonneg_left hvv2 h2p
        have hstep2 : (1 / 8) * (δ * kv * Nv) ≤ (Nv + 1) * (δ * kv * Nv) := by
          have hpos : 0 ≤ δ * kv * Nv := by positivity
          have hle : (1 / 8 : ℝ) ≤ Nv + 1 := by linarith only [hNv_ge1]
          exact mul_le_mul_of_nonneg_right hle hpos
        exact le_trans hstep1 (le_trans ht3 hstep2)
      have hprod_ge : (Nv + 1) * (δ * kv * Nv) ≤
          2 * (Nv + 1) * (δ * kv * Nv - (1 - δ) * kv - Nv * vv - (2 - 2 * δ) * kv * vv) := by
        nlinarith only [hinner, hNv_pos]
      linarith only [hdiff, hprod_ge, hsq_pos, hvv_sq]
    exact (le_div_iff₀ (by positivity)).mpr hgoal
  have herrL_le : errL m ≤ δ := le_of_lt (lt_of_le_of_lt (le_abs_self _) herrLm)
  have herrU_le : errU m ≤ δ := le_of_lt (lt_of_le_of_lt (le_abs_self _) herrUm)
  have hLHS_ge : 1 + (2 - 6 * δ) * rv ≤ (1 - errL m * rv) * Q := by
    have hQ_pos : 0 ≤ Q := by dsimp [Q]; positivity
    have h1 : errL m * rv * Q ≤ δ * rv * 4 := by
      have h1a : errL m * rv ≤ δ * rv := mul_le_mul_of_nonneg_right herrL_le (le_of_lt hrv_pos)
      have h1b : errL m * rv * Q ≤ δ * rv * Q := mul_le_mul_of_nonneg_right h1a hQ_pos
      have h1c : δ * rv * Q ≤ δ * rv * 4 := mul_le_mul_of_nonneg_left hQ_le4 (by positivity)
      linarith only [h1b, h1c]
    linarith only [hQ_ge, h1]
  have hRHS_le : 1 + (3 / 2 + C * ϱ₁ + errU m) * rv ≤ 1 + (3 / 2 + C * ϱ₁ + δ) * rv := by
    nlinarith only [herrU_le, hrv_pos]
  have hcomp : 1 + (2 - 6 * δ) * rv ≤ 1 + (3 / 2 + C * ϱ₁ + δ) * rv :=
    le_trans hLHS_ge (le_trans hineqm hRHS_le)
  have hcoef : 2 - 6 * δ ≤ 3 / 2 + C * ϱ₁ + δ := by nlinarith only [hcomp, hrv_pos]
  linarith only [hcoef, hδ_leC, hCϱ]

/-! ### Part 2: Proposition 3.1 Scale-Ratio Deduction -/

private lemma multiset_log_prod {s : Multiset ℝ} (hs : ∀ x ∈ s, 0 < x) :
    (s.map Real.log).sum = Real.log s.prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a t ih =>
    have ha : 0 < a := hs a (Multiset.mem_cons_self a t)
    have ht : ∀ x ∈ t, 0 < x := fun x hx => hs x (Multiset.mem_cons_of_mem hx)
    have ht_prod : 0 < t.prod := Multiset.prod_pos ht
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.prod_cons,
      Real.log_mul (ne_of_gt ha) (ne_of_gt ht_prod), ih ht]

private lemma maxCritRadius_attained {d : ℕ} (hd : 2 ≤ d) {P : ℂ[X]} (hP : IsNormalized d P) :
    (∃ c ∈ criticalPoints P, maxCritRadius P = ‖c‖) ∧
    (∀ c ∈ criticalPoints P, ‖c‖ ≤ maxCritRadius P) ∧
    0 < maxCritRadius P := by
  have hset := criticalPoints_eq_coe_finset hd hP.1
  have hne : (criticalPointFinset P).Nonempty := criticalPointFinset_nonempty hd hP.1
  obtain ⟨c₀, hc₀_mem, hc₀_max⟩ :=
    Finset.exists_max_image (criticalPointFinset P) (fun c : ℂ => ‖c‖) hne
  have hc₀S : c₀ ∈ criticalPoints P := by
    rw [hset]
    exact hc₀_mem
  have hgreatest : IsGreatest ((fun c : ℂ => ‖c‖) '' criticalPoints P) ‖c₀‖ := by
    refine ⟨⟨c₀, hc₀S, rfl⟩, ?_⟩
    rintro _ ⟨c, hc, rfl⟩
    rw [hset] at hc
    exact hc₀_max c hc
  have hsup : maxCritRadius P = ‖c₀‖ := hgreatest.csSup_eq
  have hc₀_ne0 : c₀ ≠ 0 := by
    intro h0
    subst h0
    have h1 : P.derivative.eval 0 = 0 := hc₀S
    rw [hP.2.2] at h1
    exact one_ne_zero h1
  refine ⟨⟨c₀, hc₀S, hsup⟩, ?_, ?_⟩
  · intro c hc
    rw [hsup]
    rw [hset] at hc
    exact hc₀_max c hc
  · rw [hsup]
    exact norm_pos_iff.mpr hc₀_ne0

/-- Proposition 3.1 (`prop:lemniscate-scale`) second-display algebraic deduction. -/
theorem prop_3_1_scale_ratio_of_chebyshev_and_Mhalf (d : ℕ) (hd : 2 ≤ d)
    (P : ℂ[X]) (hP : IsNormalized d P) (v c₁ : ℂ) (hv : 0 < ‖v‖)
    (hMhalf : 6 / 25 < layerMassM P v c₁ (1 / 2))
    (hCheb : (d : ℝ) * dualSmaleD0 P ≥ ((maxCritRadius P * critGeomMean P) / 4) ^ (d - 1) / 2)
    (hFirst : ‖v‖ ≤ dualSmaleD0 P * maxCritRadius P) :
    let X := (d : ℝ) * dualSmaleD0 P
    let K := 4 * (2 * X) ^ (1 / ((d - 1 : ℕ) : ℝ))
    1 / (4 * K ^ (25 * X ^ 2)) ≤ (d : ℝ) * ‖v‖ / maxCritRadius P ∧
    (d : ℝ) * ‖v‖ / maxCritRadius P ≤ X := by
  dsimp only
  set R : ℝ := maxCritRadius P
  set G : ℝ := critGeomMean P
  set Xv : ℝ := (d : ℝ) * dualSmaleD0 P
  set n : ℕ := d - 1
  set K : ℝ := 4 * (2 * Xv) ^ (1 / (n : ℝ))
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : 0 < n := by omega
  have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hn_lt_d : (n : ℝ) < (d : ℝ) := Nat.cast_lt.mpr (by omega)
  obtain ⟨⟨cR, _, _⟩, hR_ge, hR_pos⟩ := maxCritRadius_attained hd hP
  have ha0 : P.derivative.eval 0 ≠ 0 := by rw [hP.2.2]; exact one_ne_zero
  obtain ⟨_, _, hne0, ⟨cD, _, hD_eq⟩, hD_ge⟩ := dualSmaleD_attained d hd P hP.1 0 ha0
  have hD_nonneg : 0 ≤ dualSmaleD0 P := by
    unfold dualSmaleD0
    rw [hD_eq]
    exact secantRatio_nonneg P 0 cD
  have hcrit_pos : ∀ c ∈ criticalCopies P, 0 < ‖c‖ := by
    intro c hc
    have hne := derivative_ne_zero_of_natDegree hd hP.1
    have hmem : c ∈ criticalPoints P := (Polynomial.mem_roots hne).mp hc
    exact norm_pos_iff.mpr (hne0 c hmem)
  have hcrit_leR : ∀ c ∈ criticalCopies P, ‖c‖ ≤ R := by
    intro c hc
    have hne := derivative_ne_zero_of_natDegree hd hP.1
    exact hR_ge c ((Polynomial.mem_roots hne).mp hc)
  have hcard_n : (criticalCopies P).card = n := card_criticalCopies hd hP.1
  -- Upper bound: d * ‖v‖ / R ≤ Xv
  have hupper : (d : ℝ) * ‖v‖ / R ≤ Xv := by
    rw [div_le_iff₀ hR_pos]
    dsimp only [Xv]
    nlinarith only [hFirst, hd_pos]
  -- Show 0 < D(P) and 0 < Xv from hMhalf
  have hD_pos : 0 < dualSmaleD0 P := by
    by_contra hle
    have hD0 : dualSmaleD0 P = 0 := le_antisymm (not_lt.mp hle) hD_nonneg
    have hM0 : layerMassM P v c₁ (1 / 2) = 0 := by
      unfold layerMassM
      suffices h : (criticalCopies P).filter (fun c => c ∈ layerDomain P v c₁ (1 / 2)) = 0 by
        rw [h]
        simp
      rw [Multiset.eq_zero_iff_forall_notMem]
      intro c hc
      rcases Multiset.mem_filter.mp hc with ⟨hc_root, hc_dom⟩
      have hne := derivative_ne_zero_of_natDegree hd hP.1
      have hc_crit : c ∈ criticalPoints P := (Polynomial.mem_roots hne).mp hc_root
      have hsec : secantRatio P 0 c = ‖P.eval c / c‖ := by
        unfold secantRatio
        rw [hP.2.1, hP.2.2]
        simp
      have hle0 : ‖P.eval c / c‖ ≤ 0 := by
        rw [← hsec, ← hD0]
        exact hD_ge c hc_crit
      have hpc0 : ‖P.eval c‖ = 0 := by
        have hdiv0 : ‖P.eval c‖ / ‖c‖ = 0 := by
          rw [← norm_div]
          exact le_antisymm hle0 (norm_nonneg _)
        have hcpos : 0 < ‖c‖ := hcrit_pos c hc_root
        exact (div_eq_zero_iff.mp hdiv0).resolve_right (ne_of_gt hcpos)
      have hset := connectedComponentIn_subset _ _ hc_dom
      linarith only [hset.2, hpc0, hv]
    linarith only [hMhalf, hM0]
  have hX_pos : 0 < Xv := mul_pos hd_pos hD_pos
  -- Show 1 ≤ R * G ≤ K
  have hprod_inv_pos : 0 < ((criticalCopies P).map (fun c : ℂ => ‖c‖⁻¹)).prod := by
    apply Multiset.prod_pos
    intro r hr
    rcases Multiset.mem_map.mp hr with ⟨c, hc, rfl⟩
    exact inv_pos.mpr (hcrit_pos c hc)
  have hG_pos : 0 < G := by
    dsimp [G, critGeomMean]
    rw [hP.1]
    exact Real.rpow_pos_of_pos hprod_inv_pos _
  have hRG_eq_rpow :
      R * G = (((criticalCopies P).map (fun c : ℂ => R / ‖c‖)).prod) ^ (1 / (n : ℝ)) := by
    have hprod_eq :
        ((criticalCopies P).map (fun c : ℂ => R / ‖c‖)).prod =
          R ^ n * ((criticalCopies P).map (fun c : ℂ => ‖c‖⁻¹)).prod := by
      have h1 :
          ((criticalCopies P).map (fun c : ℂ => R / ‖c‖)) =
            ((criticalCopies P).map (fun c : ℂ => R * ‖c‖⁻¹)) := by
        apply Multiset.map_congr rfl
        intro c _
        rw [div_eq_mul_inv]
      rw [h1, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, hcard_n]
    rw [hprod_eq, Real.mul_rpow (pow_nonneg (le_of_lt hR_pos) n) (le_of_lt hprod_inv_pos)]
    have hRn : (R ^ n) ^ (1 / (n : ℝ)) = R := by
      rw [one_div]
      exact Real.pow_rpow_inv_natCast (le_of_lt hR_pos) (by omega)
    rw [hRn]
    dsimp [G, critGeomMean]
    rw [hP.1]
  have hRG_ge1 : 1 ≤ R * G := by
    rw [hRG_eq_rpow]
    have hprod_ge1 : 1 ≤ ((criticalCopies P).map (fun c : ℂ => R / ‖c‖)).prod := by
      apply Multiset.one_le_prod
      intro r hr
      rcases Multiset.mem_map.mp hr with ⟨c, hc, rfl⟩
      rw [one_le_div (hcrit_pos c hc)]
      exact hcrit_leR c hc
    calc
      (1 : ℝ) = (1 : ℝ) ^ (1 / (n : ℝ)) := (Real.one_rpow _).symm
      _ ≤ (((criticalCopies P).map (fun c : ℂ => R / ‖c‖)).prod) ^ (1 / (n : ℝ)) :=
          Real.rpow_le_rpow zero_le_one hprod_ge1 (by positivity)
  have hRG_le_K : R * G ≤ K := by
    have hpow_le : ((R * G) / 4) ^ n ≤ 2 * Xv := by
      have : ((R * G) / 4) ^ n / 2 ≤ Xv := hCheb
      linarith only [this]
    have hbase_nonneg : 0 ≤ (R * G) / 4 := by positivity
    have hrpow_le : (((R * G) / 4) ^ n) ^ (1 / (n : ℝ)) ≤ (2 * Xv) ^ (1 / (n : ℝ)) :=
      Real.rpow_le_rpow (pow_nonneg hbase_nonneg n) hpow_le (by positivity)
    rw [one_div, Real.pow_rpow_inv_natCast hbase_nonneg (by omega), ← one_div] at hrpow_le
    dsimp only [K]
    linarith only [hrpow_le]
  have hK_ge1 : 1 ≤ K := le_trans hRG_ge1 hRG_le_K
  -- Split on xmin ≥ 1/4 vs xmin < 1/4
  set xmin : ℝ := (d : ℝ) * ‖v‖ / R
  have hxmin_pos : 0 < xmin := by positivity
  by_cases hxmin_ge : 1 / 4 ≤ xmin
  · refine ⟨?_, hupper⟩
    have hKpow : 1 ≤ K ^ (25 * Xv ^ 2) :=
      Real.one_le_rpow hK_ge1 (by positivity)
    have hle14 : 1 / (4 * K ^ (25 * Xv ^ 2)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [hKpow]
    exact le_trans hle14 hxmin_ge
  · push Not at hxmin_ge
    set xval : ℂ → ℝ := fun c => (d : ℝ) * ‖v‖ / ‖c‖
    set Good : Multiset ℂ := (criticalCopies P).filter (fun c => 1 / 4 < xval c ∧ xval c < 2 * Xv)
    set f : ℝ := (Good.card : ℝ) / (n : ℝ)
    -- Bound M(1/2) ≤ (n / d) * (1/16 + 4 * Xv^2 * f)
    set Chalf : Multiset ℂ := (criticalCopies P).filter (fun c => c ∈ layerDomain P v c₁ (1 / 2))
    have hChalf_lt : ∀ c ∈ Chalf, xval c < 2 * Xv := by
      intro c hc
      rcases Multiset.mem_filter.mp hc with ⟨hc_root, hc_dom⟩
      have hne := derivative_ne_zero_of_natDegree hd hP.1
      have hc_crit : c ∈ criticalPoints P := (Polynomial.mem_roots hne).mp hc_root
      have hc_pos : 0 < ‖c‖ := hcrit_pos c hc_root
      have hset := connectedComponentIn_subset _ _ hc_dom
      have hPgt : (1 / 2 : ℝ) * ‖v‖ < ‖P.eval c‖ := hset.2
      have hsec : secantRatio P 0 c = ‖P.eval c‖ / ‖c‖ := by
        unfold secantRatio
        rw [hP.2.1, hP.2.2, sub_zero, sub_zero, mul_one, norm_div]
      have hPle : ‖P.eval c‖ / ‖c‖ ≤ dualSmaleD0 P := by
        rw [← hsec]
        exact hD_ge c hc_crit
      have h1 : (1 / 2 : ℝ) * (‖v‖ / ‖c‖) < dualSmaleD0 P := by
        rw [← mul_div_assoc]
        exact lt_of_lt_of_le (div_lt_div_of_pos_right hPgt hc_pos) hPle
      have h1' : ‖v‖ / ‖c‖ < 2 * dualSmaleD0 P := by linarith only [h1]
      have h2 := mul_lt_mul_of_pos_left h1' hd_pos
      dsimp only [xval, Xv]
      rw [← mul_div_assoc] at h2
      linarith only [h2]
    have hMhalf_bound :
        layerMassM P v c₁ (1 / 2) ≤ ((n : ℝ) / (d : ℝ)) * (1 / 16 + 4 * Xv ^ 2 * f) := by
      have hrewrite :
          layerMassM P v c₁ (1 / 2) = (1 / (d : ℝ)) * (Chalf.map (fun c => xval c ^ 2)).sum := by
        unfold layerMassM
        rw [hP.1, ← Multiset.sum_map_mul_left, ← Multiset.sum_map_mul_left]
        congr 1
        apply Multiset.map_congr rfl
        intro c _
        dsimp only [xval]
        have hdne : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
        field_simp [hdne]
      rw [hrewrite]
      have hsplit := (Multiset.filter_add_not (fun c : ℂ => 1 / 4 < xval c) Chalf).symm
      set Chalf_hi := Chalf.filter (fun c => 1 / 4 < xval c)
      set Chalf_lo := Chalf.filter (fun c => ¬ 1 / 4 < xval c)
      have hlo_sum : (Chalf_lo.map (fun c => xval c ^ 2)).sum ≤ (n : ℝ) * (1 / 16) := by
        have hterm : ∀ c ∈ Chalf_lo, xval c ^ 2 ≤ 1 / 16 := by
          intro c hc
          have hle : xval c ≤ 1 / 4 := not_lt.mp (Multiset.mem_filter.mp hc).2
          have hnn : 0 ≤ xval c := by dsimp [xval]; positivity
          nlinarith only [hle, hnn]
        have h1 : (Chalf_lo.map (fun c => xval c ^ 2)).sum ≤ (Chalf_lo.card : ℝ) * (1 / 16) := by
          have := Multiset.sum_map_le_sum_map (fun c => xval c ^ 2) (fun _ => (1 / 16 : ℝ)) hterm
          simpa [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul] using this
        have hcard_le : Chalf_lo.card ≤ n := by
          rw [← hcard_n]
          exact le_trans (Multiset.card_le_card (Multiset.filter_le _ _))
            (Multiset.card_le_card (Multiset.filter_le _ _))
        have hcardR : (Chalf_lo.card : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hcard_le
        linarith only [h1, hcardR]
      have hhi_sum : (Chalf_hi.map (fun c => xval c ^ 2)).sum ≤ (Good.card : ℝ) * (4 * Xv ^ 2) := by
        have hterm : ∀ c ∈ Chalf_hi, xval c ^ 2 ≤ 4 * Xv ^ 2 := by
          intro c hc
          have hc_chalf : c ∈ Chalf := (Multiset.mem_filter.mp hc).1
          have hlt := hChalf_lt c hc_chalf
          have hnn : 0 ≤ xval c := by dsimp [xval]; positivity
          nlinarith only [hlt, hnn]
        have h1 : (Chalf_hi.map (fun c => xval c ^ 2)).sum ≤ (Chalf_hi.card : ℝ) * (4 * Xv ^ 2) := by
          have := Multiset.sum_map_le_sum_map (fun c => xval c ^ 2) (fun _ => 4 * Xv ^ 2) hterm
          simpa [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul] using this
        have hsub : Chalf_hi ≤ Good := by
          dsimp [Chalf_hi, Chalf, Good]
          rw [Multiset.filter_filter, Multiset.le_iff_count]
          intro c
          rw [Multiset.count_filter, Multiset.count_filter]
          split_ifs with h1 h2
          · exact le_rfl
          · by_cases hcroot : c ∈ criticalCopies P
            · exact absurd ⟨h1.1, hChalf_lt c (Multiset.mem_filter.mpr ⟨hcroot, h1.2⟩)⟩ h2
            · rw [Multiset.count_eq_zero.mpr hcroot]
          · exact Nat.zero_le _
          · exact le_rfl
        have hcardR : (Chalf_hi.card : ℝ) ≤ (Good.card : ℝ) :=
          Nat.cast_le.mpr (Multiset.card_le_card hsub)
        have h4X2 : 0 ≤ 4 * Xv ^ 2 := by positivity
        nlinarith only [h1, hcardR, h4X2]
      have hsum_add :
          (Chalf.map (fun c => xval c ^ 2)).sum =
            (Chalf_hi.map (fun c => xval c ^ 2)).sum + (Chalf_lo.map (fun c => xval c ^ 2)).sum := by
        conv_lhs => rw [hsplit, Multiset.map_add, Multiset.sum_add]
      have htotal : (Chalf.map (fun c => xval c ^ 2)).sum ≤
          (n : ℝ) * (1 / 16 + 4 * Xv ^ 2 * f) := by
        have hnf : (n : ℝ) * (4 * Xv ^ 2 * f) = (Good.card : ℝ) * (4 * Xv ^ 2) := by
          dsimp only [f]
          field_simp [ne_of_gt hnR_pos]
        linarith only [hsum_add, hhi_sum, hlo_sum, hnf]
      have hmul := mul_le_mul_of_nonneg_left htotal (by positivity : 0 ≤ 1 / (d : ℝ))
      have hre : 1 / (d : ℝ) * ((n : ℝ) * (1 / 16 + 4 * Xv ^ 2 * f)) =
          (n : ℝ) / (d : ℝ) * (1 / 16 + 4 * Xv ^ 2 * f) := by ring
      linarith only [hmul, hre]
    have hf_gt : 1 / (25 * Xv ^ 2) < f := by
      have hf_nonneg : 0 ≤ f := by dsimp [f]; positivity
      have hnd_lt1 : (n : ℝ) / (d : ℝ) < 1 := (div_lt_one hd_pos).mpr hn_lt_d
      have hpos_rhs : 0 < 1 / 16 + 4 * Xv ^ 2 * f := by positivity
      have h1 : 6 / 25 < 1 / 16 + 4 * Xv ^ 2 * f := by
        nlinarith only [hMhalf, hMhalf_bound, hnd_lt1, hpos_rhs]
      rw [div_lt_iff₀ (by positivity)]
      linarith only [h1]
    -- Log bound: f * log(1 / (4 * xmin)) ≤ log K
    have hlog_sum :
        ((criticalCopies P).map (fun c : ℂ => Real.log (R / ‖c‖))).sum ≤ (n : ℝ) * Real.log K := by
      have hpos_list : ∀ r ∈ (criticalCopies P).map (fun c : ℂ => R / ‖c‖), 0 < r := by
        intro r hr
        rcases Multiset.mem_map.mp hr with ⟨c, hc, rfl⟩
        exact div_pos hR_pos (hcrit_pos c hc)
      have hlog_prod :
          ((criticalCopies P).map (fun c : ℂ => Real.log (R / ‖c‖))).sum =
            Real.log (((criticalCopies P).map (fun c : ℂ => R / ‖c‖)).prod) := by
        have hcomp : (criticalCopies P).map (fun c : ℂ => Real.log (R / ‖c‖)) =
            ((criticalCopies P).map (fun c : ℂ => R / ‖c‖)).map Real.log := by
          rw [Multiset.map_map]
          rfl
        rw [hcomp]
        exact multiset_log_prod hpos_list
      rw [hlog_prod]
      have hprod_pos : 0 < ((criticalCopies P).map (fun c : ℂ => R / ‖c‖)).prod :=
        Multiset.prod_pos hpos_list
      have hpow_eq : (R * G) ^ n = ((criticalCopies P).map (fun c : ℂ => R / ‖c‖)).prod := by
        rw [hRG_eq_rpow, one_div]
        exact Real.rpow_inv_natCast_pow (le_of_lt hprod_pos) (by omega)
      rw [← hpow_eq, Real.log_pow]
      have hlog_le : Real.log (R * G) ≤ Real.log K :=
        Real.log_le_log (by linarith only [hRG_ge1]) hRG_le_K
      nlinarith only [hlog_le, hnR_pos]
    have hlog_good :
        (Good.card : ℝ) * Real.log (1 / (4 * xmin)) ≤
          ((criticalCopies P).map (fun c : ℂ => Real.log (R / ‖c‖))).sum := by
      have hsplit := (Multiset.filter_add_not (fun c : ℂ => 1 / 4 < xval c ∧ xval c < 2 * Xv) (criticalCopies P)).symm
      conv_rhs => rw [hsplit, Multiset.map_add, Multiset.sum_add]
      have hrest_nonneg :
          0 ≤ (((criticalCopies P).filter (fun c => ¬ (1 / 4 < xval c ∧ xval c < 2 * Xv))).map
            (fun c : ℂ => Real.log (R / ‖c‖))).sum := by
        apply Multiset.sum_nonneg
        intro r hr
        rcases Multiset.mem_map.mp hr with ⟨c, hc, rfl⟩
        have hc_root := (Multiset.mem_filter.mp hc).1
        exact Real.log_nonneg ((one_le_div (hcrit_pos c hc_root)).mpr (hcrit_leR c hc_root))
      have hgood_ge :
          (Good.card : ℝ) * Real.log (1 / (4 * xmin)) ≤
            (Good.map (fun c : ℂ => Real.log (R / ‖c‖))).sum := by
        have hterm : ∀ c ∈ Good, Real.log (1 / (4 * xmin)) ≤ Real.log (R / ‖c‖) := by
          intro c hc
          have hc_root := (Multiset.mem_filter.mp hc).1
          have hxc_gt : 1 / 4 < xval c := (Multiset.mem_filter.mp hc).2.1
          have hratio : R / ‖c‖ = xval c / xmin := by
            dsimp only [xval, xmin]
            field_simp [ne_of_gt hd_pos, ne_of_gt hv, ne_of_gt (hcrit_pos c hc_root), ne_of_gt hR_pos]
          rw [hratio]
          apply Real.log_le_log (by positivity)
          rw [div_le_div_iff₀ (by positivity) hxmin_pos]
          nlinarith only [hxc_gt, hxmin_pos]
        have h1 := Multiset.sum_map_le_sum_map (fun _ => Real.log (1 / (4 * xmin)))
          (fun c => Real.log (R / ‖c‖)) hterm
        simpa [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul] using h1
      linarith only [hgood_ge, hrest_nonneg]
    have hf_log : f * Real.log (1 / (4 * xmin)) ≤ Real.log K := by
      have h1 : (Good.card : ℝ) * Real.log (1 / (4 * xmin)) ≤ (n : ℝ) * Real.log K :=
        le_trans hlog_good hlog_sum
      dsimp only [f]
      rw [div_mul_eq_mul_div, div_le_iff₀ hnR_pos]
      linarith only [h1]
    have hlog_pos : 0 < Real.log (1 / (4 * xmin)) :=
      Real.log_pos ((one_lt_div (by positivity)).mpr (by linarith only [hxmin_ge]))
    have hlog_bound : Real.log (1 / (4 * xmin)) ≤ Real.log (K ^ (25 * Xv ^ 2)) := by
      rw [Real.log_rpow (by linarith only [hK_ge1] : 0 < K)]
      have h1 : (1 / (25 * Xv ^ 2)) * Real.log (1 / (4 * xmin)) ≤ f * Real.log (1 / (4 * xmin)) :=
        mul_le_mul_of_nonneg_right (le_of_lt hf_gt) (le_of_lt hlog_pos)
      have h2 : (1 / (25 * Xv ^ 2)) * Real.log (1 / (4 * xmin)) ≤ Real.log K := le_trans h1 hf_log
      have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 25 * Xv ^ 2)
      have hne : 25 * Xv ^ 2 ≠ 0 := by positivity
      have h4 : 25 * Xv ^ 2 * (1 / (25 * Xv ^ 2) * Real.log (1 / (4 * xmin))) =
          Real.log (1 / (4 * xmin)) := by
        field_simp [hne]
      linarith only [h3, h4]
    have hexp_le : 1 / (4 * xmin) ≤ K ^ (25 * Xv ^ 2) := by
      have hKpow_pos : 0 < K ^ (25 * Xv ^ 2) := Real.rpow_pos_of_pos (by linarith only [hK_ge1]) _
      rwa [Real.log_le_log_iff (by positivity) hKpow_pos] at hlog_bound
    have hlower : 1 / (4 * K ^ (25 * Xv ^ 2)) ≤ xmin := by
      have hKpow_pos : 0 < K ^ (25 * Xv ^ 2) := Real.rpow_pos_of_pos (by linarith only [hK_ge1]) _
      rw [div_le_iff₀ (by positivity)]
      have h1 := (div_le_iff₀ (by positivity : 0 < 4 * xmin)).mp hexp_le
      nlinarith only [h1]
    exact ⟨hlower, hupper⟩

/-! ### Part 3: Proposition 3.2 Continuum Markov Inequality -/

/-- Chebyshev polynomials of the first kind defined recursively on `ℝ[X]`. -/
private def chebPoly : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X
  | n + 2 => 2 * X * chebPoly (n + 1) - chebPoly n

private lemma chebPoly_natDegree_le : ∀ n : ℕ, (chebPoly n).natDegree ≤ n
  | 0 => by simp [chebPoly]
  | 1 => by simp [chebPoly]
  | n + 2 => by
    simp only [chebPoly]
    have h1 := chebPoly_natDegree_le (n + 1)
    have h2 := chebPoly_natDegree_le n
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ (by omega))
    refine le_trans Polynomial.natDegree_mul_le ?_
    have h2X : (2 * X : ℝ[X]).natDegree ≤ 1 := by
      refine le_trans Polynomial.natDegree_mul_le ?_
      simp
    omega

private lemma chebPoly_eval_cos : ∀ (n : ℕ) (θ : ℝ),
    (chebPoly n).eval (Real.cos θ) = Real.cos ((n : ℝ) * θ)
  | 0, θ => by simp [chebPoly]
  | 1, θ => by simp [chebPoly]
  | n + 2, θ => by
    simp only [chebPoly, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_X, chebPoly_eval_cos (n + 1) θ, chebPoly_eval_cos n θ]
    have h1 : (((n + 2 : ℕ) : ℝ) * θ) = ((n + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
    have h2 : ((n : ℝ) * θ) = ((n + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
    rw [h1, h2, Real.cos_add, Real.cos_sub]
    ring

private lemma chebPoly_eval_cosh : ∀ (n : ℕ) (η : ℝ),
    (chebPoly n).eval (Real.cosh η) = Real.cosh ((n : ℝ) * η)
  | 0, η => by simp [chebPoly]
  | 1, η => by simp [chebPoly]
  | n + 2, η => by
    simp only [chebPoly, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_X, chebPoly_eval_cosh (n + 1) η, chebPoly_eval_cosh n η]
    have h1 : (((n + 2 : ℕ) : ℝ) * η) = ((n + 1 : ℕ) : ℝ) * η + η := by push_cast; ring
    have h2 : ((n : ℝ) * η) = ((n + 1 : ℕ) : ℝ) * η - η := by push_cast; ring
    rw [h1, h2, Real.cosh_add, Real.cosh_sub]
    ring

private lemma chebPoly_monotoneOn_Ici (n : ℕ) :
    ∀ {x y : ℝ}, 1 ≤ x → x ≤ y → (chebPoly n).eval x ≤ (chebPoly n).eval y := by
  intro x y hx hxy
  -- Parametrize x = cosh α, y = cosh β via Real.arcosh
  set α : ℝ := Real.log (x + Real.sqrt (x ^ 2 - 1))
  set β : ℝ := Real.log (y + Real.sqrt (y ^ 2 - 1))
  have hcosh_eq : ∀ z : ℝ, 1 ≤ z → Real.cosh (Real.log (z + Real.sqrt (z ^ 2 - 1))) = z := by
    intro z hz
    have hsq : 0 ≤ z ^ 2 - 1 := by nlinarith
    have hs : 0 ≤ Real.sqrt (z ^ 2 - 1) := Real.sqrt_nonneg _
    have hpos : 0 < z + Real.sqrt (z ^ 2 - 1) := by linarith
    have hprod : (z + Real.sqrt (z ^ 2 - 1)) * (z - Real.sqrt (z ^ 2 - 1)) = 1 := by
      have : Real.sqrt (z ^ 2 - 1) ^ 2 = z ^ 2 - 1 := Real.sq_sqrt hsq
      nlinarith
    have hinv : (z + Real.sqrt (z ^ 2 - 1))⁻¹ = z - Real.sqrt (z ^ 2 - 1) :=
      inv_eq_of_mul_eq_one_right hprod
    rw [Real.cosh_eq, Real.exp_log hpos, Real.exp_neg, Real.exp_log hpos, hinv]
    ring
  have hα0 : 0 ≤ α := Real.log_nonneg (by have := Real.sqrt_nonneg (x ^ 2 - 1); linarith)
  have hαβ : α ≤ β := by
    apply Real.log_le_log (by have := Real.sqrt_nonneg (x ^ 2 - 1); linarith)
    have h1 : x ^ 2 - 1 ≤ y ^ 2 - 1 := by nlinarith
    have h2 := Real.sqrt_le_sqrt h1
    linarith
  rw [← hcosh_eq x hx, ← hcosh_eq y (le_trans hx hxy),
    chebPoly_eval_cosh n α, chebPoly_eval_cosh n β]
  have hnα0 : 0 ≤ (n : ℝ) * α := by positivity
  have hnαβ : (n : ℝ) * α ≤ (n : ℝ) * β := mul_le_mul_of_nonneg_left hαβ (Nat.cast_nonneg n)
  -- cosh is monotone on [0, ∞) since exp t + (exp t)⁻¹ increases for exp t ≥ 1
  rw [Real.cosh_eq, Real.cosh_eq]
  have hea : 1 ≤ Real.exp ((n : ℝ) * α) := Real.one_le_exp hnα0
  have heb : Real.exp ((n : ℝ) * α) ≤ Real.exp ((n : ℝ) * β) := Real.exp_le_exp.mpr hnαβ
  have hea_pos : 0 < Real.exp ((n : ℝ) * α) := Real.exp_pos _
  have heb_pos : 0 < Real.exp ((n : ℝ) * β) := Real.exp_pos _
  rw [Real.exp_neg, Real.exp_neg]
  have hdiff :
      (Real.exp ((n : ℝ) * β) + (Real.exp ((n : ℝ) * β))⁻¹) -
        (Real.exp ((n : ℝ) * α) + (Real.exp ((n : ℝ) * α))⁻¹) =
      (Real.exp ((n : ℝ) * β) - Real.exp ((n : ℝ) * α)) *
        (Real.exp ((n : ℝ) * α) * Real.exp ((n : ℝ) * β) - 1) /
        (Real.exp ((n : ℝ) * α) * Real.exp ((n : ℝ) * β)) := by
    field_simp [ne_of_gt hea_pos, ne_of_gt heb_pos]
    ring
  have hge0 : 0 ≤ (Real.exp ((n : ℝ) * β) - Real.exp ((n : ℝ) * α)) *
      (Real.exp ((n : ℝ) * α) * Real.exp ((n : ℝ) * β) - 1) /
      (Real.exp ((n : ℝ) * α) * Real.exp ((n : ℝ) * β)) :=
    div_nonneg (mul_nonneg (by linarith) (by nlinarith)) (by positivity)
  linarith

private lemma one_add_sq_div_two_le_cosh (t : ℝ) (ht : 0 ≤ t) :
    1 + t ^ 2 / 2 ≤ Real.cosh t := by
  set u : ℝ := t / 2
  have hu : 0 ≤ u := by positivity
  set A : ℝ := 1 + u + u ^ 2 / 2
  have hA_ge1 : 1 ≤ A := by dsimp [A]; nlinarith only [hu]
  have hA_pos : 0 < A := by linarith only [hA_ge1]
  set E : ℝ := Real.exp u
  have hE_pos : 0 < E := Real.exp_pos u
  have hA_le_E : A ≤ E := by
    have hsum := Real.sum_le_exp_of_nonneg hu 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at hsum
    dsimp only [A, E]
    linarith only [hsum]
  have hA_diff : t ≤ A - A⁻¹ := by
    have hid : (A - A⁻¹) - t = u ^ 4 / (4 * A) := by
      dsimp only [A, u]
      field_simp [ne_of_gt hA_pos]
      ring
    have hnn : 0 ≤ u ^ 4 / (4 * A) := by positivity
    linarith only [hid, hnn]
  have hE_diff : A - A⁻¹ ≤ E - E⁻¹ := by
    have hinv : E⁻¹ ≤ A⁻¹ := inv_anti₀ hA_pos hA_le_E
    linarith only [hA_le_E, hinv]
  have ht_le : t ≤ E - E⁻¹ := le_trans hA_diff hE_diff
  have hsq : t ^ 2 ≤ (E - E⁻¹) ^ 2 := pow_le_pow_left₀ ht ht_le 2
  have hE_sq : (E - E⁻¹) ^ 2 = Real.exp t - 2 + Real.exp (-t) := by
    have h1 : E ^ 2 = Real.exp t := by
      dsimp only [E, u]
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    have h2 : (E⁻¹) ^ 2 = Real.exp (-t) := by
      rw [inv_pow, h1, Real.exp_neg]
    have h3 : E * E⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hE_pos)
    calc
      (E - E⁻¹) ^ 2 = E ^ 2 - 2 * (E * E⁻¹) + (E⁻¹) ^ 2 := by ring
      _ = Real.exp t - 2 + Real.exp (-t) := by rw [h1, h2, h3]; ring
  rw [hE_sq] at hsq
  rw [Real.cosh_eq]
  linarith only [hsq]

/-- Lagrange interpolation identity for any polynomial of degree `≤ d` over a field `K`. -/
private lemma lagrange_interpolation {F : Type*} [Field F] {d : ℕ}
    (P : F[X]) (hdeg : P.natDegree ≤ d) (w : Fin (d + 1) → F) (hinj : Function.Injective w) :
    P = ∑ j : Fin (d + 1),
      C (P.eval (w j)) * ∏ k ∈ Finset.univ.erase j, (C (w j - w k)⁻¹ * (X - C (w k))) := by
  set L : F[X] := ∑ j : Fin (d + 1),
    C (P.eval (w j)) * ∏ k ∈ Finset.univ.erase j, (C (w j - w k)⁻¹ * (X - C (w k)))
  have hL_deg : L.natDegree ≤ d := by
    refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le d, ?_⟩
    intro j _
    simp only [Function.comp_apply]
    refine le_trans Polynomial.natDegree_mul_le ?_
    rw [Polynomial.natDegree_C, zero_add]
    refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
    have hterm : ∀ k ∈ Finset.univ.erase j,
        (C (w j - w k)⁻¹ * (X - C (w k))).natDegree ≤ 1 := by
      intro k _
      refine le_trans Polynomial.natDegree_mul_le ?_
      rw [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_X_sub_C]
    calc
      ∑ k ∈ Finset.univ.erase j, (C (w j - w k)⁻¹ * (X - C (w k))).natDegree
          ≤ ∑ _k ∈ Finset.univ.erase j, (1 : ℕ) :=
            Finset.sum_le_sum (f := fun k => (C (w j - w k)⁻¹ * (X - C (w k))).natDegree)
              (g := fun _ => (1 : ℕ)) hterm
      _ = (Finset.univ.erase j).card := by simp
      _ = d := by simp [Finset.card_erase_of_mem]
  have hLeval : ∀ i : Fin (d + 1), L.eval (w i) = P.eval (w i) := by
    intro i
    dsimp [L]
    rw [Polynomial.eval_finsetSum]
    rw [Finset.sum_eq_single i]
    · rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
      have hprod1 : ∏ k ∈ Finset.univ.erase i,
          (C (w i - w k)⁻¹ * (X - C (w k))).eval (w i) = 1 := by
        apply Finset.prod_eq_one
        intro k hk
        have hki : k ≠ i := (Finset.mem_erase.mp hk).1
        have hne : w i - w k ≠ 0 := sub_ne_zero.mpr (fun h => hki (hinj h.symm))
        simp [inv_mul_cancel₀ hne]
      rw [hprod1, mul_one]
    · intro j _ hji
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
      have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ i⟩
      have hzero : ∏ k ∈ Finset.univ.erase j,
          (C (w j - w k)⁻¹ * (X - C (w k))).eval (w i) = 0 :=
        Finset.prod_eq_zero hi_mem (by simp)
      rw [hzero, mul_zero]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  by_contra hne
  have hdiff_ne : P - L ≠ 0 := sub_ne_zero.mpr hne
  have hdiff_deg : (P - L).natDegree ≤ d :=
    le_trans (Polynomial.natDegree_sub_le P L) (max_le hdeg hL_deg)
  have hroots_sub : Finset.image w Finset.univ ⊆ (P - L).roots.toFinset := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hdiff_ne, Polynomial.IsRoot.def,
      Polynomial.eval_sub, hLeval i, sub_self]
  have hcard1 : (Finset.image w Finset.univ).card = d + 1 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hcard2 : (P - L).roots.toFinset.card ≤ (P - L).roots.card := Multiset.toFinset_card_le _
  have hcard3 : (P - L).roots.card ≤ (P - L).natDegree := Polynomial.card_roots' _
  have hcard_le : (Finset.image w Finset.univ).card ≤ (P - L).roots.toFinset.card :=
    Finset.card_le_card hroots_sub
  omega

/-- Root-of-unity Cauchy derivative estimate for any complex polynomial `P` of degree `≤ d`. -/
private lemma poly_deriv_zero_le_div_radius {d : ℕ} (hd : 1 ≤ d)
    (P : ℂ[X]) (hdeg : P.natDegree ≤ d) {r M : ℝ} (hr : 0 < r)
    (hbound : ∀ z : ℂ, ‖z‖ = r → ‖P.eval z‖ ≤ M) :
    ‖P.derivative.eval 0‖ ≤ M / r := by
  set N : ℕ := d + 1
  have hN_pos : 0 < N := by omega
  have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hNC_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))
  have hζ_norm : ‖ζ‖ = 1 := by
    dsimp [ζ]
    have hre : (2 * Real.pi * Complex.I / (N : ℂ)).re = 0 := by
      have : (2 * Real.pi * Complex.I / (N : ℂ)) =
          (((2 * Real.pi / (N : ℝ)) : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [this]
      simp
    rw [Complex.norm_exp, hre, Real.exp_zero]
  have hζ_pow_N : ζ ^ N = 1 := by
    dsimp [ζ]
    rw [← Complex.exp_nat_mul]
    have : (N : ℂ) * (2 * Real.pi * Complex.I / (N : ℂ)) = 2 * Real.pi * Complex.I := by
      field_simp [hNC_ne]
    rw [this, Complex.exp_two_pi_mul_I]
  have hζ_pow_ne1 : ∀ k : ℕ, 0 < k → k < N → ζ ^ k ≠ 1 := by
    intro k hk0 hkN h1
    dsimp [ζ] at h1
    rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h1
    rcases h1 with ⟨n, hn⟩
    have hmul : (k : ℂ) * (2 * Real.pi * Complex.I / (N : ℂ)) =
        (((2 * Real.pi * (k : ℝ) / (N : ℝ)) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hmul] at hn
    have him := congr_arg Complex.im hn
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
      Complex.I_re, mul_zero, add_zero, Complex.intCast_im, Complex.mul_re,
      Complex.intCast_re, Complex.ofReal_im, sub_zero, zero_mul] at him
    -- Match imaginary parts cleanly
    have him2 : 2 * Real.pi * (k : ℝ) / (N : ℝ) = (n : ℝ) * (2 * Real.pi) := by
      have h2 : (n : ℂ) * (2 * Real.pi * Complex.I) =
          ((((n : ℝ) * (2 * Real.pi)) : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [h2] at hn
      have := congr_arg Complex.im hn
      simpa using this
    have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hkn : (k : ℝ) / (N : ℝ) = (n : ℝ) := by
      have : 2 * Real.pi * ((k : ℝ) / (N : ℝ)) = 2 * Real.pi * (n : ℝ) := by
        rw [← mul_div_assoc, him2]
        ring
      exact mul_left_cancel₀ (ne_of_gt hpi) this
    have hlt1 : (k : ℝ) / (N : ℝ) < 1 := (div_lt_one hNR_pos).mpr (Nat.cast_lt.mpr hkN)
    have hgt0 : 0 < (k : ℝ) / (N : ℝ) := div_pos (Nat.cast_pos.mpr hk0) hNR_pos
    have hn_gt : (0 : ℤ) < n := by exact_mod_cast (hkn ▸ hgt0)
    have hn_lt : n < (1 : ℤ) := by exact_mod_cast (hkn ▸ hlt1)
    omega
  have hgeom : ∀ j : ℕ, j ≤ d →
      ∑ m ∈ Finset.range N, (ζ ^ j) ^ m * (ζ⁻¹) ^ m = if j = 1 then (N : ℂ) else 0 := by
    intro j hj
    have hprod_eq : ∀ m : ℕ, (ζ ^ j) ^ m * (ζ⁻¹) ^ m = (ζ ^ j * ζ⁻¹) ^ m := fun m =>
      (mul_pow _ _ m).symm
    simp_rw [hprod_eq]
    by_cases hj1 : j = 1
    · subst hj1
      have hζne : ζ ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hζ_norm
        norm_num at hζ_norm
      simp [pow_one, mul_inv_cancel₀ hζne]
    · simp only [hj1, ↓reduceIte]
      set q : ℂ := ζ ^ j * ζ⁻¹
      have hqN : q ^ N = 1 := by
        dsimp [q]
        rw [mul_pow, ← pow_mul, mul_comm j N, pow_mul, hζ_pow_N, one_pow, one_mul,
          inv_pow, hζ_pow_N, inv_one]
      have hq_ne1 : q ≠ 1 := by
        intro h1
        have hζne : ζ ≠ 0 := by
          intro h0
          rw [h0, norm_zero] at hζ_norm
          norm_num at hζ_norm
        by_cases hj0 : j = 0
        · subst hj0
          dsimp [q] at h1
          rw [pow_zero, one_mul, inv_eq_one] at h1
          exact hζ_pow_ne1 1 (by omega) (by omega) (by simpa using h1)
        · have hj2 : 2 ≤ j := by omega
          have hq_eq : q = ζ ^ (j - 1) := by
            dsimp [q]
            have hsplit : j = (j - 1) + 1 := by omega
            conv_lhs => rw [hsplit, pow_succ]
            rw [mul_assoc, mul_inv_cancel₀ hζne, mul_one]
          rw [hq_eq] at h1
          exact hζ_pow_ne1 (j - 1) (by omega) (by omega) h1
      have hsum := geom_sum_mul q N
      rw [hqN, sub_self] at hsum
      exact (mul_eq_zero.mp hsum).resolve_right (sub_ne_zero.mpr hq_ne1)
  have havg :
      ∑ m ∈ Finset.range N, P.eval ((r : ℂ) * ζ ^ m) * (ζ⁻¹) ^ m =
        (N : ℂ) * (P.coeff 1 * (r : ℂ)) := by
    have hPsum : ∀ z : ℂ, P.eval z = ∑ j ∈ Finset.range (d + 1), P.coeff j * z ^ j := by
      intro z
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
    simp_rw [hPsum, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ j ∈ Finset.range (d + 1),
        ∑ m ∈ Finset.range N, P.coeff j * ((r : ℂ) * ζ ^ m) ^ j * (ζ⁻¹) ^ m =
          if j = 1 then (N : ℂ) * (P.coeff 1 * (r : ℂ)) else 0 := by
      intro j hj
      have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hrew : ∀ m : ℕ,
          P.coeff j * ((r : ℂ) * ζ ^ m) ^ j * (ζ⁻¹) ^ m =
            (P.coeff j * (r : ℂ) ^ j) * ((ζ ^ j) ^ m * (ζ⁻¹) ^ m) := by
        intro m
        rw [mul_pow, ← pow_mul, mul_comm m j, pow_mul]
        ring
      simp_rw [hrew, ← Finset.mul_sum, hgeom j hjd]
      split_ifs with hj1
      · subst hj1
        ring
      · ring
    rw [Finset.sum_congr rfl hinner]
    rw [Finset.sum_ite_eq' (Finset.range (d + 1)) 1]
    have h1mem : 1 ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
    simp [h1mem]
  have hderiv0 : P.derivative.eval 0 = P.coeff 1 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
    simp
  rw [hderiv0, le_div_iff₀ hr]
  have hnorm_eq :
      ‖∑ m ∈ Finset.range N, P.eval ((r : ℂ) * ζ ^ m) * (ζ⁻¹) ^ m‖ =
        (N : ℝ) * (‖P.coeff 1‖ * r) := by
    rw [havg, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt hr)]
  have hnorm_le :
      ‖∑ m ∈ Finset.range N, P.eval ((r : ℂ) * ζ ^ m) * (ζ⁻¹) ^ m‖ ≤ (N : ℝ) * M := by
    calc
      ‖∑ m ∈ Finset.range N, P.eval ((r : ℂ) * ζ ^ m) * (ζ⁻¹) ^ m‖
          ≤ ∑ m ∈ Finset.range N, ‖P.eval ((r : ℂ) * ζ ^ m) * (ζ⁻¹) ^ m‖ := norm_sum_le _ _
      _ ≤ ∑ _m ∈ Finset.range N, M := by
          apply Finset.sum_le_sum
          intro m _
          rw [norm_mul, norm_pow, norm_inv, hζ_norm, inv_one, one_pow, mul_one]
          apply hbound
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr),
            norm_pow, hζ_norm, one_pow, mul_one]
      _ = (N : ℝ) * M := by simp
  rw [hnorm_eq] at hnorm_le
  nlinarith

/-- Proposition 3.2 (`prop:radial-interp`, `eq:cont-markov`):
    continuum Markov inequality for every complex polynomial `Q` of degree `d` on a compact
    connected set `K ⊂ ℂ` with `diam K > 0`. -/
theorem prop_3_2_continuum_markov (d : ℕ) (hd : 1 ≤ d) (Q : ℂ[X]) (hdeg : Q.natDegree ≤ d)
    (K : Set ℂ) (hKc : IsCompact K) (hKconn : IsConnected K)
    (hKdiam : 0 < Metric.diam K) :
    ∀ x ∈ K, ‖Q.derivative.eval x‖ ≤
      (2 * Real.cosh 2 * (d : ℝ) ^ 2 / Metric.diam K) * sSup ((fun z : ℂ => ‖Q.eval z‖) '' K) := by
  intro x hxK
  -- Step 1: pick y ∈ K maximizing dist y x, so R = ‖y - x‖ ≥ diam K / 2 > 0
  have hdist_cont : ContinuousOn (fun z : ℂ => dist z x) K :=
    (continuous_id.dist continuous_const).continuousOn
  obtain ⟨y, hyK, hy_max⟩ := hKc.exists_isMaxOn ⟨x, hxK⟩ hdist_cont
  set R : ℝ := ‖y - x‖
  have hR_ge : Metric.diam K / 2 ≤ R := by
    have hdiam_le : Metric.diam K ≤ 2 * R := by
      apply Metric.diam_le_of_forall_dist_le (by positivity)
      intro a ha b hb
      have hax : dist a x ≤ R := by
        simpa [R, dist_eq_norm] using hy_max ha
      have hbx : dist b x ≤ R := by
        simpa [R, dist_eq_norm] using hy_max hb
      calc
        dist a b ≤ dist a x + dist x b := dist_triangle a x b
        _ = dist a x + dist b x := by rw [dist_comm x b]
        _ ≤ R + R := add_le_add hax hbx
        _ = 2 * R := by ring
    linarith
  have hR_pos : 0 < R := lt_of_lt_of_le (by positivity) hR_ge
  -- Step 2: Chebyshev radial nodes t_j = R * (1 - cos(j * π / d)) / 2 on [0, R]
  set t : Fin (d + 1) → ℝ := fun j => R * (1 - Real.cos ((j : ℝ) * Real.pi / (d : ℝ))) / 2
  have hdR_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht_strictMono : StrictMono t := by
    intro i j hij
    dsimp [t]
    have h1 : (i : ℝ) * Real.pi / (d : ℝ) < (j : ℝ) * Real.pi / (d : ℝ) := by
      apply div_lt_div_of_pos_right _ hdR_pos
      exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) Real.pi_pos
    have hi0 : 0 ≤ (i : ℝ) * Real.pi / (d : ℝ) := by positivity
    have hj_le : (j : ℝ) * Real.pi / (d : ℝ) ≤ Real.pi := by
      rw [div_le_iff₀ hdR_pos]
      have hj_le_d : (j : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp j.isLt)
      nlinarith [Real.pi_pos]
    have hcos_lt : Real.cos ((j : ℝ) * Real.pi / (d : ℝ)) <
        Real.cos ((i : ℝ) * Real.pi / (d : ℝ)) :=
      Real.strictAntiOn_cos ⟨hi0, le_trans (le_of_lt h1) hj_le⟩ ⟨le_trans hi0 (le_of_lt h1), hj_le⟩ h1
    nlinarith
  have ht_range : ∀ j : Fin (d + 1), t j ∈ Set.Icc 0 R := by
    intro j
    dsimp [t]
    have h1 := Real.neg_one_le_cos ((j : ℝ) * Real.pi / (d : ℝ))
    have h2 := Real.cos_le_one ((j : ℝ) * Real.pi / (d : ℝ))
    constructor <;> nlinarith
  -- Connectedness gives z_j ∈ K with ‖z_j - x‖ = t j
  have himg_conn : IsPreconnected ((fun z : ℂ => ‖z - x‖) '' K) :=
    hKconn.isPreconnected.image _ (continuous_id.sub continuous_const).norm.continuousOn
  have h0_mem : (0 : ℝ) ∈ (fun z : ℂ => ‖z - x‖) '' K := ⟨x, hxK, by simp⟩
  have hR_mem : R ∈ (fun z : ℂ => ‖z - x‖) '' K := ⟨y, hyK, rfl⟩
  have hex_z : ∀ j : Fin (d + 1), ∃ z ∈ K, ‖z - x‖ = t j := by
    intro j
    exact himg_conn.Icc_subset h0_mem hR_mem (ht_range j)
  choose z hzK hz_norm using hex_z
  set w : Fin (d + 1) → ℂ := fun j => z j - x
  have hw_norm : ∀ j, ‖w j‖ = t j := hz_norm
  have hw_inj : Function.Injective w := by
    intro i j hij
    apply ht_strictMono.injective
    rw [← hw_norm i, ← hw_norm j, hij]
  -- Maximum M_K of ‖Q.eval z‖ on K
  set MK : ℝ := sSup ((fun z : ℂ => ‖Q.eval z‖) '' K)
  have hQ_cont : ContinuousOn (fun z : ℂ => ‖Q.eval z‖) K :=
    (Q.continuous.norm).continuousOn
  obtain ⟨zM, hzMK, hzM_max⟩ := hKc.exists_isMaxOn ⟨x, hxK⟩ hQ_cont
  have hMK_eq : MK = ‖Q.eval zM‖ := by
    have hgr : IsGreatest ((fun z : ℂ => ‖Q.eval z‖) '' K) ‖Q.eval zM‖ :=
      ⟨⟨zM, hzMK, rfl⟩, by rintro _ ⟨u, hu, rfl⟩; exact hzM_max hu⟩
    exact hgr.csSup_eq
  have hMK_ge : ∀ u ∈ K, ‖Q.eval u‖ ≤ MK := by
    intro u hu
    rw [hMK_eq]
    exact hzM_max hu
  have hMK_nonneg : 0 ≤ MK := by
    rw [hMK_eq]
    exact norm_nonneg _
  -- Step 3: Lagrange interpolation on P(ζ) = Q(x + ζ) and Chebyshev real identity
  set P : ℂ[X] := Q.comp (X + C x)
  have hP_deg : P.natDegree ≤ d := by
    dsimp [P]
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]
    exact hdeg
  have hP_deriv0 : P.derivative.eval 0 = Q.derivative.eval x := by
    dsimp [P]
    rw [Polynomial.derivative_comp, Polynomial.derivative_add, Polynomial.derivative_X,
      Polynomial.derivative_C, add_zero, one_mul]
    simp
  have hcheb_lagrange : ∀ u : ℝ, 0 ≤ u →
      ∑ j : Fin (d + 1), ∏ k ∈ Finset.univ.erase j, (u + t k) / |t j - t k| =
        (chebPoly d).eval (1 + 2 * u / R) := by
    intro u hu
    set F : ℝ[X] := (chebPoly d).comp (1 - C (2 / R) * X)
    have hF_deg : F.natDegree ≤ d := by
      dsimp [F]
      refine le_trans Polynomial.natDegree_comp_le ?_
      have hlin : (1 - C (2 / R) * X : ℝ[X]).natDegree ≤ 1 := by
        refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) ?_)
        refine le_trans Polynomial.natDegree_mul_le ?_
        simp
      have hc := chebPoly_natDegree_le d
      nlinarith
    have hF_eval : ∀ s : ℝ, F.eval s = (chebPoly d).eval (1 - 2 * s / R) := by
      intro s
      dsimp [F]
      rw [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]
      ring_nf
    have hF_node : ∀ j : Fin (d + 1), F.eval (t j) = (-1 : ℝ) ^ (j : ℕ) := by
      intro j
      rw [hF_eval (t j)]
      have harg : 1 - 2 * t j / R = Real.cos ((j : ℝ) * Real.pi / (d : ℝ)) := by
        dsimp [t]
        field_simp [ne_of_gt hR_pos]
        ring
      rw [harg, chebPoly_eval_cos]
      have hmul : (d : ℝ) * ((j : ℝ) * Real.pi / (d : ℝ)) = (j : ℝ) * Real.pi := by
        field_simp [ne_of_gt hdR_pos]
      rw [hmul, Real.cos_nat_mul_pi]
    have hlag := congr_arg (fun p : ℝ[X] => p.eval (-u))
      (lagrange_interpolation F hF_deg t ht_strictMono.injective)
    rw [hF_eval (-u)] at hlag
    have harg_u : 1 - 2 * (-u) / R = 1 + 2 * u / R := by ring
    rw [harg_u] at hlag
    rw [hlag, Polynomial.eval_finsetSum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Polynomial.eval_mul, Polynomial.eval_C, hF_node j, Polynomial.eval_prod]
    -- Show (-1)^j * ∏_{k ≠ j} ((t j - t k)⁻¹ * (-u - t k)) = ∏_{k ≠ j} (u + t k) / |t j - t k|
    have hfactor : ∀ k ∈ Finset.univ.erase j,
        (C (t j - t k)⁻¹ * (X - C (t k))).eval (-u) =
          (if k < j then (1 : ℝ) else -1) * (-1 : ℝ) * ((u + t k) / |t j - t k|) := by
      intro k hk
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
      split_ifs with hlt
      · have hpos : 0 < t j - t k := sub_pos.mpr (ht_strictMono hlt)
        rw [abs_of_pos hpos]
        field_simp [ne_of_gt hpos]
        ring
      · have hgt : j < k := lt_of_le_of_ne (not_lt.mp hlt) hkj.symm
        have hneg : t j - t k < 0 := sub_neg.mpr (ht_strictMono hgt)
        rw [abs_of_neg hneg]
        field_simp [ne_of_lt hneg]
        ring
    rw [Finset.prod_congr rfl hfactor]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    have hcard_erase : (Finset.univ.erase j).card = d := by simp [Finset.card_erase_of_mem]
    have hprod_m1 : ∏ _k ∈ Finset.univ.erase j, (-1 : ℝ) = (-1 : ℝ) ^ d := by
      rw [Finset.prod_const, hcard_erase]
    have hprod_sgn :
        ∏ k ∈ Finset.univ.erase j, (if k < j then (1 : ℝ) else -1) = (-1 : ℝ) ^ (d - (j : ℕ)) := by
      rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
      congr 1
      have hfilter_card :
          ((Finset.univ.erase j).filter (fun k : Fin (d + 1) => ¬ k < j)).card = d - (j : ℕ) := by
        have hbij :
            ((Finset.univ.erase j).filter (fun k : Fin (d + 1) => ¬ k < j)) =
              (Finset.univ : Finset (Fin (d + 1))).filter (fun k => j < k) := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
          constructor
          · rintro ⟨hne, hnot⟩
            exact lt_of_le_of_ne (not_lt.mp hnot) hne.symm
          · intro hlt
            exact ⟨ne_of_gt hlt, not_lt.mpr (le_of_lt hlt)⟩
        rw [hbij]
        have heq_ioi :
            (Finset.univ : Finset (Fin (d + 1))).filter (fun k => j < k) = Finset.Ioi j := by
          ext k; simp
        rw [heq_ioi, Fin.card_Ioi]
        omega
      exact hfilter_card
    rw [hprod_m1, hprod_sgn]
    have hsign_eq : (-1 : ℝ) ^ (j : ℕ) * ((-1 : ℝ) ^ (d - (j : ℕ)) * (-1 : ℝ) ^ d) = 1 := by
      have hj_le : (j : ℕ) ≤ d := Nat.lt_succ_iff.mp j.isLt
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hj_le, ← pow_add, ← two_mul, pow_mul]
      norm_num
    rw [← mul_assoc, hsign_eq, one_mul]
  -- Step 4: bound ‖P.eval ζ‖ on ‖ζ‖ = r := R / d^2
  set r : ℝ := R / (d : ℝ) ^ 2
  have hr_pos : 0 < r := by positivity
  have hP_bound : ∀ ζ : ℂ, ‖ζ‖ = r → ‖P.eval ζ‖ ≤ MK * Real.cosh 2 := by
    intro ζ hζ
    have hlag := congr_arg (fun p : ℂ[X] => p.eval ζ)
      (lagrange_interpolation P hP_deg w hw_inj)
    have hPeval_eq :
        P.eval ζ = ∑ j : Fin (d + 1), (C (P.eval (w j)) *
          ∏ k ∈ Finset.univ.erase j, (C (w j - w k)⁻¹ * (X - C (w k)))).eval ζ := by
      rw [hlag, Polynomial.eval_finsetSum]
    have hterm_le :
        ‖∑ j : Fin (d + 1), (C (P.eval (w j)) *
          ∏ k ∈ Finset.univ.erase j, (C (w j - w k)⁻¹ * (X - C (w k)))).eval ζ‖ ≤
        MK * ∑ j : Fin (d + 1), ∏ k ∈ Finset.univ.erase j, (r + t k) / |t j - t k| := by
      rw [Finset.mul_sum]
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum ?_)
      intro j _
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, norm_mul, norm_prod]
      have hPj : ‖P.eval (w j)‖ ≤ MK := by
        have hpe : P.eval (w j) = Q.eval (z j) := by
          dsimp [P, w]
          simp [sub_add_cancel]
        rw [hpe]
        exact hMK_ge (z j) (hzK j)
      have hprod_le :
          ∏ k ∈ Finset.univ.erase j, ‖(C (w j - w k)⁻¹ * (X - C (w k))).eval ζ‖ ≤
            ∏ k ∈ Finset.univ.erase j, (r + t k) / |t j - t k| := by
        -- Use termwise product inequality
        have hEach : ∀ k ∈ Finset.univ.erase j,
            ‖(C (w j - w k)⁻¹ * (X - C (w k))).eval ζ‖ ≤ (r + t k) / |t j - t k| := by
          intro k hk
          have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
          have hne_t : t j - t k ≠ 0 := sub_ne_zero.mpr (fun h => hkj (ht_strictMono.injective h.symm))
          have habs_pos : 0 < |t j - t k| := abs_pos.mpr hne_t
          simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
            norm_mul, norm_inv]
          rw [inv_mul_eq_div]
          have hnum : ‖ζ - w k‖ ≤ r + t k := by
            calc
              ‖ζ - w k‖ ≤ ‖ζ‖ + ‖w k‖ := norm_sub_le _ _
              _ = r + t k := by rw [hζ, hw_norm k]
          have hden : |t j - t k| ≤ ‖w j - w k‖ := by
            rw [← hw_norm j, ← hw_norm k]
            exact abs_norm_sub_norm_le (w j) (w k)
          have hw_pos : 0 < ‖w j - w k‖ := lt_of_lt_of_le habs_pos hden
          calc
            ‖ζ - w k‖ / ‖w j - w k‖ ≤ (r + t k) / ‖w j - w k‖ :=
              div_le_div_of_nonneg_right hnum (le_of_lt hw_pos)
            _ ≤ (r + t k) / |t j - t k| :=
              div_le_div_of_nonneg_left (by have := (ht_range k).1; linarith) habs_pos hden
        have hprod_le_aux : ∀ (s : Finset (Fin (d + 1))) (f g : Fin (d + 1) → ℝ),
            (∀ k ∈ s, 0 ≤ f k) → (∀ k ∈ s, f k ≤ g k) → ∏ k ∈ s, f k ≤ ∏ k ∈ s, g k := by
          intro s f g hf hfg
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a t hat ih =>
            rw [Finset.prod_insert hat, Finset.prod_insert hat]
            have hfa := hf a (Finset.mem_insert_self a t)
            have hfga := hfg a (Finset.mem_insert_self a t)
            have hft : ∀ k ∈ t, 0 ≤ f k := fun k hk => hf k (Finset.mem_insert_of_mem hk)
            have hfgt : ∀ k ∈ t, f k ≤ g k := fun k hk => hfg k (Finset.mem_insert_of_mem hk)
            exact mul_le_mul hfga (ih hft hfgt) (Finset.prod_nonneg hft) (le_trans hfa hfga)
        exact hprod_le_aux (Finset.univ.erase j)
          (fun k => ‖(C (w j - w k)⁻¹ * (X - C (w k))).eval ζ‖)
          (fun k => (r + t k) / |t j - t k|)
          (fun k _ => norm_nonneg _) hEach
      exact mul_le_mul hPj hprod_le (Finset.prod_nonneg (fun k _ => norm_nonneg _)) hMK_nonneg
    rw [hcheb_lagrange r (le_of_lt hr_pos)] at hterm_le
    have harg : 1 + 2 * r / R = 1 + 2 / (d : ℝ) ^ 2 := by
      dsimp [r]
      field_simp [ne_of_gt hR_pos, ne_of_gt hdR_pos]
    rw [harg] at hterm_le
    have hle_cosh : 1 + 2 / (d : ℝ) ^ 2 ≤ Real.cosh (2 / (d : ℝ)) := by
      have h1 := one_add_sq_div_two_le_cosh (2 / (d : ℝ)) (by positivity)
      have hsq : (2 / (d : ℝ)) ^ 2 / 2 = 2 / (d : ℝ) ^ 2 := by ring
      rwa [hsq] at h1
    have hT_le : (chebPoly d).eval (1 + 2 / (d : ℝ) ^ 2) ≤ Real.cosh 2 := by
      have hge1 : (1 : ℝ) ≤ 1 + 2 / (d : ℝ) ^ 2 := by
        have : 0 ≤ 2 / (d : ℝ) ^ 2 := by positivity
        linarith
      have h1 := chebPoly_monotoneOn_Ici d hge1 hle_cosh
      rw [chebPoly_eval_cosh] at h1
      have h2 : (d : ℝ) * (2 / (d : ℝ)) = 2 := by field_simp [ne_of_gt hdR_pos]
      rwa [h2] at h1
    calc
      ‖P.eval ζ‖ = ‖∑ j : Fin (d + 1), (C (P.eval (w j)) *
          ∏ k ∈ Finset.univ.erase j, (C (w j - w k)⁻¹ * (X - C (w k)))).eval ζ‖ := by
            rw [hPeval_eq]
      _ ≤ MK * (chebPoly d).eval (1 + 2 / (d : ℝ) ^ 2) := hterm_le
      _ ≤ MK * Real.cosh 2 := mul_le_mul_of_nonneg_left hT_le hMK_nonneg
  -- Step 5: Root-of-unity Cauchy derivative estimate at 0
  have hderiv_le := poly_deriv_zero_le_div_radius hd P hP_deg hr_pos hP_bound
  rw [hP_deriv0] at hderiv_le
  have hcosh_pos : 0 < Real.cosh 2 := Real.cosh_pos 2
  have hfinal : MK * Real.cosh 2 / r ≤ (2 * Real.cosh 2 * (d : ℝ) ^ 2 / Metric.diam K) * MK := by
    dsimp [r]
    have hrew : MK * Real.cosh 2 / (R / (d : ℝ) ^ 2) = (Real.cosh 2 * (d : ℝ) ^ 2 / R) * MK := by
      field_simp [ne_of_gt hR_pos, ne_of_gt hdR_pos]
    rw [hrew]
    apply mul_le_mul_of_nonneg_right _ hMK_nonneg
    rw [div_le_div_iff₀ hR_pos hKdiam]
    have hpos : 0 < Real.cosh 2 * (d : ℝ) ^ 2 := by positivity
    nlinarith
  exact le_trans hderiv_le hfinal

end DualSmale.Proofs
end
end
