/-
DualSmale — Section 6 analytic cores for Theorem 1.1:
(1) Cartan's 1928 Lemma (greedy maximal-disc covering: ∏ ‖w - z_i‖ ≥ (H / e)^n outside discs
    of total radius ≤ 2 H, used in Lemma 6.3(i));
(2) Exact first Fourier cosine coefficient of Re(f(R e^{iθ})) via dslope + Mean Value Property,
    and exact inside/outside log ‖1 - R e^{iθ} / a‖ first cosine coefficients (Theorem 1.1 (iii)-(iv));
(3) Lemma 6.2(a) exponential-factor bound exp(-t / (2 k)) * (1 + 2 t / D) ≤ 1 + 4 k / D;
(4) Markov simultaneous 4-function good-radius selection avoiding a finite forbidden set
    (Theorem 1.1, line 928).
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import DualSmale.Defs.Basic
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.MeanValue
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

noncomputable section

namespace DualSmale.Proofs

open DualSmale Complex Filter Metric Set Topology MeasureTheory
open scoped Topology BigOperators Interval Classical

/-! ### Part 1: Cartan's 1928 Lemma (`∏ ‖w - z_i‖ ≥ (H / e)^n` Outside Discs of Total Radius `≤ 2 H`) -/

/-- Factorial lower bound `(n : ℝ) ^ n / Real.exp n ≤ (n.factorial : ℝ)` from Taylor series of `exp n`. -/
private lemma pow_div_exp_le_factorial (n : ℕ) :
    (n : ℝ) ^ n / Real.exp (n : ℝ) ≤ (n.factorial : ℝ) := by
  have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg (α := ℝ) n) (n + 1)
  have hmem : n ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_self n)
  have hterm : (n : ℝ) ^ n / (n.factorial : ℝ) ≤ ∑ k ∈ Finset.range (n + 1), (n : ℝ) ^ k / (k.factorial : ℝ) :=
    Finset.single_le_sum (f := fun k : ℕ => (n : ℝ) ^ k / (k.factorial : ℝ)) (fun k _ => by positivity) hmem
  have hle : (n : ℝ) ^ n / (n.factorial : ℝ) ≤ Real.exp (n : ℝ) := hterm.trans hsum
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  rw [div_le_iff₀ (Real.exp_pos _)]
  have h1 := (div_le_iff₀ hfac_pos).mp hle
  linarith

/-- Greedy Cartan disc-extraction recursion: given a nonempty finite multiset `S` of points in `ℂ`,
    an ambient total count `n ≥ 1`, and `H > 0`, extract a list of discs `(c_j, k_j)` covering `S`
    with `∑ k_j = S.card` and the Cartan maximality property: at each step `j`, no closed disc of
    radius `(m / n) * H` (`m > k_j`) contains `≥ m` points of the remaining multiset! -/
private lemma cartan_greedy_cover (n : ℕ) (hn : 1 ≤ n) (H : ℝ) (hH : 0 < H) :
    ∀ (S : Multiset ℂ),
      ∃ L : List (ℂ × ℕ),
        (L.map Prod.snd).sum = S.card ∧
        (∀ p ∈ L, 1 ≤ p.2) ∧
        (∀ w : ℂ, (∀ p ∈ L, 2 * ((p.2 : ℝ) / (n : ℝ)) * H < ‖w - p.1‖) →
          ∀ m : ℕ, 1 ≤ m → (S.filter (fun z => ‖z - w‖ ≤ ((m : ℝ) / (n : ℝ)) * H)).card < m) := by
  intro S
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | h N ih =>
    by_cases hN0 : N = 0
    · have hS0 : S = 0 := Multiset.card_eq_zero.mp (hcard.trans hN0)
      subst hS0
      exact ⟨[], by simp [hN0], by simp, fun w _ m hm => by simp; omega⟩
    · have hS_pos : 0 < S.card := by omega
      -- Find the maximum `k ∈ [1, S.card]` for which some closed ball `closedBall c ((k / n) * H)` contains `≥ k` points of `S`!
      have hex1 : ∃ c : ℂ, 1 ≤ (S.filter (fun z => ‖z - c‖ ≤ ((1 : ℝ) / (n : ℝ)) * H)).card := by
        obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.mp hS_pos
        refine ⟨a, ?_⟩
        have hmem : a ∈ S.filter (fun z => ‖z - a‖ ≤ ((1 : ℝ) / (n : ℝ)) * H) :=
          Multiset.mem_filter.mpr ⟨ha, by simp; positivity⟩
        exact Multiset.card_pos_iff_exists_mem.mpr ⟨a, hmem⟩
      -- Every `k` with such a disc satisfies `k ≤ S.card`. Pick maximal `k₀`!
      let P : ℕ → Prop := fun k => 1 ≤ k ∧ ∃ c : ℂ, k ≤ (S.filter (fun z => ‖z - c‖ ≤ ((k : ℝ) / (n : ℝ)) * H)).card
      have hP_bdd : ∀ k, P k → k ≤ S.card := fun k ⟨_, c, hc⟩ =>
        hc.trans (Multiset.card_le_card (Multiset.filter_le _ S))
      -- Use `Finset.max'` on the nonempty finset `(Finset.range (S.card + 1)).filter P`!
      let F : Finset ℕ := (Finset.range (S.card + 1)).filter P
      have hF_ne : F.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), le_rfl, by simpa using hex1⟩⟩
      let k₀ : ℕ := F.max' hF_ne
      have hk₀_mem : k₀ ∈ F := Finset.max'_mem F hF_ne
      have hk₀_P : P k₀ := (Finset.mem_filter.mp hk₀_mem).2
      have hk₀_ge1 : 1 ≤ k₀ := hk₀_P.1
      rcases hk₀_P.2 with ⟨c₀, hc₀_card⟩
      have hk₀_max : ∀ m : ℕ, k₀ < m → ∀ c : ℂ,
          (S.filter (fun z => ‖z - c‖ ≤ ((m : ℝ) / (n : ℝ)) * H)).card < m := by
        intro m hkm c
        by_contra hge; push Not at hge
        have hm_le : m ≤ S.card := hge.trans (Multiset.card_le_card (Multiset.filter_le _ S))
        have hm_F : m ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, c, hge⟩
        exact not_le_of_gt hkm (Finset.le_max' F m hm_F)
      -- Pick a sub-multiset `B ≤ S.filter (‖z - c₀‖ ≤ (k₀ / n) * H)` of exact cardinality `k₀`!
      have hex_sub : ∃ B : Multiset ℂ, B ≤ S.filter (fun z => ‖z - c₀‖ ≤ ((k₀ : ℝ) / (n : ℝ)) * H) ∧ B.card = k₀ := by
        let M := S.filter (fun z => ‖z - c₀‖ ≤ ((k₀ : ℝ) / (n : ℝ)) * H)
        have hlen : k₀ ≤ M.toList.length := by simpa using hc₀_card
        refine ⟨(M.toList.take k₀ : Multiset ℂ), ?_, by rw [Multiset.coe_card, List.length_take, Nat.min_eq_left hlen]⟩
        calc ((M.toList.take k₀ : List ℂ) : Multiset ℂ)
            ≤ (M.toList : Multiset ℂ) := Multiset.coe_le.mpr (List.take_sublist k₀ M.toList).subperm
          _ = M := Multiset.coe_toList M
      rcases hex_sub with ⟨B, hB_le, hB_card⟩
      have hB_le_S : B ≤ S := hB_le.trans (Multiset.filter_le _ S)
      let S' : Multiset ℂ := S - B
      have hS'_card : S'.card = N - k₀ := by
        rw [Multiset.card_sub hB_le_S, hcard, hB_card]
      have hS'_lt : S'.card < N := by omega
      obtain ⟨L', hL'_sum, hL'_pos, hL'_cartan⟩ := ih S'.card hS'_lt S' rfl
      refine ⟨(c₀, k₀) :: L', ?_, ?_, ?_⟩
      · simp only [List.map_cons, List.sum_cons, hL'_sum, hS'_card]
        have hk₀_leN : k₀ ≤ N := by rw [← hcard]; exact hP_bdd k₀ hk₀_P
        omega
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact hk₀_ge1
        · exact hL'_pos p hp'
      · intro w hw_out m hm
        have hw_c0 : 2 * ((k₀ : ℝ) / (n : ℝ)) * H < ‖w - c₀‖ :=
          hw_out (c₀, k₀) List.mem_cons_self
        have hw_L' : ∀ p ∈ L', 2 * ((p.2 : ℝ) / (n : ℝ)) * H < ‖w - p.1‖ :=
          fun p hp => hw_out p (List.mem_cons_of_mem _ hp)
        by_cases hm_gt : k₀ < m
        · -- `m > k₀`: directly ruled out by maximality of `k₀` on `S`!
          exact hk₀_max m hm_gt w
        · -- `m ≤ k₀`: NO point of `B` can lie in `closedBall w ((m / n) * H)` (triangle inequality vs `2 * (k₀/n) * H < ‖w - c₀‖`)!
          push Not at hm_gt
          have hB_disj : ∀ z ∈ B, ¬ (‖z - w‖ ≤ ((m : ℝ) / (n : ℝ)) * H) := by
            intro z hzB hzw
            have hz_c0 : ‖z - c₀‖ ≤ ((k₀ : ℝ) / (n : ℝ)) * H :=
              (Multiset.mem_filter.mp (Multiset.subset_of_le hB_le hzB)).2
            have hmn : ((m : ℝ) / (n : ℝ)) * H ≤ ((k₀ : ℝ) / (n : ℝ)) * H := by
              have : (m : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hm_gt
              gcongr
            have htri : ‖w - c₀‖ ≤ ‖z - w‖ + ‖z - c₀‖ := by
              calc ‖w - c₀‖ = ‖(z - c₀) - (z - w)‖ := by ring_nf
                _ ≤ ‖z - c₀‖ + ‖z - w‖ := norm_sub_le _ _
                _ = ‖z - w‖ + ‖z - c₀‖ := add_comm _ _
            linarith
          have hS_eq : S = B + S' := by
            dsimp [S']; rw [add_comm, tsub_add_cancel_of_le hB_le_S]
          have hfilt_eq : S.filter (fun z => ‖z - w‖ ≤ ((m : ℝ) / (n : ℝ)) * H) =
              S'.filter (fun z => ‖z - w‖ ≤ ((m : ℝ) / (n : ℝ)) * H) := by
            rw [hS_eq, Multiset.filter_add]
            have hB0 : B.filter (fun z => ‖z - w‖ ≤ ((m : ℝ) / (n : ℝ)) * H) = 0 :=
              Multiset.filter_eq_nil.mpr hB_disj
            rw [hB0, zero_add]
          rw [hfilt_eq]
          exact hL'_cartan w hw_L' m hm

/-- **Cartan's 1928 Lemma:**
    For any `n ≥ 1`, any `n` complex points `z : Fin n → ℂ`, and any `H > 0`, there exist finitely
    many discs `(c_j, r_j)` with total radius `∑ r_j = 2 * H` such that every `w ∈ ℂ` outside all
    those closed discs satisfies **`(H / Real.exp 1) ^ n ≤ ∏ i : Fin n, ‖w - z i‖`**! -/
theorem cartan_lemma_monic_poly {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℂ) {H : ℝ} (hH : 0 < H) :
    ∃ discs : List (ℂ × ℝ),
      (∀ d ∈ discs, 0 < d.2) ∧
      (discs.map Prod.snd).sum = 2 * H ∧
      ∀ w : ℂ, (∀ d ∈ discs, d.2 < ‖w - d.1‖) →
        (H / Real.exp 1) ^ n ≤ ∏ i : Fin n, ‖w - z i‖ := by
  let S : Multiset ℂ := Finset.univ.val.map z
  have hS_card : S.card = n := by simp [S]
  obtain ⟨L, hL_sum, hL_pos, hL_cartan⟩ := cartan_greedy_cover n hn H hH S
  rw [hS_card] at hL_sum
  let discs : List (ℂ × ℝ) := L.map (fun p => (p.1, 2 * ((p.2 : ℝ) / (n : ℝ)) * H))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨discs, ?_, ?_, ?_⟩
  · intro d hd
    rcases List.mem_map.mp hd with ⟨p, hp, rfl⟩
    have hp1 : (1 : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast hL_pos p hp
    positivity
  · dsimp [discs]
    rw [List.map_map]
    change (L.map (fun p => 2 * ((p.2 : ℝ) / (n : ℝ)) * H)).sum = 2 * H
    have hsum_eq : (L.map (fun p => 2 * ((p.2 : ℝ) / (n : ℝ)) * H)).sum =
        (2 * H / (n : ℝ)) * (((L.map Prod.snd).sum : ℕ) : ℝ) := by
      clear hL_sum hL_pos hL_cartan
      induction L with
      | nil => simp
      | cons p t ih =>
        simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]
        ring
    rw [hsum_eq, hL_sum]
    field_simp [hn_pos.ne']
  · intro w hw_out
    have hw_L : ∀ p ∈ L, 2 * ((p.2 : ℝ) / (n : ℝ)) * H < ‖w - p.1‖ := fun p hp =>
      hw_out (p.1, 2 * ((p.2 : ℝ) / (n : ℝ)) * H) (List.mem_map.mpr ⟨p, hp, rfl⟩)
    -- Sort the `n` distances `d_i = ‖w - z i‖` in nondecreasing order via `Tuple.sort`!
    let dists : Fin n → ℝ := fun i => ‖w - z i‖
    let σ : Equiv.Perm (Fin n) := Tuple.sort dists
    have hmono : Monotone (dists ∘ σ) := Tuple.monotone_sort dists
    have hprod_eq : ∏ i : Fin n, ‖w - z i‖ = ∏ j : Fin n, dists (σ j) :=
      (Equiv.prod_comp σ dists).symm
    -- For every `j : Fin n`, `((j.1 + 1 : ℝ) / n) * H < dists (σ j)`!
    have hstep_gt : ∀ j : Fin n, (((j.1 + 1 : ℕ) : ℝ) / (n : ℝ)) * H < dists (σ j) := by
      intro j
      by_contra hle; push Not at hle
      -- Then all `k ≤ j` (`j.1 + 1` indices!) satisfy `dists (σ k) ≤ ((j.1 + 1) / n) * H`,
      -- contradicting `hL_cartan w hw_L (j.1 + 1)`!
      let m : ℕ := j.1 + 1
      have hcard_ge : m ≤ (Finset.univ.filter (fun i : Fin n => dists i ≤ ((m : ℝ) / (n : ℝ)) * H)).card := by
        have hsub : (Finset.univ.filter (fun k : Fin n => k.1 ≤ j.1)).image σ ⊆
            Finset.univ.filter (fun i : Fin n => dists i ≤ ((m : ℝ) / (n : ℝ)) * H) := by
          intro i hi
          rcases Finset.mem_image.mp hi with ⟨k, hk, rfl⟩
          rw [Finset.mem_filter] at hk ⊢
          refine ⟨Finset.mem_univ _, (hmono (Fin.le_def.mpr hk.2)).trans hle⟩
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ σ.injective] at h1
        have hcard_le : (Finset.univ.filter (fun k : Fin n => k.1 ≤ j.1)).card = m := by
          have hbij : (Finset.univ.filter (fun k : Fin n => k.1 ≤ j.1)).card = (Finset.range m).card := by
            refine Finset.card_bij (fun k _ => k.1) ?_ ?_ ?_
            · intro k hk; rw [Finset.mem_range]; have := (Finset.mem_filter.mp hk).2; omega
            · intro a _ b _ h; exact Fin.ext h
            · intro r hr; rw [Finset.mem_range] at hr
              exact ⟨⟨r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩
          rw [hbij, Finset.card_range]
        linarith
      have hfilter_card_eq : (S.filter (fun c => ‖c - w‖ ≤ ((m : ℝ) / (n : ℝ)) * H)).card =
          (Finset.univ.filter (fun i : Fin n => dists i ≤ ((m : ℝ) / (n : ℝ)) * H)).card := by
        dsimp [S]
        rw [Multiset.filter_map, Multiset.card_map]
        change (Finset.univ.filter (fun i : Fin n => ‖z i - w‖ ≤ ((m : ℝ) / (n : ℝ)) * H)).card = _
        congr 1; ext i; simp [dists, norm_sub_rev]
      have hlt := hL_cartan w hw_L m (by omega)
      omega
    rw [hprod_eq]
    have hprod_ge : ∏ j : Fin n, (((j.1 + 1 : ℕ) : ℝ) / (n : ℝ)) * H ≤ ∏ j : Fin n, dists (σ j) := by
      gcongr with j _
      exact (hstep_gt j).le
    have hprod_fac : ∏ j : Fin n, (((j.1 + 1 : ℕ) : ℝ) / (n : ℝ)) * H =
        (n.factorial : ℝ) * (H / (n : ℝ)) ^ n := by
      have hrew : ∀ j : Fin n, (((j.1 + 1 : ℕ) : ℝ) / (n : ℝ)) * H = ((j.1 + 1 : ℕ) : ℝ) * (H / (n : ℝ)) :=
        fun j => by ring
      simp_rw [hrew, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1
      have hnat : (∏ j : Fin n, (j.1 + 1)) = n.factorial := by
        rw [Fin.prod_univ_eq_prod_range (fun k => k + 1) n]
        exact Finset.prod_range_add_one_eq_factorial n
      exact_mod_cast hnat
    rw [hprod_fac] at hprod_ge
    have hfac_lb := pow_div_exp_le_factorial n
    have hfinal : (H / Real.exp 1) ^ n ≤ (n.factorial : ℝ) * (H / (n : ℝ)) ^ n := by
      have h1 := mul_le_mul_of_nonneg_right hfac_lb (by positivity : 0 ≤ (H / (n : ℝ)) ^ n)
      have hrew : ((n : ℝ) ^ n / Real.exp (n : ℝ)) * (H / (n : ℝ)) ^ n = (H / Real.exp 1) ^ n := by
        rw [div_pow, div_pow, ← Real.exp_nat_mul, mul_one]
        field_simp [hn_pos.ne', (Real.exp_pos (n : ℝ)).ne']
      linarith
    exact hfinal.trans hprod_ge

/-! ### Part 2: Exact First Fourier Cosine Coefficients for Holomorphic & Log-Factor Functions -/

/-- **Exact Harmonic First-Cosine Coefficient Identity (`Theorem 1.1 (iii)-(iv)`):**
    For any `f : ℂ → ℂ` holomorphic on an open neighborhood of `closedBall 0 R` (`R > 0`):
    `∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ * (f (circleMap 0 R θ)).re = Real.pi * R * (deriv f 0).re`. -/
theorem fourier_cos_re_holomorphic {R : ℝ} (hR : 0 < R) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.closedBall 0 R))
    (hf_open : DifferentiableAt ℂ f 0) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ * (f (circleMap 0 R θ)).re) =
      Real.pi * R * (deriv f 0).re := by
  -- Helper 1: `∫_0^{2π} e^{iθ} f(R e^{iθ}) dθ = 0` via Cauchy integral `∮ f(s) ds = 0`!
  have hplus0 : (∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp ((θ : ℂ) * Complex.I) * f (circleMap 0 R θ)) = 0 := by
    have hdc : DiffContOnCl ℂ f (Metric.ball 0 R) :=
      ⟨hf.mono ball_subset_closedBall, hf.continuousOn.mono closure_ball_subset_closedBall⟩
    have hci := hdc.circleIntegral_eq_zero hR.le
    rw [circleIntegral] at hci
    have hconst : (R : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hR.ne') Complex.I_ne_zero
    apply mul_left_cancel₀ hconst
    calc (R : ℂ) * Complex.I * ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp ((θ : ℂ) * Complex.I) * f (circleMap 0 R θ)
        = ∫ θ in (0 : ℝ)..(2 * Real.pi), (R : ℂ) * Complex.I * (Complex.exp ((θ : ℂ) * Complex.I) * f (circleMap 0 R θ)) :=
          (intervalIntegral.integral_const_mul _ _).symm
      _ = ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (circleMap 0 R) θ • f (circleMap 0 R θ) := by
          apply intervalIntegral.integral_congr
          intro θ _
          simp only [deriv_circleMap, circleMap, zero_add, smul_eq_mul]; ring
      _ = 0 := hci
      _ = (R : ℂ) * Complex.I * 0 := (mul_zero _).symm
  -- Helper 2: `∫_0^{2π} e^{-iθ} f(R e^{iθ}) dθ = 2 π R * deriv f 0` via `dslope f 0` + Mean Value Property!
  have hminus : (∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (-((θ : ℂ) * Complex.I)) * f (circleMap 0 R θ)) =
      (2 * Real.pi * R : ℝ) * deriv f 0 := by
    let g : ℂ → ℂ := dslope f 0
    have hg_diff : DifferentiableOn ℂ g (Metric.closedBall 0 R) :=
      (Complex.differentiableOn_dslope (Metric.closedBall_mem_nhds 0 hR)).mpr hf
    have havg := circleAverage_of_differentiable_on_off_countable (c := (0 : ℂ)) (R := R) (s := ∅) countable_empty
      (by simpa [abs_of_pos hR] using hg_diff.continuousOn)
      (fun z hz => hg_diff.differentiableAt (Metric.closedBall_mem_nhds_of_mem (by simpa [abs_of_pos hR] using hz.1)))
    rw [Real.circleAverage] at havg
    have hg0 : g 0 = deriv f 0 := by simp [g]
    rw [hg0] at havg
    have hint_g : (∫ θ in (0 : ℝ)..(2 * Real.pi), g (circleMap 0 R θ)) = (2 * Real.pi : ℂ) * deriv f 0 := by
      have h1 := congrArg (fun z : ℂ => (2 * Real.pi : ℂ) * z) havg
      simp only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat] at h1
      have h2pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
      rw [← mul_assoc, mul_inv_cancel₀ h2pi_ne, one_mul] at h1
      simpa [mul_assoc] using h1
    have hexp0 : (∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (-((θ : ℂ) * Complex.I)) * f 0) = 0 := by
      rw [intervalIntegral.integral_mul_const]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 2 * Real.pi)
        (f := fun θ : ℝ => Complex.I * Complex.exp (-((θ : ℂ) * Complex.I)))
        (f' := fun θ => Complex.exp (-((θ : ℂ) * Complex.I)))
        (fun θ _ => by
          have h1 : HasDerivAt (fun x : ℝ => -((x : ℂ) * Complex.I)) (-Complex.I) θ := by
            simpa [Function.comp_def] using (((hasDerivAt_id' (θ : ℂ)).mul_const Complex.I).neg).comp_ofReal
          have h2 : HasDerivAt (fun x : ℝ => Complex.I * Complex.exp (-((x : ℂ) * Complex.I)))
              (Complex.I * (Complex.exp (-((θ : ℂ) * Complex.I)) * -Complex.I)) θ := by
            simpa [Function.comp_def] using ((Complex.hasDerivAt_exp _).comp θ h1).const_mul Complex.I
          convert h2 using 1
          calc Complex.exp (-((θ : ℂ) * Complex.I))
              = -(Complex.I * Complex.I) * Complex.exp (-((θ : ℂ) * Complex.I)) := by
                  rw [Complex.I_mul_I, neg_neg, one_mul]
            _ = Complex.I * (Complex.exp (-((θ : ℂ) * Complex.I)) * -Complex.I) := by ring)
        ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.mul continuous_const).neg)).intervalIntegrable _ _)
      rw [hftc]; simp [Complex.exp_neg, Complex.exp_two_pi_mul_I]
    have hpt : ∀ θ : ℝ, Complex.exp (-((θ : ℂ) * Complex.I)) * f (circleMap 0 R θ) =
        (R : ℂ) * g (circleMap 0 R θ) + Complex.exp (-((θ : ℂ) * Complex.I)) * f 0 := by
      intro θ
      have hsub := sub_smul_dslope f 0 (circleMap 0 R θ)
      simp only [sub_zero, smul_eq_mul] at hsub
      have hcm : circleMap 0 R θ = (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by simp [circleMap]
      have h1 : f (circleMap 0 R θ) = f 0 + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * g (circleMap 0 R θ) := by
        dsimp [g]; rw [← hcm]; linear_combination -hsub
      rw [h1, mul_add]
      have hcancel : Complex.exp (-((θ : ℂ) * Complex.I)) * ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * g (circleMap 0 R θ)) =
          (R : ℂ) * g (circleMap 0 R θ) := by
        have : Complex.exp (-((θ : ℂ) * Complex.I)) * Complex.exp ((θ : ℂ) * Complex.I) = 1 := by
          rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
        linear_combination (R : ℂ) * g (circleMap 0 R θ) * this
      rw [hcancel]; ring
    simp_rw [hpt]
    have hi1 : IntervalIntegrable (fun θ => (R : ℂ) * g (circleMap 0 R θ)) volume 0 (2 * Real.pi) :=
      (continuous_const.mul (hg_diff.continuousOn.comp_continuous (continuous_circleMap 0 R)
        (fun θ => by simp [mem_closedBall, dist_zero_right, abs_of_pos hR]))).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun θ => Complex.exp (-((θ : ℂ) * Complex.I)) * f 0) volume 0 (2 * Real.pi) :=
      ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.mul continuous_const).neg)).mul continuous_const).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul, hint_g, hexp0, add_zero]
    push_cast; ring
  -- Combine `cos θ * Re(f) = (1 / 2) * Re((e^{iθ} + e^{-iθ}) * f)`!
  have hpt_re : ∀ θ : ℝ, Real.cos θ * (f (circleMap 0 R θ)).re =
      ((1 / 2 : ℝ) * (Complex.exp ((θ : ℂ) * Complex.I) * f (circleMap 0 R θ) +
        Complex.exp (-((θ : ℂ) * Complex.I)) * f (circleMap 0 R θ)).re) := by
    intro θ
    have hsum_exp : Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-((θ : ℂ) * Complex.I)) =
        ((2 * Real.cos θ : ℝ) : ℂ) := by
      rw [Complex.exp_mul_I, show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg]
      push_cast; ring
    have hfac : Complex.exp ((θ : ℂ) * Complex.I) * f (circleMap 0 R θ) +
        Complex.exp (-((θ : ℂ) * Complex.I)) * f (circleMap 0 R θ) =
        ((2 * Real.cos θ : ℝ) : ℂ) * f (circleMap 0 R θ) := by
      rw [← add_mul, hsum_exp]
    rw [hfac, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; ring
  simp_rw [hpt_re]
  rw [intervalIntegral.integral_const_mul]
  have hf_cont_c : Continuous (fun θ => f (circleMap 0 R θ)) :=
    hf.continuousOn.comp_continuous (continuous_circleMap 0 R)
      (fun θ => by simp [mem_closedBall, dist_zero_right, abs_of_pos hR])
  have hi_p : IntervalIntegrable (fun θ => Complex.exp ((θ : ℂ) * Complex.I) * f (circleMap 0 R θ)) volume 0 (2 * Real.pi) :=
    ((Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).mul hf_cont_c).intervalIntegrable _ _
  have hi_m : IntervalIntegrable (fun θ => Complex.exp (-((θ : ℂ) * Complex.I)) * f (circleMap 0 R θ)) volume 0 (2 * Real.pi) :=
    ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.mul continuous_const).neg)).mul hf_cont_c).intervalIntegrable _ _
  change 1 / 2 * (∫ θ in (0 : ℝ)..(2 * Real.pi),
    Complex.reCLM (Complex.exp ((θ : ℂ) * Complex.I) * f (circleMap 0 R θ) +
      Complex.exp (-((θ : ℂ) * Complex.I)) * f (circleMap 0 R θ))) = _
  rw [Complex.reCLM.intervalIntegral_comp_comm (hi_p.add hi_m), intervalIntegral.integral_add hi_p hi_m,
    hplus0, hminus, zero_add]
  simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

/-- **Exact Outside First-Cosine Coefficient (`‖a‖ > R`, Theorem 1.1 (iv)):**
    For `R > 0` and `R < ‖a‖`:
    `∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ * Real.log ‖1 - circleMap 0 R θ / a‖ = -Real.pi * R * (a⁻¹).re`. -/
theorem fourier_cos_log_one_sub_outside {R : ℝ} (hR : 0 < R) {a : ℂ} (ha : R < ‖a‖) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ * Real.log ‖1 - circleMap 0 R θ / a‖) =
      -Real.pi * R * (a⁻¹).re := by
  have ha_ne : a ≠ 0 := norm_pos_iff.mp (lt_trans hR ha)
  let f : ℂ → ℂ := fun z => Complex.log (1 - z / a)
  have hre_pos : ∀ z ∈ Metric.closedBall (0 : ℂ) R, 0 < (1 - z / a).re := fun z hz => by
    have hlt1 : ‖z / a‖ < 1 := by
      rw [norm_div, div_lt_one (norm_pos_iff.mpr ha_ne)]
      exact lt_of_le_of_lt (mem_closedBall_zero_iff.mp hz) ha
    have hre_le : (z / a).re ≤ ‖z / a‖ := Complex.re_le_norm _
    simp only [Complex.sub_re, Complex.one_re]; linarith
  have hf_diff : DifferentiableOn ℂ f (Metric.closedBall 0 R) := fun z hz => by
    change DifferentiableWithinAt ℂ (fun w => Complex.log (1 - w / a)) (Metric.closedBall 0 R) z
    have h1 : DifferentiableAt ℂ (fun w : ℂ => 1 - w / a) z :=
      (differentiableAt_const (1 : ℂ)).sub (differentiableAt_id.div_const a)
    exact ((Complex.differentiableAt_log (Or.inl (hre_pos z hz))).comp z h1).differentiableWithinAt
  have hf_d0 : deriv f 0 = -a⁻¹ := by
    have h1 : HasDerivAt (fun z : ℂ => 1 - z / a) (-a⁻¹) 0 := by
      have hsub := (hasDerivAt_const (0 : ℂ) (1 : ℂ)).sub ((hasDerivAt_id' (0 : ℂ)).div_const a)
      convert hsub using 1
      ring
    have hlog1 : HasDerivAt Complex.log (1 - (0 : ℂ) / a)⁻¹ (1 - (0 : ℂ) / a) := by
      simpa using Complex.hasDerivAt_log (Or.inl (by norm_num : (0 : ℝ) < (1 : ℂ).re))
    have h2 := hlog1.comp (0 : ℂ) h1
    simpa [f, Function.comp_def] using h2.deriv
  have hlog_eq : ∀ θ : ℝ, Real.log ‖1 - circleMap 0 R θ / a‖ = (f (circleMap 0 R θ)).re := fun θ => by
    simp [f, Complex.log_re]
  simp_rw [hlog_eq]
  rw [fourier_cos_re_holomorphic hR hf_diff (hf_diff.differentiableAt (Metric.closedBall_mem_nhds 0 hR)),
    hf_d0, Complex.neg_re]
  ring

/-- **Exact Inside First-Cosine Coefficient (`0 < ‖a‖ < R`, Theorem 1.1 (iii)):**
    For `R > 0` and `0 < ‖a‖ < R`:
    `∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ * Real.log ‖1 - circleMap 0 R θ / a‖ = -Real.pi * (a.re / R)`. -/
theorem fourier_cos_log_one_sub_inside {R : ℝ} (hR : 0 < R) {a : ℂ} (ha0 : a ≠ 0) (haR : ‖a‖ < R) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ * Real.log ‖1 - circleMap 0 R θ / a‖) =
      -Real.pi * (a.re / R) := by
  -- Use `‖1 - R e^{iθ} / a‖ = (R / ‖a‖) * ‖1 - (a / R) e^{-iθ}‖`, plus `‖1 - (a / R) e^{-iθ}‖ = ‖1 - (star a / R) e^{iθ}‖`!
  have hpt : ∀ θ : ℝ, Real.log ‖1 - circleMap 0 R θ / a‖ =
      Real.log (R / ‖a‖) + Real.log ‖1 - circleMap 0 1 θ / ((R : ℂ) / star a)‖ := by
    intro θ
    have hcmR : circleMap 0 R θ = (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by simp [circleMap]
    have hcm1 : circleMap 0 1 θ = Complex.exp ((θ : ℂ) * Complex.I) := by simp [circleMap]
    have hstar_ne : star a ≠ 0 := star_ne_zero.mpr ha0
    have hRc_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
    have hnorm_fac : ‖1 - circleMap 0 R θ / a‖ = (R / ‖a‖) * ‖1 - circleMap 0 1 θ / ((R : ℂ) / star a)‖ := by
      rw [hcmR, hcm1]
      have h1 : 1 - (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) / a =
          -((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) / a) *
            (1 - (a / (R : ℂ)) * Complex.exp (-((θ : ℂ) * Complex.I))) := by
        have hexp : Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (-((θ : ℂ) * Complex.I)) = 1 := by
          rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
        have hprod1 : ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) / a) *
            ((a / (R : ℂ)) * Complex.exp (-((θ : ℂ) * Complex.I))) = 1 := by
          calc ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) / a) *
                ((a / (R : ℂ)) * Complex.exp (-((θ : ℂ) * Complex.I)))
              = ((R : ℂ) / (R : ℂ)) * (a / a) * (Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (-((θ : ℂ) * Complex.I))) := by ring
            _ = 1 := by rw [div_self hRc_ne, div_self ha0, hexp, mul_one, mul_one]
        linear_combination -hprod1
      rw [h1, norm_mul, norm_neg, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      congr 1
      -- `‖1 - (a / R) e^{-iθ}‖ = ‖star (1 - (a / R) e^{-iθ})‖ = ‖1 - (star a / R) e^{iθ}‖`!
      rw [← norm_star, Complex.star_def, map_sub, map_one, map_mul, map_div₀, Complex.conj_ofReal,
        ← Complex.exp_conj, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_neg]
      congr 2; rw [← Complex.star_def]; field_simp [hstar_ne, hRc_ne]
    have hpos2 : 0 < ‖1 - circleMap 0 1 θ / ((R : ℂ) / star a)‖ := by
      refine norm_pos_iff.mpr (sub_ne_zero.mpr fun heq => ?_)
      have h1 := congrArg norm heq
      rw [norm_one, norm_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le, norm_star] at h1
      have hcm_n : ‖circleMap 0 1 θ‖ = 1 := by simp [circleMap]
      rw [hcm_n, one_div_div] at h1
      have : ‖a‖ = R := (div_eq_one_iff_eq hR.ne').mp h1.symm
      linarith
    rw [hnorm_fac, Real.log_mul (div_pos hR (norm_pos_iff.mpr ha0)).ne' hpos2.ne']
  simp_rw [hpt, mul_add]
  have hcont_log : Continuous (fun θ : ℝ => Real.cos θ * Real.log ‖1 - circleMap 0 1 θ / ((R : ℂ) / star a)‖) := by
    have hgt1 : 1 < ‖(R : ℂ) / star a‖ := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le, norm_star,
        one_lt_div (norm_pos_iff.mpr ha0)]; exact haR
    refine Real.continuous_cos.mul (Continuous.log ?_ ?_)
    · exact (continuous_const.sub ((continuous_circleMap 0 1).div_const _)).norm
    · intro θ; refine norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h => ?_)
      have h1 := congrArg norm h
      have hcm1_n : ‖circleMap 0 1 θ‖ = 1 := by simp [circleMap]
      rw [norm_one, norm_div, hcm1_n] at h1
      have hne0 : ‖(R : ℂ) / star a‖ ≠ 0 := by linarith
      have : ‖(R : ℂ) / star a‖ = 1 := by
        have h2 := (eq_div_iff hne0).mp h1
        linarith
      linarith
  have hi_cos : IntervalIntegrable (fun θ : ℝ => Real.cos θ * Real.log (R / ‖a‖)) volume 0 (2 * Real.pi) :=
    (Real.continuous_cos.mul continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hi_cos (hcont_log.intervalIntegrable _ _)]
  have hcos0 : (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ * Real.log (R / ‖a‖)) = 0 := by
    rw [intervalIntegral.integral_mul_const]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 2 * Real.pi)
      (f := Real.sin) (f' := Real.cos) (fun θ _ => Real.hasDerivAt_sin θ) (Real.continuous_cos.intervalIntegrable _ _)
    rw [hftc]; simp [Real.sin_two_pi]
  rw [hcos0, zero_add]
  have hgt1 : (1 : ℝ) < ‖(R : ℂ) / star a‖ := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le, norm_star,
      one_lt_div (norm_pos_iff.mpr ha0)]; exact haR
  rw [fourier_cos_log_one_sub_outside zero_lt_one hgt1]
  have hinv_re : (((R : ℂ) / star a)⁻¹).re = a.re / R := by
    rw [inv_div, Complex.div_ofReal_re, Complex.star_def, Complex.conj_re]
  rw [hinv_re]; ring

/-! ### Part 3: Lemma 6.2(a) Exponential-Factor Bound & Markov 4-Function Good-Radius Lemma -/

/-- **Lemma 6.2(a) Exponential-Factor Bound (line 807):**
    For any `k ≥ 1`, `D > 0`, and `t ≥ 0`:
    `Real.exp (-t / (2 * (k : ℝ))) * (1 + 2 * t / D) ≤ 1 + 4 * (k : ℝ) / D`. -/
theorem lemma_6_2_exp_factor_bound {k : ℕ} (hk : 1 ≤ k) {D t : ℝ} (hD : 0 < D) (ht : 0 ≤ t) :
    Real.exp (-t / (2 * (k : ℝ))) * (1 + 2 * t / D) ≤ 1 + 4 * (k : ℝ) / D := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  set u : ℝ := t / (2 * (k : ℝ))
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  have hexp_le1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hu_exp_le1 : u * Real.exp (-u) ≤ 1 := by
    have h1 : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos u)]
    linarith
  have hrew : Real.exp (-t / (2 * (k : ℝ))) * (1 + 2 * t / D) =
      Real.exp (-u) + (4 * (k : ℝ) / D) * (u * Real.exp (-u)) := by
    have hneg : -t / (2 * (k : ℝ)) = -u := by dsimp [u]; ring
    rw [hneg]; dsimp [u]; field_simp [hk_pos.ne', hD.ne']; ring
  rw [hrew]
  nlinarith [div_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hk_pos) hD]

/-- **Markov 4-Function Simultaneous Good-Radius Selection (Theorem 1.1, line 928):**
    For any `a < b`, any finite forbidden set `F : Finset ℝ`, and any four nonnegative integrable
    functions `f : Fin 4 → ℝ → ℝ` on `Set.Icc a b`, there exists `R ∈ Set.Icc a b` with `R ∉ F`
    such that for ALL `j : Fin 4`:
    `f j R ≤ 10 * ((b - a)⁻¹ * ∫ r in a..b, f j r)`. -/
theorem markov_four_good_radius {a b : ℝ} (hab : a < b) (F : Finset ℝ)
    (f : Fin 4 → ℝ → ℝ)
    (hf_nn : ∀ j r, r ∈ Set.Icc a b → 0 ≤ f j r)
    (hf_int : ∀ j, IntegrableOn (f j) (Set.Icc a b) volume) :
    ∃ R ∈ Set.Icc a b, R ∉ F ∧
      ∀ j : Fin 4, f j R ≤ 10 * ((b - a)⁻¹ * ∫ r in a..b, f j r) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  let avg : Fin 4 → ℝ := fun j => (b - a)⁻¹ * ∫ r in a..b, f j r
  have havg_nn : ∀ j, 0 ≤ avg j := fun j =>
    mul_nonneg (inv_nonneg.mpr hba.le) (intervalIntegral.integral_nonneg hab.le (hf_nn j))
  let bad : Fin 4 → Set ℝ := fun j => {r ∈ Set.Icc a b | 10 * avg j < f j r}
  -- Each `bad j` has outer measure `volume (bad j) ≤ (1 / 10) * (b - a)` (by Markov's inequality)!
  have hbad_vol : ∀ j : Fin 4, volume (bad j) ≤ ENNReal.ofReal ((b - a) / 10) := by
    intro j
    by_cases havg0 : avg j = 0
    · -- If `avg j = 0`, then `∫_{Icc a b} f j = 0` and `f j ≥ 0` on `Icc a b`, so `f j = 0` a.e. on `Icc a b`!
      have hint0 : ∫ r in Set.Icc a b, f j r = 0 := by
        have h1 : ∫ r in a..b, f j r = 0 := by
          have := havg0; dsimp [avg] at this
          exact (mul_eq_zero.mp this).resolve_left (inv_ne_zero hba.ne')
        rwa [intervalIntegral.integral_of_le hab.le, ← MeasureTheory.integral_Icc_eq_integral_Ioc] at h1
      have hae0 : f j =ᵐ[volume.restrict (Set.Icc a b)] 0 :=
        (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
          (ae_restrict_of_forall_mem measurableSet_Icc (hf_nn j)) (hf_int j)).mp hint0
      have hvol0 : volume (bad j) = 0 := by
        rw [← Measure.restrict_apply_univ, show volume.restrict (bad j) univ = volume (bad j) by simp]
        have hsub : bad j ⊆ {r ∈ Set.Icc a b | f j r ≠ 0} := fun r ⟨hr, hgt⟩ =>
          ⟨hr, by rw [havg0, mul_zero] at hgt; exact hgt.ne'⟩
        have hnull : volume {r ∈ Set.Icc a b | f j r ≠ 0} = 0 := by
          have h1 : (volume.restrict (Set.Icc a b)) {r | f j r ≠ 0} = 0 := by
            rw [← MeasureTheory.ae_iff]
            exact hae0.mono fun r hr => by simpa using hr
          rw [Measure.restrict_apply' measurableSet_Icc] at h1
          have hset : {r ∈ Set.Icc a b | f j r ≠ 0} = {r | f j r ≠ 0} ∩ Set.Icc a b := by
            ext r; simp [and_comm]
          rw [hset]; exact h1
        exact measure_mono_null hsub hnull
      rw [hvol0]; exact bot_le
    · have havg_pos : 0 < avg j := lt_of_le_of_ne (havg_nn j) (Ne.symm havg0)
      have hmarkov := MeasureTheory.mul_meas_ge_le_lintegral₀ (μ := volume.restrict (Set.Icc a b))
        (f := fun r => ENNReal.ofReal (f j r))
        (hf_int j).aemeasurable.ennreal_ofReal (ENNReal.ofReal (10 * avg j))
      have hsub_ge : bad j ⊆ Set.Icc a b ∩ {r | ENNReal.ofReal (10 * avg j) ≤ ENNReal.ofReal (f j r)} :=
        fun r ⟨hr, hgt⟩ => ⟨hr, ENNReal.ofReal_le_ofReal hgt.le⟩
      have hmeas_le : volume (bad j) ≤ (volume.restrict (Set.Icc a b)) {r | ENNReal.ofReal (10 * avg j) ≤ ENNReal.ofReal (f j r)} := by
        rw [Measure.restrict_apply' measurableSet_Icc]
        exact measure_mono (by simpa [Set.inter_comm] using hsub_ge)
      have hlint : ∫⁻ r in Set.Icc a b, ENNReal.ofReal (f j r) = ENNReal.ofReal ((b - a) * avg j) := by
        rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hf_int j)
          (ae_restrict_of_forall_mem measurableSet_Icc (hf_nn j))]
        congr 1
        dsimp [avg]
        rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le]
        field_simp [hba.ne']
      rw [hlint] at hmarkov
      have hstep : ENNReal.ofReal (10 * avg j) * volume (bad j) ≤ ENNReal.ofReal ((b - a) * avg j) :=
        (mul_le_mul_right hmeas_le _).trans hmarkov
      have hpos_enn : ENNReal.ofReal (10 * avg j) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      have htop_enn : ENNReal.ofReal (10 * avg j) ≠ ⊤ := ENNReal.ofReal_ne_top
      have hdiv : volume (bad j) ≤ ENNReal.ofReal ((b - a) * avg j) / ENNReal.ofReal (10 * avg j) :=
        (ENNReal.le_div_iff_mul_le (Or.inl hpos_enn) (Or.inl htop_enn)).mpr (by rw [mul_comm]; exact hstep)
      have hdiv_eq : ENNReal.ofReal ((b - a) * avg j) / ENNReal.ofReal (10 * avg j) = ENNReal.ofReal ((b - a) / 10) := by
        rw [← ENNReal.ofReal_div_of_pos (by positivity)]
        congr 1; field_simp [havg_pos.ne']
      exact hdiv.trans_eq hdiv_eq
  -- Union of the 4 bad sets plus finite `F` has measure `≤ 4 * (b - a) / 10 < b - a = volume (Icc a b)`!
  let U_bad : Set ℝ := (⋃ j : Fin 4, bad j) ∪ (F : Set ℝ)
  have hU_lt : volume U_bad < volume (Set.Icc a b) := by
    have hF_zero : volume (F : Set ℝ) = 0 := F.finite_toSet.measure_zero volume
    have hU_le : volume U_bad ≤ ENNReal.ofReal (4 * ((b - a) / 10)) := by
      calc volume U_bad ≤ volume (⋃ j : Fin 4, bad j) + volume (F : Set ℝ) := measure_union_le _ _
        _ = volume (⋃ j : Fin 4, bad j) := by rw [hF_zero, add_zero]
        _ ≤ ∑ j : Fin 4, volume (bad j) := measure_iUnion_fintype_le _ _
        _ ≤ ∑ _j : Fin 4, ENNReal.ofReal ((b - a) / 10) := Finset.sum_le_sum (fun j _ => hbad_vol j)
        _ = (4 : ENNReal) * ENNReal.ofReal ((b - a) / 10) := by simp
        _ = ENNReal.ofReal (4 * ((b - a) / 10)) := by
            rw [ENNReal.ofReal_mul (by norm_num)]; simp
    rw [Real.volume_Icc]
    exact lt_of_le_of_lt hU_le (ENNReal.ofReal_lt_ofReal_iff hba |>.mpr (by linarith))
  have hne_good : (Set.Icc a b \ U_bad).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, Set.diff_eq_empty] at hempty
    exact not_le_of_gt hU_lt (measure_mono hempty)
  rcases hne_good with ⟨R, hR_Icc, hR_not_bad⟩
  refine ⟨R, hR_Icc, fun hRF => hR_not_bad (Or.inr hRF), fun j => ?_⟩
  by_contra hgt; push Not at hgt
  exact hR_not_bad (Or.inl (Set.mem_iUnion.mpr ⟨j, hR_Icc, hgt⟩))

end DualSmale.Proofs
end
end