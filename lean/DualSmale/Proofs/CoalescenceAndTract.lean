/-
DualSmale — Propositions 4.3 (three-phase coalescence of first targets, |S| = 1) and
4.4 (twice-punctured disc-lifting covering property and universal logarithmic tract Ψ : ℍ → Ω).
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import DualSmale.Defs.Basic
public import DualSmale.Proofs.Section2Discharge
public import DualSmale.Proofs.Section3Macro
public import DualSmale.Proofs.MultiphasePlanar
public import DualSmale.Proofs.PlanarACF
public import DualSmale.Proofs.SchlichtAndKoebe
public import DualSmale.Proofs.CoalescenceCores
public import DualSmale.Proofs.CoalescencePhases
public import DualSmale.Proofs.TractAndCovering

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

noncomputable section

namespace DualSmale.Proofs

open DualSmale Polynomial Complex Filter Metric Set Topology MeasureTheory
open scoped Topology BigOperators Interval Classical

/-! ### Part 1: Monotone Telescoping Engine for Three-Phase Switching Schedules -/

/-- A switching schedule for one side (`i ∈ {1, 2}`) on `[r₀, R_end]` consists of up to 3
    `IsSubharmonicPhase`s `W 0, W 1, W 2` (all disjoint from `P` and from the other side's phases)
    active on up to 3 disjoint intervals `[a j, b j]` inside `[r₀, R_end]` separated by at most
    2 gaps of multiplicative ratio `≤ 18` each, with uniform energy bounds
    `c_min ≤ I_{W j}(a j)` and `I_{W j}(b j) ≤ E j` on each active piece. -/
structure SideSchedule (z₀ : ℂ) (r₀ R_end c_min : ℝ) where
  W : Fin 3 → ℂ → ℝ
  Rad : Fin 3 → ℝ
  E : Fin 3 → ℝ
  active : Fin 3 → Bool
  a : Fin 3 → ℝ
  b : Fin 3 → ℝ
  gap1 : ℝ × ℝ
  gap2 : ℝ × ℝ
  hphase : ∀ j, active j = true → IsSubharmonicPhase (W j) z₀ (Rad j)
  hrad : ∀ j, active j = true → b j < Rad j
  horder : ∀ j, active j = true → r₀ ≤ a j ∧ a j ≤ b j ∧ b j ≤ R_end
  hE_lo : ∀ j, active j = true → c_min ≤ dirichletEnergy (W j) z₀ (a j)
  hE_hi : ∀ j, active j = true → dirichletEnergy (W j) z₀ (b j) ≤ E j
  hE_pos : ∀ j, 0 < E j
  hgap1_ok : 0 < gap1.1 ∧ gap1.1 ≤ gap1.2 ∧ gap1.2 ≤ 18 * gap1.1
  hgap2_ok : 0 < gap2.1 ∧ gap2.1 ≤ gap2.2 ∧ gap2.2 ≤ 18 * gap2.1
  hcover : ∀ x ∈ Set.Ioo r₀ R_end,
    x ∈ Set.Icc gap1.1 gap1.2 ∨ x ∈ Set.Icc gap2.1 gap2.2 ∨
    ∃ j : Fin 3, active j = true ∧ x ∈ Set.Ioo (a j) (b j)

set_option maxHeartbeats 800000 in
/-- **Three-Phase Monotone Telescoping Engine (Prop 4.3, line 617–619):**
    Given a persistent phase `P` on `B(0, 2 R_end)` and two mutually disjoint `SideSchedule`s
    `S₁, S₂` on `[r₀, R_end]` (`0 < r₀ < R_end`, `0 < c_P ≤ I_P(r₀)`, `I_P(R_end) ≤ E_P`,
    `0 < c_min`), combining `lemma_4_1_b_multiphase_growth` (`k = 3`) across the finite sorted
    grid of breakpoints yields:
    `(R_end / (18 ^ 4 * r₀)) ^ 9 ≤ (E_P / c_P) * (∏ j, max 1 (S₁.E j / c_min)) * (∏ j, max 1 (S₂.E j / c_min))`! -/
theorem three_phase_switching_telescope
    {r₀ R_end c_P E_P c_min : ℝ} (hr₀ : 0 < r₀) (hR_gt : r₀ < R_end)
    (hcP : 0 < c_P) (hEP : 0 < E_P) (hcmin : 0 < c_min)
    {P_ph : ℂ → ℝ} (hP : IsSubharmonicPhase P_ph 0 (2 * R_end))
    (hP_lo : c_P ≤ dirichletEnergy P_ph 0 r₀)
    (hP_hi : dirichletEnergy P_ph 0 R_end ≤ E_P)
    (S₁ S₂ : SideSchedule 0 r₀ R_end c_min)
    (hdisj_P1 : ∀ j, S₁.active j = true → ∀ z ∈ Metric.ball (0 : ℂ) (S₁.Rad j), P_ph z * S₁.W j z = 0)
    (hdisj_P2 : ∀ j, S₂.active j = true → ∀ z ∈ Metric.ball (0 : ℂ) (S₂.Rad j), P_ph z * S₂.W j z = 0)
    (hdisj_12 : ∀ j₁ j₂, S₁.active j₁ = true → S₂.active j₂ = true →
      ∀ z ∈ Metric.ball (0 : ℂ) (min (S₁.Rad j₁) (S₂.Rad j₂)), S₁.W j₁ z * S₂.W j₂ z = 0) :
    (R_end / ((18 : ℝ) ^ 4 * r₀)) ^ 9 ≤
      (E_P / c_P) *
        (∏ j : Fin 3, max 1 (S₁.E j / c_min)) *
        (∏ j : Fin 3, max 1 (S₂.E j / c_min)) := by
  -- Collect all breakpoint endpoints clipped to `[r₀, R_end]` into a finite sorted list `pts`!
  let clip : ℝ → ℝ := fun x => max r₀ (min R_end x)
  let rawPts : Finset ℝ :=
    {r₀, R_end,
     clip S₁.gap1.1, clip S₁.gap1.2, clip S₁.gap2.1, clip S₁.gap2.2,
     clip S₂.gap1.1, clip S₂.gap1.2, clip S₂.gap2.1, clip S₂.gap2.2,
     clip (S₁.a 0), clip (S₁.b 0), clip (S₁.a 1), clip (S₁.b 1), clip (S₁.a 2), clip (S₁.b 2),
     clip (S₂.a 0), clip (S₂.b 0), clip (S₂.a 1), clip (S₂.b 1), clip (S₂.a 2), clip (S₂.b 2)}
  have hraw_sub : ∀ x ∈ rawPts, x ∈ Set.Icc r₀ R_end := by
    intro x hx
    have hclip : ∀ y, clip y ∈ Set.Icc r₀ R_end := fun y =>
      ⟨le_max_left _ _, max_le hR_gt.le (min_le_left _ _)⟩
    simp only [rawPts, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨le_rfl, hR_gt.le⟩
    · exact ⟨hR_gt.le, le_rfl⟩
    all_goals exact hclip _
  let pts : List ℝ := rawPts.sort (· ≤ ·)
  have hpts_sorted : pts.Pairwise (· < ·) := by
    have h1 := rawPts.pairwise_sort (· ≤ ·)
    have hnd := rawPts.sort_nodup (· ≤ ·)
    exact (List.pairwise_iff_getElem.mpr fun i j hi hj hij =>
      lt_of_le_of_ne (List.pairwise_iff_getElem.mp h1 i j hi hj hij)
        (fun heq => (Nat.ne_of_lt hij) (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq))))
  have hpts_len : 2 ≤ pts.length := by
    have hr0_mem : r₀ ∈ pts := (Finset.mem_sort (· ≤ ·)).mpr (by simp [rawPts])
    have hR_mem : R_end ∈ pts := (Finset.mem_sort (· ≤ ·)).mpr (by simp [rawPts])
    have hne : r₀ ≠ R_end := hR_gt.ne
    rcases pts with _ | ⟨x, _ | ⟨y, tl⟩⟩
    · simp at hr0_mem
    · simp at hr0_mem hR_mem; exact (hne (hr0_mem.trans hR_mem.symm)).elim
    · simp
  let m : ℕ := pts.length - 1
  have hm_pos : 1 ≤ m := by omega
  let x : Fin (m + 1) → ℝ := fun i => pts[i.1]'(by omega)
  have hx_strict : StrictMono x := fun i j hij =>
    List.pairwise_iff_getElem.mp hpts_sorted i.1 j.1 (by omega) (by omega) hij
  have hx0 : x ⟨0, by omega⟩ = r₀ := by
    have hmem : r₀ ∈ pts := (Finset.mem_sort (· ≤ ·)).mpr (by simp [rawPts])
    obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hmem
    have hge : r₀ ≤ x ⟨0, by omega⟩ := (hraw_sub _ ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _))).1
    have hle : x ⟨0, by omega⟩ ≤ r₀ := by
      conv_rhs => rw [← hkeq]
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · exact le_rfl
      · exact (hx_strict (show (⟨0, by omega⟩ : Fin (m + 1)) < ⟨k, by omega⟩ from hkpos)).le
    exact le_antisymm hle hge
  have hxm : x ⟨m, by omega⟩ = R_end := by
    have hmem : R_end ∈ pts := (Finset.mem_sort (· ≤ ·)).mpr (by simp [rawPts])
    obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hmem
    have hle : x ⟨m, by omega⟩ ≤ R_end := (hraw_sub _ ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _))).2
    have hge : R_end ≤ x ⟨m, by omega⟩ := by
      conv_lhs => rw [← hkeq]
      rcases eq_or_lt_of_le (show k ≤ m by omega) with rfl | hklt
      · exact le_rfl
      · exact (hx_strict (show (⟨k, by omega⟩ : Fin (m + 1)) < ⟨m, by omega⟩ from hklt)).le
    exact le_antisymm hle hge
  have hx_pos : ∀ i : Fin (m + 1), 0 < x i := fun i =>
    lt_of_lt_of_le hr₀ ((hraw_sub _ ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _))).1)
  -- Define consecutive interval ratio `q k := x (k + 1) / x k > 1` (`k : Fin m`).
  let u : Fin m → ℝ := fun k => x ⟨k.1, by omega⟩
  let v : Fin m → ℝ := fun k => x ⟨k.1 + 1, by omega⟩
  have huv_lt : ∀ k : Fin m, u k < v k := fun k => hx_strict (show (⟨k.1, by omega⟩ : Fin (m + 1)) < ⟨k.1 + 1, by omega⟩ from Nat.lt_succ_self _)
  have hu_pos : ∀ k : Fin m, 0 < u k := fun k => hx_pos ⟨k.1, by omega⟩
  have hv_pos : ∀ k : Fin m, 0 < v k := fun k => hx_pos ⟨k.1 + 1, by omega⟩
  have hprod_all : (∏ k : Fin m, v k / u k) = R_end / r₀ := by
    let term : ℕ → ℝ := fun k => if h : k < m then x ⟨k + 1, by omega⟩ / x ⟨k, by omega⟩ else 1
    have hind : ∀ n (hn : n ≤ m), (∏ k ∈ Finset.range n, term k) =
        x ⟨n, by omega⟩ / x ⟨0, by omega⟩ := by
      intro n hn
      induction n with
      | zero => simp; exact (div_self (hx_pos ⟨0, by omega⟩).ne').symm
      | succ n' ih =>
        rw [Finset.prod_range_succ, ih (by omega)]
        have hterm : term n' = x ⟨n' + 1, by omega⟩ / x ⟨n', by omega⟩ := dif_pos (by omega)
        rw [hterm]
        have hne : x ⟨n', by omega⟩ ≠ 0 := (hx_pos ⟨n', by omega⟩).ne'
        field_simp [hne, (hx_pos ⟨0, by omega⟩).ne']
    have h1 := hind m le_rfl
    rw [hxm, hx0] at h1
    rw [← h1, ← Fin.prod_univ_eq_prod_range term m]
    refine Finset.prod_congr rfl fun k _ => ?_
    dsimp [term, v, u]; rw [dif_pos k.2]
  -- Classify each elementary interval `k : Fin m` using its midpoint `mid k := (u k + v k) / 2`!
  -- Because all gap and active endpoints are in `pts`, if `mid k` lies in `[g.1, g.2]` then `[u k, v k] ⊆ [g.1, g.2]`;
  -- and if `mid k` lies in `(a j, b j)` then `[u k, v k] ⊆ [a j, b j]`!
  let mid : Fin m → ℝ := fun k => (u k + v k) / 2
  have hmid_mem : ∀ k : Fin m, mid k ∈ Set.Ioo (u k) (v k) := fun k =>
    ⟨by dsimp [mid]; linarith [huv_lt k], by dsimp [mid]; linarith [huv_lt k]⟩
  have hno_pt_inside : ∀ (k : Fin m) (y : ℝ), y ∈ rawPts → ¬ (u k < y ∧ y < v k) := by
    intro k y hy ⟨h1, h2⟩
    obtain ⟨idx, hidx, hyeq⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort (· ≤ ·)).mpr hy)
    have hidx' : idx < pts.length := hidx
    have hlt1 : k.1 < idx := by
      by_contra hle; push_neg at hle
      have : x ⟨idx, by omega⟩ ≤ u k := by
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact le_rfl
        · exact (hx_strict (show (⟨idx, by omega⟩ : Fin (m + 1)) < ⟨k.1, by omega⟩ from hlt)).le
      dsimp [x] at this; rw [hyeq] at this; linarith
    have hlt2 : idx < k.1 + 1 := by
      by_contra hle; push_neg at hle
      have : v k ≤ x ⟨idx, by omega⟩ := by
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact le_rfl
        · exact (hx_strict (show (⟨k.1 + 1, by omega⟩ : Fin (m + 1)) < ⟨idx, by omega⟩ from hlt)).le
      dsimp [x] at this; rw [hyeq] at this; linarith
    omega
  -- Helper: if `clip p, clip q ∈ rawPts` and `p ≤ mid k ≤ q` (with `r₀ ≤ u k`, `v k ≤ R_end`), then `p ≤ u k` and `v k ≤ q`!
  have hinterval_sub : ∀ (k : Fin m) (p q : ℝ), clip p ∈ rawPts → clip q ∈ rawPts →
      p ≤ mid k → mid k ≤ q → p ≤ u k ∧ v k ≤ q := by
    intro k p q hp hq hpm hmq
    have hu_r0 : r₀ ≤ u k := (hraw_sub _ ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _))).1
    have hv_R : v k ≤ R_end := (hraw_sub _ ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _))).2
    constructor
    · by_contra hgt; push_neg at hgt
      have hclip_eq : clip p = p := by
        dsimp [clip]; rw [min_eq_right (by linarith [hmid_mem k |>.2]), max_eq_right (by linarith)]
      exact hno_pt_inside k p (hclip_eq ▸ hp) ⟨hgt, lt_of_le_of_lt hpm (hmid_mem k).2⟩
    · by_contra hlt; push_neg at hlt
      have hclip_eq : clip q = q := by
        dsimp [clip]; rw [min_eq_right (by linarith), max_eq_right (by linarith [(hmid_mem k).1])]
      exact hno_pt_inside k q (hclip_eq ▸ hq) ⟨lt_of_lt_of_le (hmid_mem k).1 hmq, hlt⟩
  -- Define the 4 gap subsets of `Fin m` and the active subset `Act`!
  let G11 : Finset (Fin m) := Finset.univ.filter fun k => mid k ∈ Set.Icc S₁.gap1.1 S₁.gap1.2
  let G12 : Finset (Fin m) := Finset.univ.filter fun k => mid k ∈ Set.Icc S₁.gap2.1 S₁.gap2.2
  let G21 : Finset (Fin m) := Finset.univ.filter fun k => mid k ∈ Set.Icc S₂.gap1.1 S₂.gap1.2
  let G22 : Finset (Fin m) := Finset.univ.filter fun k => mid k ∈ Set.Icc S₂.gap2.1 S₂.gap2.2
  let Gap : Finset (Fin m) := G11 ∪ G12 ∪ G21 ∪ G22
  let Act : Finset (Fin m) := Finset.univ \ Gap
  -- Product of `v k / u k` over ANY subset `G ⊆ Fin m` contained in a single gap `[p, q]` (`q ≤ 18 p`) is `≤ 18`!
  have hgap_prod : ∀ (G : Finset (Fin m)) (p q : ℝ), 0 < p → q ≤ 18 * p →
      (∀ k ∈ G, p ≤ u k ∧ v k ≤ q) → (∏ k ∈ G, v k / u k) ≤ 18 := by
    intro G p q hp hq hsub
    -- Monotone telescoping: for any subset `G` of `[p, q]`, `∏_{k ∈ G} (v k / u k) ≤ q / p ≤ 18`!
    have htele : ∀ (n : ℕ) (S : Finset (Fin m)), (∀ k ∈ S, k.1 < n) → (∀ k ∈ S, p ≤ u k) →
        (∏ k ∈ S, v k / u k) ≤ (if hne : S.Nonempty then v (S.max' hne) else p) / p := by
      intro n
      induction n with
      | zero =>
        intro S hlt _
        have hS0 : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun k hk => Nat.not_lt_zero k.1 (hlt k hk)
        simp [hS0, div_self hp.ne']
      | succ n' ih =>
        intro S hlt hlo
        by_cases hne : S.Nonempty
        · set kM := S.max' hne
          have hkM_mem : kM ∈ S := Finset.max'_mem S hne
          rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp (hlt kM hkM_mem)) with hEq | hLt
          · let S' := S.erase kM
            have hS'_lt : ∀ k ∈ S', k.1 < n' := fun k hk => by
              have hle : k ≤ kM := Finset.le_max' S k (Finset.mem_of_mem_erase hk)
              have hne' : k ≠ kM := Finset.ne_of_mem_erase hk
              have : k.1 < kM.1 := lt_of_le_of_ne hle (fun h => hne' (Fin.ext h))
              omega
            have hih := ih S' hS'_lt (fun k hk => hlo k (Finset.mem_of_mem_erase hk))
            rw [← Finset.mul_prod_erase S _ hkM_mem, dif_pos hne]
            by_cases hS'ne : S'.Nonempty
            · rw [dif_pos hS'ne] at hih
              have hk'lt : (S'.max' hS'ne).1 < kM.1 := by
                have := hS'_lt _ (Finset.max'_mem S' hS'ne); omega
              have hv_le_u : v (S'.max' hS'ne) ≤ u kM := by
                have hle_idx : (S'.max' hS'ne).1 + 1 ≤ kM.1 := hk'lt
                rcases eq_or_lt_of_le hle_idx with h1 | h1
                · have hfin : (⟨(S'.max' hS'ne).1 + 1, by omega⟩ : Fin (m + 1)) = ⟨kM.1, by omega⟩ := Fin.ext h1
                  exact (congrArg x hfin).le
                · exact (hx_strict (show (⟨(S'.max' hS'ne).1 + 1, by omega⟩ : Fin (m + 1)) < ⟨kM.1, by omega⟩ from h1)).le
              have h1 : (v kM / u kM) * (v (S'.max' hS'ne) / p) ≤ v kM / p := by
                have hpos1 : 0 < u kM := hu_pos kM
                have hpos2 : 0 < v kM := hv_pos kM
                have hmul := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hv_le_u hp.le) (div_pos hpos2 hpos1).le
                have hsimp : (v kM / u kM) * (u kM / p) = v kM / p := by field_simp [hpos1.ne', hp.ne']
                linarith
              exact (mul_le_mul_of_nonneg_left hih (div_pos (hv_pos kM) (hu_pos kM)).le).trans h1
            · rw [dif_neg hS'ne, div_self hp.ne'] at hih
              have h1 : v kM / u kM ≤ v kM / p := div_le_div_of_nonneg_left (hv_pos kM).le hp (hlo kM hkM_mem)
              calc (v kM / u kM) * (∏ k ∈ S', v k / u k) ≤ (v kM / u kM) * 1 :=
                    mul_le_mul_of_nonneg_left hih (div_pos (hv_pos kM) (hu_pos kM)).le
                _ = v kM / u kM := mul_one _
                _ ≤ v kM / p := h1
          · exact ih S (fun k hk => lt_of_le_of_lt (Finset.le_max' S k hk) hLt) hlo
        · simp [Finset.not_nonempty_iff_eq_empty.mp hne, div_self hp.ne']
    have h1 := htele m G (fun k _ => k.2) (fun k hk => (hsub k hk).1)
    by_cases hne : G.Nonempty
    · rw [dif_pos hne] at h1
      have h2 : v (G.max' hne) / p ≤ 18 := (div_le_iff₀ hp).mpr ((hsub _ (Finset.max'_mem G hne)).2.trans hq)
      exact h1.trans h2
    · rw [dif_neg hne, div_self hp.ne'] at h1; linarith
  have hGap_prod_le : (∏ k ∈ Gap, v k / u k) ≤ (18 : ℝ) ^ 4 := by
    have hterm_ge1 : ∀ k : Fin m, 1 ≤ v k / u k := fun k => (one_le_div (hu_pos k)).mpr (huv_lt k).le
    have hnn : ∀ S : Finset (Fin m), 0 ≤ ∏ k ∈ S, v k / u k := fun S =>
      Finset.prod_nonneg fun k _ => (div_pos (hv_pos k) (hu_pos k)).le
    have hone_le : ∀ S : Finset (Fin m), 1 ≤ ∏ k ∈ S, v k / u k := fun S => by
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih => rw [Finset.prod_insert ha]; nlinarith [hterm_ge1 a]
    have hsub_prod : ∀ A B : Finset (Fin m), (∏ k ∈ A ∪ B, v k / u k) ≤ (∏ k ∈ A, v k / u k) * (∏ k ∈ B, v k / u k) := fun A B => by
      rw [← Finset.prod_union_inter]
      have hge1 : 1 ≤ ∏ k ∈ A ∩ B, v k / u k := hone_le (A ∩ B)
      have hnnU : 0 ≤ ∏ k ∈ A ∪ B, v k / u k := hnn (A ∪ B)
      nlinarith
    have hG11 : (∏ k ∈ G11, v k / u k) ≤ 18 := hgap_prod G11 S₁.gap1.1 S₁.gap1.2 S₁.hgap1_ok.1 S₁.hgap1_ok.2.2
      fun k hk => hinterval_sub k _ _
        (by dsimp [rawPts]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true])
        (by dsimp [rawPts]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true])
        (Finset.mem_filter.mp hk).2.1 (Finset.mem_filter.mp hk).2.2
    have hG12 : (∏ k ∈ G12, v k / u k) ≤ 18 := hgap_prod G12 S₁.gap2.1 S₁.gap2.2 S₁.hgap2_ok.1 S₁.hgap2_ok.2.2
      fun k hk => hinterval_sub k _ _
        (by dsimp [rawPts]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true])
        (by dsimp [rawPts]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true])
        (Finset.mem_filter.mp hk).2.1 (Finset.mem_filter.mp hk).2.2
    have hG21 : (∏ k ∈ G21, v k / u k) ≤ 18 := hgap_prod G21 S₂.gap1.1 S₂.gap1.2 S₂.hgap1_ok.1 S₂.hgap1_ok.2.2
      fun k hk => hinterval_sub k _ _
        (by dsimp [rawPts]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true])
        (by dsimp [rawPts]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true])
        (Finset.mem_filter.mp hk).2.1 (Finset.mem_filter.mp hk).2.2
    have hG22 : (∏ k ∈ G22, v k / u k) ≤ 18 := hgap_prod G22 S₂.gap2.1 S₂.gap2.2 S₂.hgap2_ok.1 S₂.hgap2_ok.2.2
      fun k hk => hinterval_sub k _ _
        (by dsimp [rawPts]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true])
        (by dsimp [rawPts]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true])
        (Finset.mem_filter.mp hk).2.1 (Finset.mem_filter.mp hk).2.2
    have hp1 := hsub_prod (G11 ∪ G12 ∪ G21) G22
    have hp2 := hsub_prod (G11 ∪ G12) G21
    have hp3 := hsub_prod G11 G12
    calc (∏ k ∈ Gap, v k / u k)
        ≤ (∏ k ∈ G11 ∪ G12 ∪ G21, v k / u k) * (∏ k ∈ G22, v k / u k) := hp1
      _ ≤ ((∏ k ∈ G11 ∪ G12, v k / u k) * (∏ k ∈ G21, v k / u k)) * 18 :=
          mul_le_mul hp2 hG22 (hnn _) (mul_nonneg (hnn _) (hnn _))
      _ ≤ (((∏ k ∈ G11, v k / u k) * (∏ k ∈ G12, v k / u k)) * 18) * 18 :=
          mul_le_mul_of_nonneg_right (mul_le_mul hp3 hG21 (hnn _) (mul_nonneg (hnn _) (hnn _))) (by norm_num)
      _ ≤ ((18 * 18) * 18) * 18 := by
          have := mul_le_mul hG11 hG12 (hnn _) (by norm_num); nlinarith
      _ = (18 : ℝ) ^ 4 := by norm_num
  -- So `R_end / (18^4 * r₀) ≤ ∏_{k ∈ Act} (v k / u k)`!
  have hAct_prod_ge : R_end / ((18 : ℝ) ^ 4 * r₀) ≤ ∏ k ∈ Act, v k / u k := by
    have hsplit : (∏ k ∈ Act, v k / u k) * (∏ k ∈ Gap, v k / u k) = R_end / r₀ := by
      rw [← Finset.prod_union disjoint_sdiff_self_left, Finset.sdiff_union_of_subset (Finset.subset_univ Gap), hprod_all]
    have hGap_pos : 0 < ∏ k ∈ Gap, v k / u k := Finset.prod_pos fun k _ => div_pos (hv_pos k) (hu_pos k)
    rw [div_le_iff₀ (by positivity)]
    have h1 : R_end / r₀ ≤ (∏ k ∈ Act, v k / u k) * (18 : ℝ) ^ 4 := by
      rw [← hsplit]; exact mul_le_mul_of_nonneg_left hGap_prod_le (Finset.prod_nonneg fun k _ => (div_pos (hv_pos k) (hu_pos k)).le)
    have h2 := (div_le_iff₀ hr₀).mp h1
    nlinarith
  -- For EVERY `k ∈ Act`, `mid k` is covered by an active phase `c₁ k : Fin 3` of `S₁` AND `c₂ k : Fin 3` of `S₂`!
  have hAct_cov : ∀ k ∈ Act,
      (∃ j₁ : Fin 3, S₁.active j₁ = true ∧ S₁.a j₁ ≤ u k ∧ v k ≤ S₁.b j₁) ∧
      (∃ j₂ : Fin 3, S₂.active j₂ = true ∧ S₂.a j₂ ≤ u k ∧ v k ≤ S₂.b j₂) := by
    intro k hk
    have hnotGap : k ∉ Gap := (Finset.mem_sdiff.mp hk).2
    have hmid_in : mid k ∈ Set.Ioo r₀ R_end :=
      ⟨lt_of_le_of_lt (hraw_sub _ ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _))).1 (hmid_mem k).1,
       lt_of_lt_of_le (hmid_mem k).2 (hraw_sub _ ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _))).2⟩
    constructor
    · rcases S₁.hcover (mid k) hmid_in with h1 | h2 | ⟨j₁, hj₁a, hj₁m⟩
      · exfalso; apply hnotGap
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h1⟩)))
      · exfalso; apply hnotGap
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h2⟩)))
      · have hpa : clip (S₁.a j₁) ∈ rawPts := by
          fin_cases j₁ <;> dsimp [rawPts] <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
        have hpb : clip (S₁.b j₁) ∈ rawPts := by
          fin_cases j₁ <;> dsimp [rawPts] <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
        obtain ⟨hlo, hhi⟩ := hinterval_sub k _ _ hpa hpb hj₁m.1.le hj₁m.2.le
        exact ⟨j₁, hj₁a, hlo, hhi⟩
    · rcases S₂.hcover (mid k) hmid_in with h1 | h2 | ⟨j₂, hj₂a, hj₂m⟩
      · exfalso; apply hnotGap
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h1⟩))
      · exfalso; apply hnotGap
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h2⟩)
      · have hpa : clip (S₂.a j₂) ∈ rawPts := by
          fin_cases j₂ <;> dsimp [rawPts] <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
        have hpb : clip (S₂.b j₂) ∈ rawPts := by
          fin_cases j₂ <;> dsimp [rawPts] <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
        obtain ⟨hlo, hhi⟩ := hinterval_sub k _ _ hpa hpb hj₂m.1.le hj₂m.2.le
        exact ⟨j₂, hj₂a, hlo, hhi⟩
  -- Pick `c₁ k, c₂ k : Fin 3` for each `k ∈ Act` and apply `lemma_4_1_b_multiphase_growth` (`k = 3`)!
  let c₁ : Fin m → Fin 3 := fun k => if hk : k ∈ Act then (hAct_cov k hk).1.choose else 0
  let c₂ : Fin m → Fin 3 := fun k => if hk : k ∈ Act then (hAct_cov k hk).2.choose else 0
  have hstep_k : ∀ k ∈ Act,
      (v k / u k) ^ 9 ≤
        (dirichletEnergy P_ph 0 (v k) / dirichletEnergy P_ph 0 (u k)) *
        (dirichletEnergy (S₁.W (c₁ k)) 0 (v k) / dirichletEnergy (S₁.W (c₁ k)) 0 (u k)) *
        (dirichletEnergy (S₂.W (c₂ k)) 0 (v k) / dirichletEnergy (S₂.W (c₂ k)) 0 (u k)) := by
    intro k hk
    have hc1 : S₁.active (c₁ k) = true ∧ S₁.a (c₁ k) ≤ u k ∧ v k ≤ S₁.b (c₁ k) := by
      dsimp [c₁]; rw [dif_pos hk]; exact (hAct_cov k hk).1.choose_spec
    have hc2 : S₂.active (c₂ k) = true ∧ S₂.a (c₂ k) ≤ u k ∧ v k ≤ S₂.b (c₂ k) := by
      dsimp [c₂]; rw [dif_pos hk]; exact (hAct_cov k hk).2.choose_spec
    let Rk : ℝ := min (2 * R_end) (min (S₁.Rad (c₁ k)) (S₂.Rad (c₂ k)))
    have hvk_Rk : v k < Rk := by
      dsimp [Rk]
      have hv_R : v k ≤ R_end := (hraw_sub _ ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _))).2
      exact lt_min (by linarith) (lt_min (lt_of_le_of_lt hc1.2.2 (S₁.hrad _ hc1.1))
        (lt_of_le_of_lt hc2.2.2 (S₂.hrad _ hc2.1)))
    let w3 : Fin 3 → ℂ → ℝ := fun i =>
      if i = 0 then P_ph else if i = 1 then S₁.W (c₁ k) else S₂.W (c₂ k)
    have hw3 : ∀ i : Fin 3, IsSubharmonicPhase (w3 i) 0 Rk := fun i => by
      fin_cases i
      · exact hP.mono_radius (min_le_left _ _)
      · exact (S₁.hphase _ hc1.1).mono_radius ((min_le_right _ _).trans (min_le_left _ _))
      · exact (S₂.hphase _ hc2.1).mono_radius ((min_le_right _ _).trans (min_le_right _ _))
    have hdisj3 : ∀ i j : Fin 3, i ≠ j → ∀ z ∈ Metric.ball (0 : ℂ) Rk, w3 i z * w3 j z = 0 := by
      intro i j hij z hz
      have hz1 : z ∈ Metric.ball (0 : ℂ) (S₁.Rad (c₁ k)) :=
        Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hz
      have hz2 : z ∈ Metric.ball (0 : ℂ) (S₂.Rad (c₂ k)) :=
        Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hz
      have hz12 : z ∈ Metric.ball (0 : ℂ) (min (S₁.Rad (c₁ k)) (S₂.Rad (c₂ k))) :=
        Metric.ball_subset_ball (min_le_right _ _) hz
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · dsimp [w3]; exact hdisj_P1 _ hc1.1 z hz1
      · dsimp [w3]; exact hdisj_P2 _ hc2.1 z hz2
      · dsimp [w3]; rw [mul_comm]; exact hdisj_P1 _ hc1.1 z hz1
      · exact absurd rfl hij
      · dsimp [w3]; exact hdisj_12 _ _ hc1.1 hc2.1 z hz12
      · dsimp [w3]; rw [mul_comm]; exact hdisj_P2 _ hc2.1 z hz2
      · dsimp [w3]; rw [mul_comm]; exact hdisj_12 _ _ hc1.1 hc2.1 z hz12
      · exact absurd rfl hij
    have hIpos3 : ∀ i : Fin 3, 0 < dirichletEnergy (w3 i) 0 (u k) := fun i => by
      fin_cases i
      · dsimp [w3]
        have hu_r0 : r₀ ≤ u k := (hraw_sub _ ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _))).1
        have hu_lt : u k < 2 * R_end := lt_of_lt_of_le (lt_of_lt_of_le (huv_lt k) (hraw_sub _ ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _))).2) (by linarith)
        exact lt_of_lt_of_le hcP (hP_lo.trans (hP.dirichletEnergy_mono hr₀ hu_r0 hu_lt))
      · dsimp [w3]
        have h1 := S₁.hE_lo (c₁ k) hc1.1
        have ha_pos : 0 < S₁.a (c₁ k) := lt_of_lt_of_le hr₀ (S₁.horder _ hc1.1).1
        have hu_lt : u k < S₁.Rad (c₁ k) := lt_trans (huv_lt k) (lt_of_le_of_lt hc1.2.2 (S₁.hrad _ hc1.1))
        exact lt_of_lt_of_le hcmin (h1.trans ((S₁.hphase _ hc1.1).dirichletEnergy_mono ha_pos hc1.2.1 hu_lt))
      · dsimp [w3]
        have h1 := S₂.hE_lo (c₂ k) hc2.1
        have ha_pos : 0 < S₂.a (c₂ k) := lt_of_lt_of_le hr₀ (S₂.horder _ hc2.1).1
        have hu_lt : u k < S₂.Rad (c₂ k) := lt_trans (huv_lt k) (lt_of_le_of_lt hc2.2.2 (S₂.hrad _ hc2.1))
        exact lt_of_lt_of_le hcmin (h1.trans ((S₂.hphase _ hc2.1).dirichletEnergy_mono ha_pos hc2.2.1 hu_lt))
    have hmg := lemma_4_1_b_multiphase_growth (k := 3) (by norm_num) hw3 hdisj3 (hu_pos k) (huv_lt k).le hvk_Rk hIpos3
    simp only [Fin.prod_univ_three, w3] at hmg
    norm_num at hmg
    linarith
  -- Monotone energy telescoping helper over any subset `T ⊆ Fin m` for a single phase `w` on `[a₀, b₀]`!
  have hmono_tele : ∀ (T : Finset (Fin m)) (w : ℂ → ℝ) (Rad a₀ b₀ cL cH : ℝ),
      IsSubharmonicPhase w 0 Rad → 0 < a₀ → b₀ < Rad → 0 < cL →
      cL ≤ dirichletEnergy w 0 a₀ → dirichletEnergy w 0 b₀ ≤ cH →
      (∀ k ∈ T, a₀ ≤ u k ∧ v k ≤ b₀) →
      (∏ k ∈ T, dirichletEnergy w 0 (v k) / dirichletEnergy w 0 (u k)) ≤ max 1 (cH / cL) := by
    intro T w Rad a₀ b₀ cL cH hw ha₀ hb₀ hcL hlo hhi hsub
    have hind : ∀ (n : ℕ) (S : Finset (Fin m)), (∀ k ∈ S, k.1 < n) → (∀ k ∈ S, a₀ ≤ u k ∧ v k ≤ b₀) →
        (∏ k ∈ S, dirichletEnergy w 0 (v k) / dirichletEnergy w 0 (u k)) ≤
          if hne : S.Nonempty then dirichletEnergy w 0 (v (S.max' hne)) / cL else 1 := by
      intro n; induction n with
      | zero =>
        intro S hlt _
        have hS0 : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun k hk => Nat.not_lt_zero k.1 (hlt k hk)
        simp [hS0]
      | succ n' ih =>
        intro S hlt hSsub
        by_cases hne : S.Nonempty
        · set kM := S.max' hne
          have hkM_mem : kM ∈ S := Finset.max'_mem S hne
          rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp (hlt kM hkM_mem)) with hEq | hLt
          · let S' := S.erase kM
            have hS'_lt : ∀ k ∈ S', k.1 < n' := fun k hk => by
              have hle : k ≤ kM := Finset.le_max' S k (Finset.mem_of_mem_erase hk)
              have hne' : k ≠ kM := Finset.ne_of_mem_erase hk
              have : k.1 < kM.1 := lt_of_le_of_ne hle (fun h => hne' (Fin.ext h))
              omega
            have hih := ih S' hS'_lt (fun k hk => hSsub k (Finset.mem_of_mem_erase hk))
            rw [← Finset.mul_prod_erase S _ hkM_mem, dif_pos hne]
            have huM_pos : 0 < dirichletEnergy w 0 (u kM) :=
              lt_of_lt_of_le hcL (hlo.trans (hw.dirichletEnergy_mono ha₀ (hSsub kM hkM_mem).1 (lt_trans (huv_lt kM) ((hSsub kM hkM_mem).2.trans_lt hb₀))))
            have hvM_nn : 0 ≤ dirichletEnergy w 0 (v kM) := hw.dirichletEnergy_nonneg (hv_pos kM).le
            by_cases hS'ne : S'.Nonempty
            · rw [dif_pos hS'ne] at hih
              have hk'lt : (S'.max' hS'ne).1 < kM.1 := by
                have := hS'_lt _ (Finset.max'_mem S' hS'ne); omega
              have hv_le_u : v (S'.max' hS'ne) ≤ u kM := by
                have hle_idx : (S'.max' hS'ne).1 + 1 ≤ kM.1 := hk'lt
                rcases eq_or_lt_of_le hle_idx with h1 | h1
                · have hfin : (⟨(S'.max' hS'ne).1 + 1, by omega⟩ : Fin (m + 1)) = ⟨kM.1, by omega⟩ := Fin.ext h1
                  exact (congrArg x hfin).le
                · exact (hx_strict (show (⟨(S'.max' hS'ne).1 + 1, by omega⟩ : Fin (m + 1)) < ⟨kM.1, by omega⟩ from h1)).le
              have hIv_le_Iu : dirichletEnergy w 0 (v (S'.max' hS'ne)) ≤ dirichletEnergy w 0 (u kM) :=
                hw.dirichletEnergy_mono (hv_pos _) hv_le_u (lt_trans (huv_lt kM) ((hSsub kM hkM_mem).2.trans_lt hb₀))
              have h1 : (dirichletEnergy w 0 (v kM) / dirichletEnergy w 0 (u kM)) *
                  (dirichletEnergy w 0 (v (S'.max' hS'ne)) / cL) ≤ dirichletEnergy w 0 (v kM) / cL := by
                have hmul := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hIv_le_Iu hcL.le) (div_nonneg hvM_nn huM_pos.le)
                have hsimp : (dirichletEnergy w 0 (v kM) / dirichletEnergy w 0 (u kM)) *
                    (dirichletEnergy w 0 (u kM) / cL) = dirichletEnergy w 0 (v kM) / cL := by
                  field_simp [huM_pos.ne', hcL.ne']
                linarith
              exact (mul_le_mul_of_nonneg_left hih (div_nonneg hvM_nn huM_pos.le)).trans h1
            · rw [dif_neg hS'ne] at hih
              have hIu_ge : cL ≤ dirichletEnergy w 0 (u kM) :=
                hlo.trans (hw.dirichletEnergy_mono ha₀ (hSsub kM hkM_mem).1 (lt_trans (huv_lt kM) ((hSsub kM hkM_mem).2.trans_lt hb₀)))
              calc (dirichletEnergy w 0 (v kM) / dirichletEnergy w 0 (u kM)) *
                    (∏ k ∈ S', dirichletEnergy w 0 (v k) / dirichletEnergy w 0 (u k))
                  ≤ (dirichletEnergy w 0 (v kM) / dirichletEnergy w 0 (u kM)) * 1 :=
                    mul_le_mul_of_nonneg_left hih (div_nonneg hvM_nn huM_pos.le)
                _ = dirichletEnergy w 0 (v kM) / dirichletEnergy w 0 (u kM) := mul_one _
                _ ≤ dirichletEnergy w 0 (v kM) / cL := div_le_div_of_nonneg_left hvM_nn hcL hIu_ge
          · exact ih S (fun k hk => lt_of_le_of_lt (Finset.le_max' S k hk) hLt) hSsub
        · simp [Finset.not_nonempty_iff_eq_empty.mp hne]
    have h1 := hind m T (fun k _ => k.2) hsub
    by_cases hne : T.Nonempty
    · rw [dif_pos hne] at h1
      have hIv_le : dirichletEnergy w 0 (v (T.max' hne)) ≤ cH :=
        (hw.dirichletEnergy_mono (hv_pos _) (hsub _ (Finset.max'_mem T hne)).2 hb₀).trans hhi
      exact h1.trans ((div_le_div_of_nonneg_right hIv_le hcL.le).trans (le_max_right _ _))
    · rw [dif_neg hne] at h1; exact h1.trans (le_max_left _ _)
  have hprod_le_nonneg : ∀ {ι : Type} (s : Finset ι) (f g : ι → ℝ),
      (∀ i ∈ s, 0 ≤ f i) → (∀ i ∈ s, f i ≤ g i) → ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
    intro ι s f g hf hfg
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))
  -- Multiply `hstep_k` over `k ∈ Act` and apply `hmono_tele` to `P`, each `S₁.W j`, and each `S₂.W j`!
  have hprod_Act : (∏ k ∈ Act, v k / u k) ^ 9 ≤
      (∏ k ∈ Act, dirichletEnergy P_ph 0 (v k) / dirichletEnergy P_ph 0 (u k)) *
      (∏ k ∈ Act, dirichletEnergy (S₁.W (c₁ k)) 0 (v k) / dirichletEnergy (S₁.W (c₁ k)) 0 (u k)) *
      (∏ k ∈ Act, dirichletEnergy (S₂.W (c₂ k)) 0 (v k) / dirichletEnergy (S₂.W (c₂ k)) 0 (u k)) := by
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact hprod_le_nonneg Act _ _ (fun k _ => pow_nonneg (div_pos (hv_pos k) (hu_pos k)).le 9) hstep_k
  -- Bound the `P_ph` product by `E_P / c_P` (note `c_P ≤ E_P` since `r₀ < R_end`)!
  have hcP_le_EP : c_P ≤ E_P := (hP_lo.trans (hP.dirichletEnergy_mono hr₀ hR_gt.le (by linarith))).trans hP_hi
  have hP_prod : (∏ k ∈ Act, dirichletEnergy P_ph 0 (v k) / dirichletEnergy P_ph 0 (u k)) ≤ E_P / c_P := by
    have h1 := hmono_tele Act P_ph (2 * R_end) r₀ R_end c_P E_P hP hr₀ (by linarith) hcP hP_lo hP_hi
      (fun k _ => ⟨(hraw_sub _ ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _))).1,
        (hraw_sub _ ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _))).2⟩)
    rwa [max_eq_right ((one_le_div hcP).mpr hcP_le_EP)] at h1
  -- Partition `Act` by `c₁ : Fin m → Fin 3` for side 1 and by `c₂` for side 2!
  have hS1_prod : (∏ k ∈ Act, dirichletEnergy (S₁.W (c₁ k)) 0 (v k) / dirichletEnergy (S₁.W (c₁ k)) 0 (u k)) ≤
      ∏ j : Fin 3, max 1 (S₁.E j / c_min) := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := c₁) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine hprod_le_nonneg Finset.univ _ _
      (fun j _ => Finset.prod_nonneg fun k hk => by
        have hkA : k ∈ Act := (Finset.mem_filter.mp hk).1
        exact div_nonneg
          ((S₁.hphase _ (by dsimp [c₁]; rw [dif_pos hkA]; exact (hAct_cov k hkA).1.choose_spec.1)).dirichletEnergy_nonneg (hv_pos k).le)
          ((S₁.hphase _ (by dsimp [c₁]; rw [dif_pos hkA]; exact (hAct_cov k hkA).1.choose_spec.1)).dirichletEnergy_nonneg (hu_pos k).le))
      fun j _ => ?_
    by_cases hne : (Act.filter fun k => c₁ k = j).Nonempty
    · obtain ⟨k₀, hk₀⟩ := hne
      have hk₀A : k₀ ∈ Act := (Finset.mem_filter.mp hk₀).1
      have hc1_eq : c₁ k₀ = j := (Finset.mem_filter.mp hk₀).2
      have hj_act : S₁.active j = true := by
        rw [← hc1_eq]; dsimp [c₁]; rw [dif_pos hk₀A]; exact (hAct_cov k₀ hk₀A).1.choose_spec.1
      have hcongr : (∏ k ∈ Act.filter fun k => c₁ k = j,
          dirichletEnergy (S₁.W (c₁ k)) 0 (v k) / dirichletEnergy (S₁.W (c₁ k)) 0 (u k)) =
          ∏ k ∈ Act.filter fun k => c₁ k = j,
          dirichletEnergy (S₁.W j) 0 (v k) / dirichletEnergy (S₁.W j) 0 (u k) :=
        Finset.prod_congr rfl fun k hk => by rw [(Finset.mem_filter.mp hk).2]
      rw [hcongr]
      exact hmono_tele _ (S₁.W j) (S₁.Rad j) (S₁.a j) (S₁.b j) c_min (S₁.E j)
        (S₁.hphase j hj_act) (lt_of_lt_of_le hr₀ (S₁.horder j hj_act).1) (S₁.hrad j hj_act)
        hcmin (S₁.hE_lo j hj_act) (S₁.hE_hi j hj_act) (fun k hk => by
          have hkA := (Finset.mem_filter.mp hk).1
          have hkj := (Finset.mem_filter.mp hk).2
          rw [← hkj]; dsimp [c₁]; rw [dif_pos hkA]; exact (hAct_cov k hkA).1.choose_spec.2)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.prod_empty]; exact le_max_left _ _
  have hS2_prod : (∏ k ∈ Act, dirichletEnergy (S₂.W (c₂ k)) 0 (v k) / dirichletEnergy (S₂.W (c₂ k)) 0 (u k)) ≤
      ∏ j : Fin 3, max 1 (S₂.E j / c_min) := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := c₂) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine hprod_le_nonneg Finset.univ _ _
      (fun j _ => Finset.prod_nonneg fun k hk => by
        have hkA : k ∈ Act := (Finset.mem_filter.mp hk).1
        exact div_nonneg
          ((S₂.hphase _ (by dsimp [c₂]; rw [dif_pos hkA]; exact (hAct_cov k hkA).2.choose_spec.1)).dirichletEnergy_nonneg (hv_pos k).le)
          ((S₂.hphase _ (by dsimp [c₂]; rw [dif_pos hkA]; exact (hAct_cov k hkA).2.choose_spec.1)).dirichletEnergy_nonneg (hu_pos k).le))
      fun j _ => ?_
    by_cases hne : (Act.filter fun k => c₂ k = j).Nonempty
    · obtain ⟨k₀, hk₀⟩ := hne
      have hk₀A : k₀ ∈ Act := (Finset.mem_filter.mp hk₀).1
      have hc2_eq : c₂ k₀ = j := (Finset.mem_filter.mp hk₀).2
      have hj_act : S₂.active j = true := by
        rw [← hc2_eq]; dsimp [c₂]; rw [dif_pos hk₀A]; exact (hAct_cov k₀ hk₀A).2.choose_spec.1
      have hcongr : (∏ k ∈ Act.filter fun k => c₂ k = j,
          dirichletEnergy (S₂.W (c₂ k)) 0 (v k) / dirichletEnergy (S₂.W (c₂ k)) 0 (u k)) =
          ∏ k ∈ Act.filter fun k => c₂ k = j,
          dirichletEnergy (S₂.W j) 0 (v k) / dirichletEnergy (S₂.W j) 0 (u k) :=
        Finset.prod_congr rfl fun k hk => by rw [(Finset.mem_filter.mp hk).2]
      rw [hcongr]
      exact hmono_tele _ (S₂.W j) (S₂.Rad j) (S₂.a j) (S₂.b j) c_min (S₂.E j)
        (S₂.hphase j hj_act) (lt_of_lt_of_le hr₀ (S₂.horder j hj_act).1) (S₂.hrad j hj_act)
        hcmin (S₂.hE_lo j hj_act) (S₂.hE_hi j hj_act) (fun k hk => by
          have hkA := (Finset.mem_filter.mp hk).1
          have hkj := (Finset.mem_filter.mp hk).2
          rw [← hkj]; dsimp [c₂]; rw [dif_pos hkA]; exact (hAct_cov k hkA).2.choose_spec.2)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.prod_empty]; exact le_max_left _ _
  have h1 : (R_end / ((18 : ℝ) ^ 4 * r₀)) ^ 9 ≤ (∏ k ∈ Act, v k / u k) ^ 9 :=
    pow_le_pow_left₀ (div_pos (lt_trans hr₀ hR_gt) (by positivity)).le hAct_prod_ge 9
  have hnn1 : 0 ≤ ∏ k ∈ Act, dirichletEnergy P_ph 0 (v k) / dirichletEnergy P_ph 0 (u k) :=
    Finset.prod_nonneg fun k _ => div_nonneg (hP.dirichletEnergy_nonneg (hv_pos k).le) (hP.dirichletEnergy_nonneg (hu_pos k).le)
  have hnn2 : 0 ≤ ∏ k ∈ Act, dirichletEnergy (S₁.W (c₁ k)) 0 (v k) / dirichletEnergy (S₁.W (c₁ k)) 0 (u k) :=
    Finset.prod_nonneg fun k hk => div_nonneg
      ((S₁.hphase _ (by dsimp [c₁]; rw [dif_pos hk]; exact (hAct_cov k hk).1.choose_spec.1)).dirichletEnergy_nonneg (hv_pos k).le)
      ((S₁.hphase _ (by dsimp [c₁]; rw [dif_pos hk]; exact (hAct_cov k hk).1.choose_spec.1)).dirichletEnergy_nonneg (hu_pos k).le)
  have hnn3 : 0 ≤ ∏ k ∈ Act, dirichletEnergy (S₂.W (c₂ k)) 0 (v k) / dirichletEnergy (S₂.W (c₂ k)) 0 (u k) :=
    Finset.prod_nonneg fun k hk => div_nonneg
      ((S₂.hphase _ (by dsimp [c₂]; rw [dif_pos hk]; exact (hAct_cov k hk).2.choose_spec.1)).dirichletEnergy_nonneg (hv_pos k).le)
      ((S₂.hphase _ (by dsimp [c₂]; rw [dif_pos hk]; exact (hAct_cov k hk).2.choose_spec.1)).dirichletEnergy_nonneg (hu_pos k).le)
  calc (R_end / ((18 : ℝ) ^ 4 * r₀)) ^ 9
      ≤ (∏ k ∈ Act, v k / u k) ^ 9 := h1
    _ ≤ (∏ k ∈ Act, dirichletEnergy P_ph 0 (v k) / dirichletEnergy P_ph 0 (u k)) *
        (∏ k ∈ Act, dirichletEnergy (S₁.W (c₁ k)) 0 (v k) / dirichletEnergy (S₁.W (c₁ k)) 0 (u k)) *
        (∏ k ∈ Act, dirichletEnergy (S₂.W (c₂ k)) 0 (v k) / dirichletEnergy (S₂.W (c₂ k)) 0 (u k)) := hprod_Act
    _ ≤ (E_P / c_P) * (∏ j : Fin 3, max 1 (S₁.E j / c_min)) * (∏ j : Fin 3, max 1 (S₂.E j / c_min)) :=
        mul_le_mul (mul_le_mul hP_prod hS1_prod hnn2 (by positivity)) hS2_prod hnn3
          (mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => le_trans zero_le_one (le_max_left _ _)))

/-! ### Part 2: Proposition 4.3 (`prop:coalescence`) — Three-Phase Coalescence & `|S| = 1` -/

/-- Helper: `discAvgSq` of any `IsSubharmonicPhase` bounded pointwise by `M` on `ball 0 (2 r)` is `≤ M²`. -/
private lemma discAvgSq_le_sq_of_bound {w : ℂ → ℝ} {z₀ : ℂ} {R r M : ℝ}
    (hw : IsSubharmonicPhase w z₀ R) (hr0 : 0 < r) (hrR : r < R) (hM : 0 ≤ M)
    (hbd : ∀ z ∈ Metric.ball z₀ r, w z ≤ M) :
    discAvgSq w z₀ r ≤ M ^ 2 := by
  have h2pi_nn : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hcm : ∀ ρ ∈ Set.Icc (0 : ℝ) r, circleMeanSq w z₀ ρ ≤ 2 * Real.pi * M ^ 2 := by
    intro ρ hρ
    unfold circleMeanSq
    by_cases hρr : ρ < r
    · have hmaps : MapsTo (fun θ : ℝ => z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
          (Set.Icc 0 (2 * Real.pi)) (Metric.ball z₀ r) := fun θ _ => by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hρ.1, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hρr
      have hint : IntervalIntegrable (fun θ => w (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 2)
          volume 0 (2 * Real.pi) :=
        ((hw.continuousOn.comp (by fun_prop) (hmaps.mono_right (Metric.ball_subset_ball hrR.le))).pow 2).intervalIntegrable_of_Icc h2pi_nn
      have hmono := intervalIntegral.integral_mono_on h2pi_nn hint (intervalIntegrable_const (μ := volume)) (fun θ hθ =>
        pow_le_pow_left₀ (hw.nonneg _ (Metric.ball_subset_ball hrR.le (hmaps hθ))) (hbd _ (hmaps hθ)) 2)
      simpa [intervalIntegral.integral_const, smul_eq_mul] using hmono
    · have hρeq : ρ = r := le_antisymm hρ.2 (not_lt.mp hρr)
      subst ρ
      -- Continuity from the inside: every `z ∈ closedBall z₀ r ⊆ ball z₀ R` satisfies `w z ≤ M`!
      have hbd_cb : ∀ z ∈ Metric.closedBall z₀ r, w z ≤ M := fun z hz => by
        have hlim : Tendsto (fun t : ℝ => w (z₀ + (t : ℂ) * (z - z₀))) (𝓝[<] 1) (𝓝 (w z)) := by
          have hc : Continuous (fun t : ℝ => z₀ + (t : ℂ) * (z - z₀)) := by fun_prop
          have ht1 : Tendsto (fun t : ℝ => z₀ + (t : ℂ) * (z - z₀)) (𝓝[<] (1 : ℝ)) (𝓝 (z₀ + ((1 : ℝ) : ℂ) * (z - z₀))) :=
            (hc.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
          have h1 : z₀ + ((1 : ℝ) : ℂ) * (z - z₀) = z := by simp
          rw [h1] at ht1
          exact (hw.continuousOn.continuousAt (isOpen_ball.mem_nhds (closedBall_subset_ball hrR hz))).tendsto.comp ht1
        exact le_of_tendsto hlim (Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun t ht =>
          hbd _ (by
            rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg ht.1.le]
            have hz_le : ‖z - z₀‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hz
            calc t * ‖z - z₀‖ ≤ t * r := mul_le_mul_of_nonneg_left hz_le ht.1.le
              _ < 1 * r := mul_lt_mul_of_pos_right ht.2 hr0
              _ = r := one_mul r))
      have hmaps : MapsTo (fun θ : ℝ => z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
          (Set.Icc 0 (2 * Real.pi)) (Metric.closedBall z₀ r) := fun θ _ => by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hr0.le, Complex.norm_exp_ofReal_mul_I, mul_one]
      have hint : IntervalIntegrable (fun θ => w (z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 2)
          volume 0 (2 * Real.pi) :=
        ((hw.continuousOn.comp (by fun_prop) (hmaps.mono_right (closedBall_subset_ball hrR))).pow 2).intervalIntegrable_of_Icc h2pi_nn
      have hmono := intervalIntegral.integral_mono_on h2pi_nn hint (intervalIntegrable_const (μ := volume)) (fun θ hθ =>
        pow_le_pow_left₀ (hw.nonneg _ (closedBall_subset_ball hrR (hmaps hθ))) (hbd_cb _ (hmaps hθ)) 2)
      simpa [intervalIntegral.integral_const, smul_eq_mul] using hmono
  have hint_ρ : IntervalIntegrable (fun ρ => ρ * circleMeanSq w z₀ ρ) volume 0 r := by
    have hmaps : MapsTo (fun p : ℝ × ℝ => z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))
        (Set.Icc 0 r ×ˢ Set.Icc 0 (2 * Real.pi)) (Metric.ball z₀ R) := by
      rintro ⟨ρ, θ⟩ ⟨⟨h1, h2⟩, _⟩
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg h1, Complex.norm_exp_ofReal_mul_I, mul_one]; exact lt_of_le_of_lt h2 hrR
    have hint_p : Integrable (fun p : ℝ × ℝ =>
        p.1 * w (z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) ^ 2)
        ((volume.restrict (Set.Ioc 0 r)).prod (volume.restrict (Set.Ioc 0 (2 * Real.pi)))) := by
      rw [Measure.prod_restrict]
      exact ((continuous_fst.continuousOn.mul ((hw.continuousOn.comp (by fun_prop) hmaps).pow 2)).integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr0.le]
    refine IntegrableOn.congr_fun hint_p.integral_prod_left (fun ρ _ => ?_) measurableSet_Ioc
    unfold circleMeanSq; rw [intervalIntegral.integral_of_le h2pi_nn, ← MeasureTheory.integral_const_mul]
  have hmono := intervalIntegral.integral_mono_on hr0.le hint_ρ
    ((continuous_id.intervalIntegrable 0 r).mul_const (2 * Real.pi * M ^ 2))
    (fun ρ hρ => mul_le_mul_of_nonneg_left (hcm ρ hρ) hρ.1)
  rw [intervalIntegral.integral_mul_const] at hmono
  have hint_id : (∫ ρ in (0 : ℝ)..r, ρ) = r ^ 2 / 2 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s : ℝ => s ^ 2 / 2) (f' := fun s => s)
      (fun s _ => by have h := (hasDerivAt_pow 2 s).div_const 2; convert h using 1; ring)
      (continuous_id.intervalIntegrable 0 r)
    rw [hftc]; ring
  dsimp only [id] at hmono
  rw [hint_id] at hmono
  unfold discAvgSq
  rw [← div_eq_inv_mul, div_le_iff₀ (by positivity : 0 < Real.pi * r ^ 2)]
  nlinarith [Real.pi_pos]

/-- Helper: `discAvgSq w 0 r` equals `(π r²)⁻¹ ∫_{ball 0 r} (w z)² dA` via polar coordinates. -/
private lemma discAvgSq_eq_setIntegral {w : ℂ → ℝ} {R r : ℝ}
    (hw : IsSubharmonicPhase w 0 R) (hr0 : 0 < r) (hrR : r < R) :
    discAvgSq w 0 r = (Real.pi * r ^ 2)⁻¹ * ∫ z in Metric.ball (0 : ℂ) r, (w z) ^ 2 := by
  unfold discAvgSq
  congr 1
  have hcont : ContinuousOn (fun z => (w z) ^ 2) (Metric.closedBall 0 r) :=
    (hw.continuousOn.mono (closedBall_subset_ball hrR)).pow 2
  have hpol := integral_ball_eq_polar (0 : ℂ) hr0 hcont
  simpa [circleMeanSq, zero_add] using hpol.symm

set_option maxHeartbeats 1600000 in
/-- **Single-Side Switching Schedule Construction (Prop 4.3, lines 612–616):**
    Given uniform parameters and large enough `d` and `R`, constructs the `SideSchedule` for one
    branch `φ` (`v = w + t * e`, radial endpoint `z_i` with `8 R ≤ ‖z_i‖`) switching from `H` to
    optional `N^{int}` to `N^{fin}` on `[r₀, R / 16]`, with `E 0 ≤ C_H L^{12}`, `E 1 ≤ C_I L^2`,
    `E 2 ≤ C_F d R`! -/
lemma coalescence_build_side_schedule
    {d : ℕ} (hd : 3 ≤ d) {P_poly : ℂ[X]} (hP : IsNormalized d P_poly)
    {w v e z_i : ℂ} {t R T a m r₀ E_fin : ℝ}
    (ht : 0 < t) (hR : 1 ≤ R) (hT : 0 < T) (ha : 0 < a) (hm : 0 < m)
    (hr₀ : 0 < r₀) (hr₀_le : 16 * r₀ < R)
    (he : ‖e‖ = 1) (hv : v = w + (t : ℂ) * e)
    {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1)) (hinj : InjOn φ (Metric.ball 0 1))
    (hinv : ∀ ξ ∈ Metric.ball (0 : ℂ) 1, P_poly.eval (φ ξ) = w + (t : ℂ) * ξ)
    (hend : Tendsto (fun s : ℝ => φ ((s : ℂ) * e)) (𝓝[<] 1) (𝓝 z_i))
    (hzi_far : 8 * R ≤ ‖z_i‖)
    (hcrit_sep : ∀ c ∈ Metric.ball (0 : ℂ) (2 * R), P_poly.derivative.eval c = 0 →
      (5 * Real.sqrt 2 * Real.log 32 + 1) * m < ‖P_poly.eval c - v‖)
    {P_ph : ℂ → ℝ} (hP_ph : IsSubharmonicPhase P_ph 0 (2 * R))
    (hP_pos0 : 0 < P_ph 0)
    (hH_disj_P : ∀ z ∈ Metric.ball (0 : ℂ) (2 * R), P_ph z * coalescenceH P_poly w e t T φ z = 0)
    (hN_disj_P : ∀ h' M', 0 < h' → h' ≤ m / (2 * R) → 0 < M' → M' ≤ m →
      ∀ z ∈ Metric.ball (0 : ℂ) (2 * R), ‖z‖ * h' ≤ M' → P_ph z * switchingPhaseN P_poly v h' M' z = 0)
    (hNint_disj_P : ∀ S₁ : ℝ, r₀ ≤ S₁ → S₁ ≤ R →
      ∀ z ∈ Metric.ball (0 : ℂ) S₁, P_ph z * switchingPhaseN P_poly v ((m / 100) / S₁) (m / 100) z = 0)
    (hH_lo : (1 / (8 * Real.pi)) * (Real.log 2 / 2) ^ 2 ≤ dirichletEnergy (coalescenceH P_poly w e t T φ) 0 r₀)
    (hNfin_hi : dirichletEnergy (switchingPhaseN P_poly v (m / (2 * R)) m) 0 (R / 16) ≤ E_fin)
    (hEfin_pos : 0 < E_fin)
    -- Large-`d` threshold hypotheses (satisfied for all sufficiently large `d`, independent of `R`):
    (hL_large : 10 ≤ Real.log (d : ℝ))
    (ht_small : 4 * t ≤ (m / 100) * (Real.log (d : ℝ)) ^ 2)
    (hL4_big : 4 * ((48 * Real.pi / 7) * (2 * Real.log (d : ℝ)) ^ 2) * 72 ≤
      ((1 / (8 * Real.pi)) * (Real.log 2 / 2) ^ 2) * (Real.log (d : ℝ)) ^ 4)
    (hd2_big : (m / 100) / ((d : ℝ) ^ 2) ≤ (m / (4 * R)) * r₀)
    (hX_m0 : (5 * Real.sqrt 2 * Real.log 32 + 1) * (m / 100) + m / 4 ≤ m) :
    ∃ S : SideSchedule 0 r₀ (R / 16) ((1 / (8 * Real.pi)) * (Real.log 2 / 2) ^ 2),
      S.E 0 = max 1 ((48 * Real.pi / 7) * (Real.log (d : ℝ)) ^ 12) ∧
      S.E 1 = max 1 ((48 * Real.pi / 7) * (2 * Real.log (d : ℝ)) ^ 2) ∧
      S.E 2 = E_fin ∧
      (∀ z ∈ Metric.ball (0 : ℂ) (S.Rad 0), S.active 0 = true →
        S.W 0 z = coalescenceH P_poly w e t T φ z) ∧
      (∀ j, S.active j = true → ∀ z ∈ Metric.ball (0 : ℂ) (S.Rad j), P_ph z * S.W j z = 0) ∧
      (∀ j, S.active j = true → ∀ z ∈ Metric.ball (0 : ℂ) (S.Rad j), 0 < S.W j z →
        ‖P_poly.eval z - v‖ < max (2 * t / T) ((5 * Real.sqrt 2 * Real.log 32 + 1) * m)) := by
  set L : ℝ := Real.log (d : ℝ)
  set c_min : ℝ := (1 / (8 * Real.pi)) * (Real.log 2 / 2) ^ 2
  set H : ℂ → ℝ := coalescenceH P_poly w e t T φ
  set h₁ : ℝ := m / (2 * R)
  set Nfin : ℂ → ℝ := switchingPhaseN P_poly v h₁ m
  set m₀ : ℝ := m / 100
  have hR_pos : 0 < R := by linarith
  have hL_pos : 0 < L := by linarith
  have hcmin_pos : 0 < c_min := by
    dsimp [c_min]; have : 0 < Real.log 2 := Real.log_pos (by norm_num); positivity
  have hH_phase : IsSubharmonicPhase H 0 (2 * R) :=
    isSubharmonicPhase_coalescenceH ht hR_pos hT he hv hφ hinj hinv hend hzi_far
      (fun c hc hQc hPv => by
        have := hcrit_sep c hc hQc
        rw [hPv, sub_self, norm_zero] at this
        have hlog32 : 0 < Real.log 32 := Real.log_pos (by norm_num)
        have hpos : 0 < (5 * Real.sqrt 2 * Real.log 32 + 1) * m := by positivity
        linarith)
  have hNfin_phase : IsSubharmonicPhase Nfin 0 (2 * R) :=
    isSubharmonicPhase_switchingN (by dsimp [h₁]; positivity) hm (by positivity)
      (by dsimp [h₁]; field_simp [hR_pos.ne']; linarith) hcrit_sep
  have hH_support : ∀ z ∈ Metric.ball (0 : ℂ) (2 * R), 0 < H z → ‖P_poly.eval z - v‖ ≤ 2 * t / T := by
    intro z _ hpos
    dsimp [H, coalescenceH] at hpos
    split_ifs at hpos with hzU
    · rcases hzU with ⟨ξ, hξ, rfl⟩
      have hξ_eq : (P_poly.eval (φ ξ) - w) / (t : ℂ) = ξ := by
        rw [hinv ξ hξ, add_sub_cancel_left, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr ht.ne')]
      rw [hξ_eq] at hpos
      have hgt : T < ((e + ξ) / (e - ξ)).re := by
        have := (lt_max_iff.mp hpos).resolve_right (lt_irrefl 0); linarith
      have hbd := (coalescence_H_phase_bounds he (mem_ball_zero_iff.mp hξ) hT hgt).2
      rw [hinv ξ hξ, hv]
      have hsub : w + (t : ℂ) * ξ - (w + (t : ℂ) * e) = -((t : ℂ) * (e - ξ)) := by ring
      rw [hsub, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
      have := mul_le_mul_of_nonneg_left hbd ht.le
      have hrew : t * (2 / T) = 2 * t / T := by ring
      linarith
    · exact (lt_irrefl 0 hpos).elim
  -- Actually strengthen to `<` or handle `≤`: wait, let's check `max (2 * t / T) ...`: if we use `≤` instead of `<`
  -- Wait: the conclusion has `<` — let's check! If `H > 0`, `((e+ξ)/(e-ξ)).re > T`, so `‖e - ξ‖ < 2 / T` STRICTLY!
  -- Let's prove the strict bound `‖P(z) - v‖ < 2 * t / T` when `H z > 0`!
  have hH_support_lt : ∀ z ∈ Metric.ball (0 : ℂ) (2 * R), 0 < H z → ‖P_poly.eval z - v‖ < 2 * t / T := by
    intro z _ hpos
    dsimp [H, coalescenceH] at hpos
    split_ifs at hpos with hzU
    · rcases hzU with ⟨ξ, hξ, rfl⟩
      have hξ_eq : (P_poly.eval (φ ξ) - w) / (t : ℂ) = ξ := by
        rw [hinv ξ hξ, add_sub_cancel_left, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr ht.ne')]
      rw [hξ_eq] at hpos
      have hgt : T < ((e + ξ) / (e - ξ)).re := by
        have := (lt_max_iff.mp hpos).resolve_right (lt_irrefl 0); linarith
      set T' := (T + ((e + ξ) / (e - ξ)).re) / 2
      have hT'pos : 0 < T' := by dsimp [T']; linarith
      have hbd := (coalescence_H_phase_bounds he (mem_ball_zero_iff.mp hξ) hT'pos (by dsimp [T']; linarith)).2
      rw [hinv ξ hξ, hv]
      have hsub : w + (t : ℂ) * ξ - (w + (t : ℂ) * e) = -((t : ℂ) * (e - ξ)) := by ring
      rw [hsub, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
      have hlt : 2 / T' < 2 / T := div_lt_div_of_pos_left (by norm_num) hT (by dsimp [T']; linarith)
      have h1 := mul_le_mul_of_nonneg_left hbd ht.le
      have h2 := mul_lt_mul_of_pos_left hlt ht
      have hrew : t * (2 / T) = 2 * t / T := by ring
      linarith
    · exact (lt_irrefl 0 hpos).elim
  have hN_support_lt : ∀ {h' M' S' : ℝ}, 0 < h' → 0 < M' → M' ≤ m → 0 < S' → h' * S' ≤ M' →
      ∀ z ∈ Metric.ball (0 : ℂ) S', 0 < switchingPhaseN P_poly v h' M' z →
        ‖P_poly.eval z - v‖ < (5 * Real.sqrt 2 * Real.log 32 + 1) * m := by
    intro h' M' S' hh' hM' hM'm hS' hbd' z hzB hzpos
    have hzS : ‖z‖ < S' := mem_ball_zero_iff.mp hzB
    have hzh : ‖z‖ * h' ≤ M' := by nlinarith
    have h1 := (switching_phase_N_bounds hh' hM' hzh (rfl : P_poly.eval z - z * P_poly.derivative.eval z = _)).1 hzpos
    have hstrict : ‖z * P_poly.derivative.eval z‖ < M' := by
      rw [norm_mul]
      have h2 : ‖z‖ * ‖P_poly.derivative.eval z‖ < S' * h' := by
        rcases eq_or_lt_of_le (norm_nonneg z) with hz0 | hz0
        · rw [← hz0, zero_mul]; positivity
        · exact mul_lt_mul'' hzS h1.1 (norm_nonneg z) (norm_nonneg _)
      linarith
    have hFeq : P_poly.eval z - v = (P_poly.eval z - z * P_poly.derivative.eval z - v) + z * P_poly.derivative.eval z := by ring
    have htri : ‖P_poly.eval z - v‖ ≤ ‖P_poly.eval z - z * P_poly.derivative.eval z - v‖ + ‖z * P_poly.derivative.eval z‖ := by
      rw [hFeq]; exact norm_add_le _ _
    have hlog32 : 0 < Real.log 32 := Real.log_pos (by norm_num)
    have hmul : (5 * Real.sqrt 2 * Real.log 32 + 1) * M' ≤ (5 * Real.sqrt 2 * Real.log 32 + 1) * m :=
      mul_le_mul_of_nonneg_left hM'm (by positivity)
    linarith [h1.2.1]
  -- Check whether `H` hits `L^6` on `closedBall 0 (R / 4)`!
  by_cases hhit : ∃ z ∈ Metric.closedBall (0 : ℂ) (R / 4), L ^ 6 ≤ H z
  · -- Hit occurs! Define `ρ := sInf {r ∈ Icc r₀ (R / 4) | ∃ z ∈ closedBall 0 r, L^6 ≤ H z}`!
    let HitSet : Set ℝ := {r ∈ Set.Icc r₀ (R / 4) | ∃ z ∈ Metric.closedBall (0 : ℂ) r, L ^ 6 ≤ H z}
    have hHit_ne : HitSet.Nonempty := ⟨R / 4, ⟨by linarith, le_rfl⟩, hhit⟩
    have hHit_bdd : BddBelow HitSet := ⟨r₀, fun r hr => hr.1.1⟩
    set ρ : ℝ := sInf HitSet
    have hρ_mem : ρ ∈ HitSet := by
      -- `HitSet` is closed (compactness of `closedBall 0 r` and continuity of `H`)!
      have hHit_closed : IsClosed HitSet := by
        rw [← isSeqClosed_iff_isClosed]
        intro rn r hrn hrlim
        have hr_Icc : r ∈ Set.Icc r₀ (R / 4) := isClosed_Icc.mem_of_tendsto hrlim (Eventually.of_forall fun n => (hrn n).1)
        choose zn hzn_cb hzn_ge using fun n => (hrn n).2
        have hzn_R4 : ∀ n, zn n ∈ Metric.closedBall (0 : ℂ) (R / 4) := fun n =>
          Metric.closedBall_subset_closedBall (hrn n).1.2 (hzn_cb n)
        obtain ⟨z₀, hz₀_R4, τ, hτ_mono, hzlim⟩ := (isCompact_closedBall (0 : ℂ) (R / 4)).tendsto_subseq hzn_R4
        have hz₀_r : z₀ ∈ Metric.closedBall (0 : ℂ) r := by
          rw [mem_closedBall_zero_iff]
          exact le_of_tendsto_of_tendsto ((continuous_norm.tendsto z₀).comp hzlim)
            (hrlim.comp hτ_mono.tendsto_atTop) (Eventually.of_forall fun k => mem_closedBall_zero_iff.mp (hzn_cb (τ k)))
        have hHz₀ : L ^ 6 ≤ H z₀ := ge_of_tendsto
          ((hH_phase.continuousOn.continuousAt (isOpen_ball.mem_nhds (closedBall_subset_ball (by linarith) hz₀_R4))).tendsto.comp hzlim)
          (Eventually.of_forall fun k => hzn_ge (τ k))
        exact ⟨hr_Icc, z₀, hz₀_r, hHz₀⟩
      exact hHit_closed.csInf_mem hHit_ne hHit_bdd
    have hρ_lo : r₀ ≤ ρ := hρ_mem.1.1
    have hρ_hi : ρ ≤ R / 4 := hρ_mem.1.2
    have hρ_pos : 0 < ρ := lt_of_lt_of_le hr₀ hρ_lo
    -- On `ball 0 ρ` (when `r₀ < ρ`), `H z ≤ L^6`, so `I_H(ρ / 2) ≤ (48 π / 7) L^{12}`!
    have hH_le_L6 : r₀ < ρ → ∀ z ∈ Metric.ball (0 : ℂ) ρ, H z ≤ L ^ 6 := by
      intro hr0_lt z hz
      by_contra hgt; push_neg at hgt
      have hz_lt : ‖z‖ < ρ := mem_ball_zero_iff.mp hz
      let r' := max r₀ ‖z‖
      have hr'_in : r' ∈ HitSet := ⟨⟨le_max_left _ _, max_le (by linarith) (hz_lt.le.trans hρ_hi)⟩,
        z, mem_closedBall_zero_iff.mpr (le_max_right _ _), hgt.le⟩
      exact not_lt_of_ge (csInf_le hHit_bdd hr'_in) (max_lt hr0_lt hz_lt)
    -- Extract `y ∈ closedBall 0 (2 ρ)` via `coalescence_segment_small_deriv`!
    rcases hρ_mem.2 with ⟨z_star, hz_star_cb, hz_star_ge⟩
    have hz_star_pos : 0 < H z_star := lt_of_lt_of_le (by positivity) hz_star_ge
    have hz_star_U : z_star ∈ φ '' Metric.ball (0 : ℂ) 1 := by
      by_contra hnot; dsimp [H, coalescenceH] at hz_star_pos; rw [if_neg hnot] at hz_star_pos; exact lt_irrefl 0 hz_star_pos
    rcases hz_star_U with ⟨ξ₀, hξ₀, hφξ₀⟩
    have hξ₀_gt : L ^ 6 < ((e + ξ₀) / (e - ξ₀)).re := by
      dsimp [H, coalescenceH] at hz_star_ge
      rw [if_pos ⟨ξ₀, hξ₀, hφξ₀⟩, ← hφξ₀, hinv ξ₀ hξ₀, add_sub_cancel_left,
        mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr ht.ne')] at hz_star_ge
      have h1 : L ^ 6 ≤ ((e + ξ₀) / (e - ξ₀)).re - T := (le_max_iff.mp hz_star_ge).resolve_right (not_le.mpr (by positivity))
      linarith
    have hξ₀_dist : ‖e - ξ₀‖ ≤ 2 / L ^ 6 := (coalescence_H_phase_bounds he (mem_ball_zero_iff.mp hξ₀) (by positivity) hξ₀_gt).2
    -- Straight segment `γ(s) = (1 - s) ξ₀ + s e` escapes `2 ρ` since `‖z_i‖ ≥ 8 R ≥ 32 ρ > 2 ρ` and `φ(s e) → z_i`!
    -- Wait: `φ(((1 - s) ξ₀ + s e))` approaches `z_i` as `s ↑ 1`? Or even simpler: `φ(γ s)` cannot stay inside `ball 0 (2 ρ)`
    -- because any cluster point `z` of `φ(γ s)` as `s ↑ 1` lies in `closure(φ '' ball 0 1) ∩ closedBall 0 (2 ρ) ⊆ ball 0 (2 R)`
    -- AND has `P(z) = lim P(φ(γ s)) = w + t e = v`, CONTRADICTING `closure_sheet_avoids_target_on_ball`!!
    -- OH!! THAT'S A 5-LINE PROOF OF ESCAPE USING `closure_sheet_avoids_target_on_ball`!!
    have hescape : ∃ s₁ : ℝ, 0 < s₁ ∧ s₁ < 1 ∧ 2 * ρ ≤ ‖φ (((1 - s₁ : ℝ) : ℂ) * ξ₀ + (s₁ : ℂ) * e)‖ := by
      by_contra hno; push_neg at hno
      let seq : ℕ → ℂ := fun n => φ (((1 - (1 - 1 / ((n : ℝ) + 2)) : ℝ) : ℂ) * ξ₀ + ((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) * e)
      have hseq_cb : ∀ n, seq n ∈ Metric.closedBall (0 : ℂ) (2 * ρ) := fun n => by
        rw [mem_closedBall_zero_iff]
        exact (hno (1 - 1 / ((n : ℝ) + 2)) (by
          have : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
          linarith) (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity])).le
      obtain ⟨z_lim, hz_cb, τ, hτ_mono, hzlim⟩ := (isCompact_closedBall (0 : ℂ) (2 * ρ)).tendsto_subseq hseq_cb
      have hz_cl : z_lim ∈ closure (φ '' Metric.ball (0 : ℂ) 1) := by
        rw [mem_closure_iff_seq_limit]
        refine ⟨fun k => seq (τ k), fun k => ?_, hzlim⟩
        refine ⟨_, ?_, rfl⟩
        set s : ℝ := 1 - 1 / ((τ k : ℝ) + 2)
        have hs0 : 0 < s := by
          have : 1 / ((τ k : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
          linarith
        have hs1 : s < 1 := by linarith [show (0 : ℝ) < 1 / ((τ k : ℝ) + 2) by positivity]
        rw [mem_ball_zero_iff]
        have htri : ‖((1 - s : ℝ) : ℂ) * ξ₀ + (s : ℂ) * e‖ ≤ (1 - s) * ‖ξ₀‖ + s * ‖e‖ := by
          calc _ ≤ ‖((1 - s : ℝ) : ℂ) * ξ₀‖ + ‖(s : ℂ) * e‖ := norm_add_le _ _
            _ = (1 - s) * ‖ξ₀‖ + s * ‖e‖ := by
              rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hs0.le]
        rw [he, mul_one] at htri
        nlinarith [mem_ball_zero_iff.mp hξ₀]
      have hz_ball : z_lim ∈ Metric.ball (0 : ℂ) (2 * R) :=
        closedBall_subset_ball (by linarith) hz_cb
      have hPz_eq : P_poly.eval z_lim = v := by
        have hP_lim : Tendsto (fun k => P_poly.eval (seq (τ k))) atTop (𝓝 (P_poly.eval z_lim)) :=
          (P_poly.continuous.tendsto z_lim).comp hzlim
        have hval_lim : Tendsto (fun k => P_poly.eval (seq (τ k))) atTop (𝓝 v) := by
          have h1 : Tendsto (fun k : ℕ => w + (t : ℂ) * (((1 / ((τ k : ℝ) + 2) : ℝ) : ℂ) * ξ₀ +
              ((1 - 1 / ((τ k : ℝ) + 2) : ℝ) : ℂ) * e)) atTop (𝓝 (w + (t : ℂ) * ((0 : ℂ) * ξ₀ + (1 : ℂ) * e))) := by
            have hinv0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((τ k : ℝ) + 2)) atTop (𝓝 0) :=
              ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
                ((tendsto_add_atTop_nat 1).comp hτ_mono.tendsto_atTop)).congr
                (fun k => by dsimp only [Function.comp_def]; push_cast; ring_nf)
            exact tendsto_const_nhds.add (tendsto_const_nhds.mul
              (((Complex.continuous_ofReal.tendsto 0).comp hinv0).mul tendsto_const_nhds |>.add
                (((Complex.continuous_ofReal.tendsto 1).comp (by simpa using tendsto_const_nhds.sub hinv0)).mul tendsto_const_nhds)))
          rw [zero_mul, one_mul, zero_add, ← hv] at h1
          refine h1.congr fun k => ?_
          dsimp [seq]
          set s : ℝ := 1 - 1 / ((τ k : ℝ) + 2)
          have hmemB : ((1 - s : ℝ) : ℂ) * ξ₀ + (s : ℂ) * e ∈ Metric.ball (0 : ℂ) 1 := by
            rw [mem_ball_zero_iff]
            have hs0 : 0 < s := by
              have : 1 / ((τ k : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
              linarith
            have hs1 : s < 1 := by linarith [show (0 : ℝ) < 1 / ((τ k : ℝ) + 2) by positivity]
            have htri : ‖((1 - s : ℝ) : ℂ) * ξ₀ + (s : ℂ) * e‖ ≤ (1 - s) * ‖ξ₀‖ + s * ‖e‖ := by
              calc _ ≤ ‖((1 - s : ℝ) : ℂ) * ξ₀‖ + ‖(s : ℂ) * e‖ := norm_add_le _ _
                _ = (1 - s) * ‖ξ₀‖ + s * ‖e‖ := by
                  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                    Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hs0.le]
            rw [he, mul_one] at htri; nlinarith [mem_ball_zero_iff.mp hξ₀]
          rw [hinv _ hmemB]; congr 2; dsimp [s]; push_cast; ring
        exact tendsto_nhds_unique hP_lim hval_lim
      exact closure_sheet_avoids_target_on_ball ht hR_pos he hv hφ hinv hend hzi_far
        (fun c hc hQc hPv => by
          have := hcrit_sep c hc hQc
          rw [hPv, sub_self, norm_zero] at this
          have hlog32 : 0 < Real.log 32 := Real.log_pos (by norm_num)
          have hpos : 0 < (5 * Real.sqrt 2 * Real.log 32 + 1) * m := by positivity
          linarith) hz_cl hz_ball hPz_eq
    obtain ⟨y, hy_cb, hQy_pos, hQy_le, hPy_v⟩ :=
      coalescence_segment_small_deriv ht hρ_pos he hv hξ₀ hφ hinv
        (by rw [hφξ₀]; exact mem_closedBall_zero_iff.mp hz_star_cb) hescape
    have hQy_L6 : ‖P_poly.derivative.eval y‖ ≤ 2 * t / (ρ * L ^ 6) := by
      calc ‖P_poly.derivative.eval y‖ ≤ t * ‖e - ξ₀‖ / ρ := hQy_le
        _ ≤ t * (2 / L ^ 6) / ρ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hξ₀_dist ht.le) hρ_pos.le
        _ = 2 * t / (ρ * L ^ 6) := by ring
    have hPy_L6 : ‖P_poly.eval y - v‖ ≤ 2 * t / L ^ 6 :=
      hPy_v.trans (by
        have := mul_le_mul_of_nonneg_left hξ₀_dist ht.le
        have hrew : t * (2 / L ^ 6) = 2 * t / L ^ 6 := by ring
        linarith)
    have hL2_ge : 100 ≤ L ^ 2 := by nlinarith
    have hL4_ge : 10000 ≤ L ^ 4 := by
      have : L ^ 4 = (L ^ 2) ^ 2 := by ring
      nlinarith
    have hXy_L6 : ‖P_poly.eval y - y * P_poly.derivative.eval y - v‖ ≤ 6 * t / L ^ 6 := by
      have heq : P_poly.eval y - y * P_poly.derivative.eval y - v = (P_poly.eval y - v) - y * P_poly.derivative.eval y := by ring
      have htri := norm_sub_le (P_poly.eval y - v) (y * P_poly.derivative.eval y)
      rw [← heq] at htri
      have hyQ : ‖y * P_poly.derivative.eval y‖ ≤ 4 * t / L ^ 6 := by
        rw [norm_mul]
        calc ‖y‖ * ‖P_poly.derivative.eval y‖ ≤ (2 * ρ) * (2 * t / (ρ * L ^ 6)) :=
              mul_le_mul (mem_closedBall_zero_iff.mp hy_cb) hQy_L6 (norm_nonneg _) (by positivity)
          _ = 4 * t / L ^ 6 := by field_simp [hρ_pos.ne']; ring
      have hrew : 2 * t / L ^ 6 + 4 * t / L ^ 6 = 6 * t / L ^ 6 := by ring
      linarith
    -- Now split into Subcase B1 (`R / L^4 ≤ ρ`, switch directly `H → Nfin`) and Subcase B2 (`ρ < R / L^4`, intermediate `Nint`)!
    by_cases hρ_big : R / L ^ 4 ≤ ρ
    · -- Subcase B1: `Nfin y ≥ (log 2)/2`!
      have hQy_h1 : ‖P_poly.derivative.eval y‖ ≤ h₁ / 2 := by
        dsimp [h₁]
        have h1 : 2 * t / (ρ * L ^ 6) ≤ 2 * t / (R * L ^ 2) := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          have := mul_le_mul_of_nonneg_right hρ_big (show (0 : ℝ) ≤ L ^ 6 by positivity)
          have hrew : R / L ^ 4 * L ^ 6 = R * L ^ 2 := by field_simp [hL_pos.ne']
          linarith
        have h2 : 2 * t / (R * L ^ 2) ≤ m / (4 * R) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have ht_sm' : 4 * t ≤ (m / 100) * L ^ 2 := ht_small
          nlinarith [ht_sm', hR_pos]
        have hrew : m / (2 * R) / 2 = m / (4 * R) := by ring
        linarith
      have hXy_m : ‖P_poly.eval y - y * P_poly.derivative.eval y - v‖ ≤ m := by
        have h1 : 6 * t / L ^ 6 ≤ m := by
          rw [div_le_iff₀ (by positivity)]
          have hL6 : L ^ 6 = L ^ 2 * L ^ 4 := by ring
          have ht_sm' : 4 * t ≤ (m / 100) * L ^ 2 := ht_small
          rw [hL6]; nlinarith
        linarith
      have hNfin_y : Real.log 2 / 2 ≤ Nfin y :=
        (switching_phase_N_bounds (by dsimp [h₁]; positivity) hm
          (by dsimp [h₁]; have := mem_closedBall_zero_iff.mp hy_cb; field_simp [hR_pos.ne']; nlinarith) rfl).2
          hQy_pos hQy_h1 hXy_m
      -- Build `SideSchedule`: `W 0 = H` on `[r₀, max r₀ (min (R/16) (ρ/2))]` (active iff `r₀ < ρ/2`),
      -- gap `[ρ/2, 9 ρ]`, `W 2 = Nfin` on `[9 ρ, R/16]` (active iff `9 ρ < R/16`)!
      let act0 : Bool := decide (r₀ < min (R / 16) (ρ / 2))
      let act2 : Bool := decide (9 * ρ < R / 16)
      refine ⟨{
        W := fun j => if j = 0 then H else if j = 1 then Nfin else Nfin
        Rad := fun _ => 2 * R
        E := fun j => if j = 0 then max 1 ((48 * Real.pi / 7) * L ^ 12)
                      else if j = 1 then max 1 ((48 * Real.pi / 7) * (2 * L) ^ 2) else E_fin
        active := fun j => if j = 0 then act0 else if j = 1 then false else act2
        a := fun j => if j = 0 then r₀ else if j = 1 then r₀ else 9 * ρ
        b := fun j => if j = 0 then min (R / 16) (ρ / 2) else if j = 1 then r₀ else R / 16
        gap1 := (ρ / 2, 9 * ρ)
        gap2 := (r₀, r₀)
        hphase := fun j _ => by fin_cases j <;> simp [hH_phase, hNfin_phase]
        hrad := fun j hj => by
          fin_cases j <;> simp [act0, act2] at hj ⊢
          · exact Or.inl (by linarith)
          · linarith
        horder := fun j hj => by
          fin_cases j <;> simp [act0, act2] at hj ⊢
          · exact ⟨hj.1.le, hj.2.le⟩
          · exact ⟨by linarith, hj.le⟩
        hE_lo := fun j hj => by
          fin_cases j <;> simp [act0, act2] at hj ⊢
          · exact hH_lo
          · exact lemma_4_1_a_pos_support_lower hNfin_phase hP_ph
              (fun z hz => by
                rw [mul_comm]
                exact hN_disj_P h₁ m (by dsimp [h₁]; positivity) le_rfl hm le_rfl z hz
                  (by have := mem_ball_zero_iff.mp hz; rw [show h₁ = m / (2 * R) from rfl, mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith))
              (by positivity) (by linarith)
              (by rw [mem_ball_zero_iff]; have := mem_closedBall_zero_iff.mp hy_cb; linarith)
              (by have : 0 < Real.log 2 := Real.log_pos (by norm_num); positivity) hNfin_y
              (mem_ball_self (by positivity)) hP_pos0
        hE_hi := fun j hj => by
          fin_cases j <;> simp [act0, act2] at hj ⊢
          · have hr0_lt_ρ : r₀ < ρ := by linarith [hj.2]
            have hmin_pos : 0 < min (R / 16) (ρ / 2) := lt_trans hr₀ (lt_min hj.1 hj.2)
            have hmin_lt : 2 * min (R / 16) (ρ / 2) < 2 * R := by have := min_le_left (R / 16) (ρ / 2); linarith
            have hcut := lemma_4_1_a_cutoff_upper hH_phase hmin_pos hmin_lt
            have havg := discAvgSq_le_sq_of_bound hH_phase (by positivity) hmin_lt (by positivity)
              (fun z hz => hH_le_L6 hr0_lt_ρ z (Metric.ball_subset_ball (by have := min_le_right (R / 16) (ρ / 2); linarith) hz))
            have h1 : dirichletEnergy H 0 (min (R / 16) (ρ / 2)) ≤ (48 * Real.pi / 7) * (L ^ 6) ^ 2 :=
              hcut.trans (mul_le_mul_of_nonneg_left havg (by positivity))
            have hpow : (L ^ 6) ^ 2 = L ^ 12 := by ring
            rw [hpow] at h1; exact Or.inr h1
          · exact hNfin_hi
        hE_pos := fun j => by fin_cases j <;> simp [hEfin_pos, lt_of_lt_of_le zero_lt_one (le_max_left _ _)]
        hgap1_ok := ⟨by positivity, by linarith, by linarith⟩
        hgap2_ok := ⟨hr₀, le_rfl, by linarith⟩
        hcover := fun x hx => by
          by_cases h1 : x < ρ / 2
          · right; right; refine ⟨0, ?_, hx.1, lt_min hx.2 h1⟩
            simp [act0]; exact ⟨lt_trans hx.1 hx.2, lt_trans hx.1 h1⟩
          · by_cases h2 : x ≤ 9 * ρ
            · left; exact ⟨not_lt.mp h1, h2⟩
            · right; right; refine ⟨2, ?_, not_le.mp h2, hx.2⟩
              simp [act2]; exact lt_trans (not_le.mp h2) hx.2
      }, rfl, rfl, rfl, fun z _ _ => rfl, fun j hj z hz => by
        fin_cases j <;> simp [act0, act2] at hj ⊢
        · exact mul_eq_zero.mp (hH_disj_P z hz)
        · exact mul_eq_zero.mp (hN_disj_P h₁ m (by dsimp [h₁]; positivity) le_rfl hm le_rfl z hz
            (by have := mem_ball_zero_iff.mp hz; rw [show h₁ = m / (2 * R) from rfl, mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith)),
        fun j hj z hz hpos => by
          fin_cases j <;> simp [act0, act2] at hj ⊢
          · exact Or.inl (hH_support_lt z hz hpos)
          · exact Or.inr (hN_support_lt (by dsimp [h₁]; positivity) hm le_rfl (by positivity)
              (by dsimp only [h₁]; rw [div_mul_cancel₀ _ (by positivity)]) z hz hpos)⟩
    · -- Subcase B2: `ρ < R / L^4` → intermediate phase `Nint` on `B_{S₁}` (`S₁ := ρ L^4 < R`)!
      push_neg at hρ_big
      set S₁ : ℝ := ρ * L ^ 4
      have hS₁_lt_R : S₁ < R := by
        dsimp [S₁]; exact (lt_div_iff₀ (by positivity : (0 : ℝ) < L ^ 4)).mp hρ_big
      have hS₁_pos : 0 < S₁ := by dsimp [S₁]; positivity
      have hS₁_ge_r0 : r₀ ≤ S₁ := by
        dsimp [S₁]; have : 1 ≤ L ^ 4 := one_le_pow₀ (by linarith); nlinarith
      set hint : ℝ := m₀ / S₁
      set Nint : ℂ → ℝ := switchingPhaseN P_poly v hint m₀
      have hNint_phase : IsSubharmonicPhase Nint 0 S₁ :=
        isSubharmonicPhase_switchingN (by dsimp [hint, m₀]; positivity) (by dsimp [m₀]; positivity) hS₁_pos
          (by dsimp [hint]; field_simp [hS₁_pos.ne']; rfl)
          (fun c hc hQc => by
            have h1 := hcrit_sep c (Metric.ball_subset_ball (by linarith) hc) hQc
            have hlog32 : 0 < Real.log 32 := Real.log_pos (by norm_num)
            have hpos : 0 < (5 * Real.sqrt 2 * Real.log 32 + 1) * m := by positivity
            dsimp [m₀]; linarith)
      -- At `y ∈ closedBall 0 (2 ρ)`, `‖Q(y)‖ ≤ hint / 2` and `‖X(y) - v‖ ≤ m₀`, so `Nint y ≥ (log 2)/2`!
      have hQy_hint : ‖P_poly.derivative.eval y‖ ≤ hint / 2 := by
        dsimp [hint, S₁]
        have h1 : 2 * t / (ρ * L ^ 6) ≤ m₀ / (ρ * L ^ 4) / 2 := by
          rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
          have hmul := mul_le_mul_of_nonneg_right (show 4 * t ≤ m₀ * L ^ 2 from ht_small) (show (0 : ℝ) ≤ ρ * L ^ 4 by positivity)
          have hL : 2 * t * (ρ * L ^ 4 * 2) = 4 * t * (ρ * L ^ 4) := by ring
          have hR : m₀ * (ρ * L ^ 6) = m₀ * L ^ 2 * (ρ * L ^ 4) := by ring
          linarith
        exact hQy_L6.trans h1
      have hXy_m0 : ‖P_poly.eval y - y * P_poly.derivative.eval y - v‖ ≤ m₀ := by
        have h1 : 6 * t / L ^ 6 ≤ m₀ := by
          rw [div_le_iff₀ (by positivity)]
          have h1a : 6 * t ≤ 2 * (m₀ * L ^ 2) := by linarith [show 4 * t ≤ m₀ * L ^ 2 from ht_small, ht]
          have h1b : 2 * (m₀ * L ^ 2) ≤ m₀ * L ^ 2 * L ^ 4 := by
            have hnn : 0 ≤ m₀ * L ^ 2 := by dsimp [m₀]; positivity
            have := mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ L ^ 4 by linarith [hL4_ge]) hnn
            linarith
          have hL6 : m₀ * L ^ 6 = m₀ * L ^ 2 * L ^ 4 := by ring
          linarith
        exact hXy_L6.trans h1
      have hNint_y : Real.log 2 / 2 ≤ Nint y :=
        (switching_phase_N_bounds (by dsimp [hint, m₀]; positivity) (by dsimp [m₀]; positivity)
          (by
            dsimp [hint, S₁]; have := mem_closedBall_zero_iff.mp hy_cb
            rw [mul_div_assoc', div_le_iff₀ (by positivity)]
            have hm0_pos : 0 < m₀ := by dsimp [m₀]; positivity
            have h2le : 2 * ρ ≤ ρ * L ^ 4 := by
              have := mul_le_mul_of_nonneg_left hL4_ge hρ_pos.le
              linarith
            exact (mul_le_mul_of_nonneg_right (this.trans h2le) hm0_pos.le).trans (le_of_eq (mul_comm _ _))) rfl).2
          hQy_pos hQy_hint hXy_m0
      have h9ρ_lt_S18 : 9 * ρ < S₁ / 8 := by
        dsimp [S₁]
        have := mul_le_mul_of_nonneg_left hL4_ge hρ_pos.le
        linarith
      have hNint_lo_9ρ : c_min ≤ dirichletEnergy Nint 0 (9 * ρ) :=
        lemma_4_1_a_pos_support_lower hNint_phase (hP_ph.mono_radius (by linarith))
          (fun z hz => by rw [mul_comm]; exact hNint_disj_P S₁ hS₁_ge_r0 hS₁_lt_R.le z hz)
          (by positivity) (by linarith)
          (by rw [mem_ball_zero_iff]; have := mem_closedBall_zero_iff.mp hy_cb; linarith)
          (by have : 0 < Real.log 2 := Real.log_pos (by norm_num); positivity) hNint_y
          (mem_ball_self (by positivity)) hP_pos0
      -- By `lemma_4_1_b_one_phase_growth` on `[9 ρ, S₁ / 8]`, `I_{Nint}(S₁ / 8) ≥ c_min * L^4 / 72`!
      have hNint_S18 : c_min * (L ^ 4 / 72) ≤ dirichletEnergy Nint 0 (S₁ / 8) := by
        have h1 := lemma_4_1_b_one_phase_growth hNint_phase (hP_ph.mono_radius (by linarith))
          (fun z hz => by rw [mul_comm]; exact hNint_disj_P S₁ hS₁_ge_r0 hS₁_lt_R.le z hz)
          (by positivity) h9ρ_lt_S18.le (by linarith)
          (lt_of_lt_of_le hcmin_pos hNint_lo_9ρ) ⟨0, mem_ball_self (by positivity), hP_pos0⟩
        have hrat : S₁ / 8 / (9 * ρ) = L ^ 4 / 72 := by dsimp [S₁]; field_simp [hρ_pos.ne']; ring
        rw [hrat] at h1
        have h2 := mul_le_mul_of_nonneg_left hNint_lo_9ρ (show (0 : ℝ) ≤ L ^ 4 / 72 by positivity)
        linarith
      -- Therefore `Nint` MUST hit `2 L` inside `closedBall 0 (S₁ / 4)`!
      have hNint_hit : ∃ z ∈ Metric.closedBall (0 : ℂ) (S₁ / 4), 2 * L ≤ Nint z := by
        by_contra hno; push_neg at hno
        have hcut := lemma_4_1_a_cutoff_upper hNint_phase (by positivity : 0 < S₁ / 8) (by linarith)
        have havg := discAvgSq_le_sq_of_bound hNint_phase (by positivity : 0 < 2 * (S₁ / 8)) (by linarith)
          (by positivity : 0 ≤ 2 * L) (fun z hz => (hno z (ball_subset_closedBall (by simpa [show 2 * (S₁ / 8) = S₁ / 4 by ring] using hz))).le)
        have h1 : dirichletEnergy Nint 0 (S₁ / 8) ≤ (48 * Real.pi / 7) * (2 * L) ^ 2 :=
          hcut.trans (mul_le_mul_of_nonneg_left havg (by positivity))
        have h2 : c_min * L ^ 4 ≤ 72 * ((48 * Real.pi / 7) * (2 * L) ^ 2) := by linarith
        dsimp [c_min] at h2
        have hpos_rhs : 0 < (48 * Real.pi / 7) * (2 * L) ^ 2 := by positivity
        linarith [hL4_big]
      -- Let `σ := sInf {r ∈ Icc (9 ρ) (S₁ / 4) | ∃ z ∈ closedBall 0 r, 2 L ≤ Nint z}`!
      let SigSet : Set ℝ := {r ∈ Set.Icc (9 * ρ) (S₁ / 4) | ∃ z ∈ Metric.closedBall (0 : ℂ) r, 2 * L ≤ Nint z}
      have hSig_ne : SigSet.Nonempty := ⟨S₁ / 4, ⟨by linarith, le_rfl⟩, hNint_hit⟩
      have hSig_bdd : BddBelow SigSet := ⟨9 * ρ, fun r hr => hr.1.1⟩
      set σ : ℝ := sInf SigSet
      have hσ_mem : σ ∈ SigSet := by
        have hSig_closed : IsClosed SigSet := by
          rw [← isSeqClosed_iff_isClosed]
          intro rn r hrn hrlim
          have hr_Icc : r ∈ Set.Icc (9 * ρ) (S₁ / 4) := isClosed_Icc.mem_of_tendsto hrlim (Eventually.of_forall fun n => (hrn n).1)
          choose zn hzn_cb hzn_ge using fun n => (hrn n).2
          have hzn_S14 : ∀ n, zn n ∈ Metric.closedBall (0 : ℂ) (S₁ / 4) := fun n =>
            Metric.closedBall_subset_closedBall (hrn n).1.2 (hzn_cb n)
          obtain ⟨z₀, hz₀_S14, τ, hτ_mono, hzlim⟩ := (isCompact_closedBall (0 : ℂ) (S₁ / 4)).tendsto_subseq hzn_S14
          have hz₀_r : z₀ ∈ Metric.closedBall (0 : ℂ) r := by
            rw [mem_closedBall_zero_iff]
            exact le_of_tendsto_of_tendsto ((continuous_norm.tendsto z₀).comp hzlim)
              (hrlim.comp hτ_mono.tendsto_atTop) (Eventually.of_forall fun k => mem_closedBall_zero_iff.mp (hzn_cb (τ k)))
          have hNz₀ : 2 * L ≤ Nint z₀ := ge_of_tendsto
            ((hNint_phase.continuousOn.continuousAt (isOpen_ball.mem_nhds (closedBall_subset_ball (by linarith) hz₀_S14))).tendsto.comp hzlim)
            (Eventually.of_forall fun k => hzn_ge (τ k))
          exact ⟨hr_Icc, z₀, hz₀_r, hNz₀⟩
        exact hSig_closed.csInf_mem hSig_ne hSig_bdd
      have hσ_lo : 9 * ρ ≤ σ := hσ_mem.1.1
      have hσ_hi : σ ≤ S₁ / 4 := hσ_mem.1.2
      have hσ_pos : 0 < σ := by linarith
      have hNint_le_2L : 9 * ρ < σ → ∀ z ∈ Metric.ball (0 : ℂ) σ, Nint z ≤ 2 * L := by
        intro hlt z hz
        by_contra hgt; push_neg at hgt
        have hz_lt : ‖z‖ < σ := mem_ball_zero_iff.mp hz
        let r' := max (9 * ρ) ‖z‖
        have hr'_in : r' ∈ SigSet := ⟨⟨le_max_left _ _, max_le (by linarith) (hz_lt.le.trans hσ_hi)⟩,
          z, mem_closedBall_zero_iff.mpr (le_max_right _ _), hgt.le⟩
        exact not_lt_of_ge (csInf_le hSig_bdd hr'_in) (max_lt hlt hz_lt)
      -- At `y₂ ∈ closedBall 0 σ` with `Nint y₂ ≥ 2 L`, trigger `Nfin y₂ ≥ (log 2)/2`!
      rcases hσ_mem.2 with ⟨y₂, hy₂_cb, hy₂_ge⟩
      have hy₂_pos : 0 < Nint y₂ := lt_of_lt_of_le (by positivity) hy₂_ge
      have hy₂_bd := (switching_phase_N_bounds (by dsimp [hint, m₀]; positivity) (by dsimp [m₀]; positivity)
        (by
          dsimp [hint]
          have h1 := mem_closedBall_zero_iff.mp hy₂_cb
          have hm0_pos : 0 < m₀ := by dsimp [m₀]; positivity
          rw [mul_div_assoc', div_le_iff₀ hS₁_pos]
          exact (mul_le_mul_of_nonneg_right (show ‖y₂‖ ≤ S₁ by linarith [hσ_hi, hS₁_pos]) hm0_pos.le).trans (le_of_eq (mul_comm _ _))) rfl).1 hy₂_pos
      have hQy2_pos : 0 < ‖P_poly.derivative.eval y₂‖ := by
        by_contra h0; push_neg at h0
        have hQ0 : P_poly.derivative.eval y₂ = 0 := norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _))
        have h1 := hcrit_sep y₂ (closedBall_subset_ball (by linarith) hy₂_cb) hQ0
        have hlog32 : 0 < Real.log 32 := Real.log_pos (by norm_num)
        have hle : (5 * Real.sqrt 2 * Real.log 32 + 1) * (m / 100) ≤ (5 * Real.sqrt 2 * Real.log 32 + 1) * m :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        dsimp [m₀] at hy₂_bd; linarith [hy₂_bd.2.2, h1, hle]
      have hQy2_le : ‖P_poly.derivative.eval y₂‖ ≤ h₁ / 2 := by
        -- From `Nint y₂ ≥ 2 L`, `-log(‖Q y₂‖ / hint) ≥ Nint y₂ ≥ 2 log d`, so `‖Q y₂‖ ≤ hint / d² ≤ h₁ / 2`!
        have hu_ge : 2 * L ≤ -Real.log (‖P_poly.derivative.eval y₂‖ / hint) := by
          dsimp [Nint, switchingPhaseN] at hy₂_ge
          have hZ_norm : ‖P_poly.derivative.eval y₂ / (hint : ℂ)‖ = ‖P_poly.derivative.eval y₂‖ / hint := by
            rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by dsimp [hint, m₀]; positivity)]
          have hZ1 : ‖P_poly.derivative.eval y₂ / (hint : ℂ)‖ < 1 := by
            rw [hZ_norm, div_lt_one (by dsimp [hint, m₀]; positivity)]; exact hy₂_bd.1
          rw [if_pos hZ1, hZ_norm] at hy₂_ge
          set S_exp : ℝ := Real.exp ((P_poly.eval y₂ - y₂ * P_poly.derivative.eval y₂ - v).re / (5 * m₀)) +
              Real.exp (-(P_poly.eval y₂ - y₂ * P_poly.derivative.eval y₂ - v).re / (5 * m₀)) +
              Real.exp ((P_poly.eval y₂ - y₂ * P_poly.derivative.eval y₂ - v).im / (5 * m₀)) +
              Real.exp (-(P_poly.eval y₂ - y₂ * P_poly.derivative.eval y₂ - v).im / (5 * m₀))
          have hge1 : 2 * L ≤ -Real.log (‖P_poly.derivative.eval y₂‖ / hint) -
              (-Real.log (‖P_poly.derivative.eval y₂‖ / hint) + 1 - ‖P_poly.derivative.eval y₂‖ / hint) / 32 * S_exp :=
            (le_max_iff.mp hy₂_ge).resolve_right (not_le_of_gt (by positivity))
          have hPsi_nn : 0 ≤ -Real.log (‖P_poly.derivative.eval y₂‖ / hint) + 1 - ‖P_poly.derivative.eval y₂‖ / hint :=
            (switchingPsi_subharmonic_bounds (div_pos hQy2_pos (by dsimp [hint, m₀]; positivity)) (hZ_norm ▸ hZ1).le).1
          have hS_nn : 0 ≤ S_exp := by dsimp [S_exp]; positivity
          have hterm_nn : 0 ≤ (-Real.log (‖P_poly.derivative.eval y₂‖ / hint) + 1 - ‖P_poly.derivative.eval y₂‖ / hint) / 32 * S_exp :=
            mul_nonneg (div_nonneg hPsi_nn (by norm_num)) hS_nn
          linarith
        have hlog_le : Real.log (‖P_poly.derivative.eval y₂‖ / hint) ≤ Real.log ((1 : ℝ) / (d : ℝ) ^ 2) := by
          rw [Real.log_div one_ne_zero (by positivity), Real.log_one, zero_sub, Real.log_pow]
          push_cast; dsimp [L] at hu_ge; linarith
        have hdiv_le : ‖P_poly.derivative.eval y₂‖ / hint ≤ 1 / (d : ℝ) ^ 2 :=
          (Real.log_le_log_iff (div_pos hQy2_pos (by dsimp [hint, m₀]; positivity)) (by positivity)).mp hlog_le
        have hQ_d2 : ‖P_poly.derivative.eval y₂‖ ≤ m₀ / ((d : ℝ) ^ 2 * S₁) := by
          have := (div_le_iff₀ (show 0 < hint by dsimp [hint, m₀]; positivity)).mp hdiv_le
          dsimp [hint] at this; field_simp [hS₁_pos.ne'] at this ⊢; linarith
        have hfinal : m₀ / ((d : ℝ) ^ 2 * S₁) ≤ m / (4 * R) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < (d : ℝ) ^ 2)).mp hd2_big
          have h2 : m / (4 * R) * r₀ * (d : ℝ) ^ 2 ≤ m / (4 * R) * S₁ * (d : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS₁_ge_r0 (show (0 : ℝ) ≤ m / (4 * R) by positivity)) (sq_nonneg (d : ℝ))
          have h3 : m / (4 * R) * S₁ * (d : ℝ) ^ 2 * (4 * R) = m * ((d : ℝ) ^ 2 * S₁) := by
            field_simp [hR_pos.ne']
          have h4 := mul_le_mul_of_nonneg_right (h1.trans h2) (show (0 : ℝ) ≤ 4 * R by positivity)
          dsimp [m₀] at h4 ⊢; linarith
        dsimp [h₁]; have hrew : m / (2 * R) / 2 = m / (4 * R) := by ring
        linarith
      have hXy2_m : ‖P_poly.eval y₂ - y₂ * P_poly.derivative.eval y₂ - v‖ ≤ m := by
        have hlog32 : 0 < Real.log 32 := Real.log_pos (by norm_num)
        dsimp [m₀] at hy₂_bd hX_m0; linarith [hy₂_bd.2.1]
      have hNfin_y2 : Real.log 2 / 2 ≤ Nfin y₂ :=
        (switching_phase_N_bounds (by dsimp [h₁]; positivity) hm
          (by
            dsimp [h₁]; have h1 := mem_closedBall_zero_iff.mp hy₂_cb
            rw [mul_div_assoc', div_le_iff₀ (by positivity)]
            exact (mul_le_mul_of_nonneg_right (show ‖y₂‖ ≤ 2 * R by linarith [hσ_hi, hS₁_lt_R]) hm.le).trans (le_of_eq (mul_comm _ _))) rfl).2
          hQy2_pos hQy2_le hXy2_m
      -- Build the 3-piece `SideSchedule`: `H` on `[r₀, min(R/16, ρ/2)]`, `Nint` on `[9 ρ, min(R/16, σ/2)]`, `Nfin` on `[9 σ, R/16]`!
      let act0 : Bool := decide (r₀ < min (R / 16) (ρ / 2))
      let act1 : Bool := decide (9 * ρ < min (R / 16) (σ / 2))
      let act2 : Bool := decide (9 * σ < R / 16)
      refine ⟨{
        W := fun j => if j = 0 then H else if j = 1 then Nint else Nfin
        Rad := fun j => if j = 0 then 2 * R else if j = 1 then S₁ else 2 * R
        E := fun j => if j = 0 then max 1 ((48 * Real.pi / 7) * L ^ 12)
                      else if j = 1 then max 1 ((48 * Real.pi / 7) * (2 * L) ^ 2) else E_fin
        active := fun j => if j = 0 then act0 else if j = 1 then act1 else act2
        a := fun j => if j = 0 then r₀ else if j = 1 then 9 * ρ else 9 * σ
        b := fun j => if j = 0 then min (R / 16) (ρ / 2) else if j = 1 then min (R / 16) (σ / 2) else R / 16
        gap1 := (ρ / 2, 9 * ρ)
        gap2 := (σ / 2, 9 * σ)
        hphase := fun j _ => by fin_cases j <;> simp [hH_phase, hNint_phase, hNfin_phase]
        hrad := fun j hj => by
          fin_cases j <;> simp at hj ⊢
          · exact Or.inl (by linarith)
          · exact Or.inr (by linarith)
          · linarith
        horder := fun j hj => by
          fin_cases j <;> simp [act0, act1, act2] at hj ⊢
          · exact ⟨hj.1.le, hj.2.le⟩
          · exact ⟨by linarith, hj.1.le, hj.2.le⟩
          · exact ⟨by linarith, hj.le⟩
        hE_lo := fun j hj => by
          fin_cases j <;> simp [act0, act1, act2] at hj ⊢
          · exact hH_lo
          · exact hNint_lo_9ρ
          · exact lemma_4_1_a_pos_support_lower hNfin_phase hP_ph
              (fun z hz => by
                have h := hN_disj_P h₁ m (by dsimp [h₁]; positivity) le_rfl hm le_rfl z hz
                  (by
                    have h1 : ‖z‖ < 2 * R := mem_ball_zero_iff.mp hz
                    dsimp only [h₁]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]
                    exact (mul_le_mul_of_nonneg_right h1.le hm.le).trans (le_of_eq (mul_comm _ _)))
                rwa [mul_comm] at h)
              (by positivity) (by linarith)
              (by rw [mem_ball_zero_iff]; have := mem_closedBall_zero_iff.mp hy₂_cb; linarith)
              (by have : 0 < Real.log 2 := Real.log_pos (by norm_num); positivity) hNfin_y2
              (mem_ball_self (by positivity)) hP_pos0
        hE_hi := fun j hj => by
          fin_cases j <;> simp [act0, act1, act2] at hj ⊢
          · have hr0_lt_ρ : r₀ < ρ := by linarith [hj.2]
            have hmin_pos : 0 < min (R / 16) (ρ / 2) := lt_trans hr₀ (lt_min hj.1 hj.2)
            have hmin_lt : 2 * min (R / 16) (ρ / 2) < 2 * R := by have := min_le_left (R / 16) (ρ / 2); linarith
            have hcut := lemma_4_1_a_cutoff_upper hH_phase hmin_pos hmin_lt
            have havg := discAvgSq_le_sq_of_bound hH_phase (by positivity) hmin_lt (by positivity)
              (fun z hz => hH_le_L6 hr0_lt_ρ z (Metric.ball_subset_ball (by have := min_le_right (R / 16) (ρ / 2); linarith) hz))
            have h1 := hcut.trans (mul_le_mul_of_nonneg_left havg (by positivity))
            have hpow : (L ^ 6) ^ 2 = L ^ 12 := by ring
            rw [hpow] at h1; exact Or.inr h1
          · have h9ρ_lt_σ : 9 * ρ < σ := by linarith [hj.2]
            have hmin_pos : 0 < min (R / 16) (σ / 2) := lt_trans (by positivity) (lt_min hj.1 hj.2)
            have hmin_lt : 2 * min (R / 16) (σ / 2) < S₁ := by have := min_le_right (R / 16) (σ / 2); linarith
            have hcut := lemma_4_1_a_cutoff_upper hNint_phase hmin_pos hmin_lt
            have havg := discAvgSq_le_sq_of_bound hNint_phase (by positivity) hmin_lt (by positivity)
              (fun z hz => hNint_le_2L h9ρ_lt_σ z (Metric.ball_subset_ball (by have := min_le_right (R / 16) (σ / 2); linarith) hz))
            exact Or.inr (hcut.trans (mul_le_mul_of_nonneg_left havg (by positivity)))
          · exact hNfin_hi
        hE_pos := fun j => by fin_cases j <;> simp [hEfin_pos, lt_of_lt_of_le zero_lt_one (le_max_left _ _)]
        hgap1_ok := ⟨by positivity, by linarith, by linarith⟩
        hgap2_ok := ⟨by positivity, by linarith, by linarith⟩
        hcover := fun x hx => by
          by_cases h1 : x < ρ / 2
          · right; right; refine ⟨0, ?_, hx.1, lt_min hx.2 h1⟩
            simp [act0]; exact ⟨lt_trans hx.1 hx.2, lt_trans hx.1 h1⟩
          · by_cases h2 : x ≤ 9 * ρ
            · left; exact ⟨not_lt.mp h1, h2⟩
            · by_cases h3 : x < σ / 2
              · right; right; refine ⟨1, ?_, not_le.mp h2, lt_min hx.2 h3⟩
                simp [act1]; exact ⟨lt_trans (not_le.mp h2) hx.2, lt_trans (not_le.mp h2) h3⟩
              · by_cases h4 : x ≤ 9 * σ
                · right; left; exact ⟨not_lt.mp h3, h4⟩
                · right; right; refine ⟨2, ?_, not_le.mp h4, hx.2⟩
                  simp [act2]; exact lt_trans (not_le.mp h4) hx.2
      }, rfl, rfl, rfl, fun z _ _ => rfl, fun j hj z hz => by
        fin_cases j <;> simp at hj ⊢
        · exact mul_eq_zero.mp (hH_disj_P z hz)
        · exact mul_eq_zero.mp (hNint_disj_P S₁ hS₁_ge_r0 hS₁_lt_R.le z hz)
        · exact mul_eq_zero.mp (hN_disj_P h₁ m (by dsimp [h₁]; positivity) le_rfl hm le_rfl z hz
            (by
              have h1 : ‖z‖ < 2 * R := mem_ball_zero_iff.mp hz
              dsimp only [h₁]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]
              exact (mul_le_mul_of_nonneg_right h1.le hm.le).trans (le_of_eq (mul_comm _ _)))),
        fun j hj z hz hpos => by
          fin_cases j <;> simp at hj ⊢
          · exact Or.inl (hH_support_lt z hz hpos)
          · exact Or.inr (hN_support_lt (by dsimp [hint, m₀]; positivity) (by dsimp [m₀]; positivity)
              (by dsimp [m₀]; linarith) hS₁_pos (by dsimp only [hint]; rw [div_mul_cancel₀ _ hS₁_pos.ne']) z hz hpos)
          · exact Or.inr (hN_support_lt (by dsimp [h₁]; positivity) hm le_rfl (by positivity)
              (by change m / (2 * R) * (2 * R) ≤ m; rw [div_mul_cancel₀ _ (by positivity)]) z hz hpos)⟩
  · -- Case A: no hit on `closedBall 0 (R / 4)`! Keep `H` on `[r₀, R / 16]` with 0 gaps!
    push_neg at hhit
    have hH_hi : dirichletEnergy H 0 (R / 16) ≤ max 1 ((48 * Real.pi / 7) * L ^ 12) := by
      have hcut := lemma_4_1_a_cutoff_upper hH_phase (by positivity : 0 < R / 16) (by linarith)
      have havg := discAvgSq_le_sq_of_bound hH_phase (by positivity : 0 < 2 * (R / 16)) (by linarith)
        (by positivity : 0 ≤ L ^ 6) (fun z hz => (hhit z (ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hz))).le)
      have h1 := hcut.trans (mul_le_mul_of_nonneg_left havg (by positivity))
      have hpow : (L ^ 6) ^ 2 = L ^ 12 := by ring
      rw [hpow] at h1; exact h1.trans (le_max_right _ _)
    refine ⟨{
      W := fun _ => H
      Rad := fun _ => 2 * R
      E := fun j => if j = 0 then max 1 ((48 * Real.pi / 7) * L ^ 12)
                    else if j = 1 then max 1 ((48 * Real.pi / 7) * (2 * L) ^ 2) else E_fin
      active := fun j => decide (j = 0)
      a := fun _ => r₀
      b := fun _ => R / 16
      gap1 := (r₀, r₀)
      gap2 := (r₀, r₀)
      hphase := fun _ _ => hH_phase
      hrad := fun _ _ => by linarith
      horder := fun _ _ => ⟨le_rfl, by linarith, le_rfl⟩
      hE_lo := fun _ _ => hH_lo
      hE_hi := fun j hj => by fin_cases j <;> simp at hj ⊢; exact le_max_iff.mp hH_hi
      hE_pos := fun j => by fin_cases j <;> simp [hEfin_pos, lt_of_lt_of_le zero_lt_one (le_max_left _ _)]
      hgap1_ok := ⟨hr₀, le_rfl, by linarith⟩
      hgap2_ok := ⟨hr₀, le_rfl, by linarith⟩
      hcover := fun x hx => Or.inr (Or.inr ⟨0, by simp, hx⟩)
    }, rfl, rfl, rfl, fun _ _ _ => rfl, fun _ _ z hz => hH_disj_P z hz,
      fun _ _ z hz hpos => lt_of_lt_of_le (hH_support_lt z hz hpos) (le_max_left _ _)⟩

set_option maxHeartbeats 2400000 in
/-- **Proposition 4.3 (`prop:coalescence`, Three-Phase Short-Endpoint Bound):**
    In first inverse units (`ρ = 1`) with `d * D(P) ≤ J`, given two inverse branches `φ₁, φ₂ : 𝔻 → ℂ`
    over `D(w₁, t₁)` and `D(w₂, t₂)` with uniform bounds `‖φ_i 0‖ ≤ B`, `‖w_i‖ ≤ B`,
    `t_lo ≤ t_i ≤ t_hi`, `Q_lo ≤ ‖P'(φ_i 0)‖ ≤ Q_hi`, boundary targets `v_i = w_i + t_i e_i` (`‖e_i‖ = 1`)
    satisfying `‖v_i‖ ≥ a > 0`, `‖v₁ - v₂‖ ≥ δ > 0`, and radial endpoints `φ_i(s e_i) → z_i`:
    there exist `C > 0` and `d₀ ≥ 3` (depending ONLY on `J, a, δ, B, t_lo, t_hi, Q_lo, Q_hi`) such that
    for EVERY `d ≥ d₀`:
    `min ‖z₁‖ ‖z₂‖ ≤ C * Real.sqrt d * (Real.log d) ^ 5`! -/
theorem prop_4_3_coalescence_short_endpoint
    {J a δ B t_lo t_hi Q_lo Q_hi : ℝ}
    (hJ : 1 ≤ J) (ha : 0 < a) (hδ : 0 < δ) (hB : 0 ≤ B)
    (ht_lo : 0 < t_lo) (ht_hi : t_lo ≤ t_hi) (hQ_lo : 0 < Q_lo) (hQ_hi : Q_lo ≤ Q_hi) :
    ∃ (C : ℝ) (d₀ : ℕ), 0 < C ∧ 3 ≤ d₀ ∧
      ∀ (d : ℕ), d₀ ≤ d →
        ∀ (P_poly : ℂ[X]) (f : ℂ → ℂ),
          IsNormalized d P_poly →
          IsFirstInverseBranch P_poly f 1 →
          (d : ℝ) * dualSmaleD0 P_poly ≤ J →
          ∀ (w₁ w₂ v₁ v₂ e₁ e₂ z₁ z₂ : ℂ) (t₁ t₂ : ℝ) (φ₁ φ₂ : ℂ → ℂ),
            t_lo ≤ t₁ → t₁ ≤ t_hi → t_lo ≤ t₂ → t₂ ≤ t_hi →
            ‖e₁‖ = 1 → ‖e₂‖ = 1 →
            v₁ = w₁ + (t₁ : ℂ) * e₁ → v₂ = w₂ + (t₂ : ℂ) * e₂ →
            a ≤ ‖v₁‖ → a ≤ ‖v₂‖ → δ ≤ ‖v₁ - v₂‖ →
            ‖w₁‖ ≤ B → ‖w₂‖ ≤ B →
            ‖φ₁ 0‖ ≤ B → ‖φ₂ 0‖ ≤ B →
            Q_lo ≤ ‖P_poly.derivative.eval (φ₁ 0)‖ → ‖P_poly.derivative.eval (φ₁ 0)‖ ≤ Q_hi →
            Q_lo ≤ ‖P_poly.derivative.eval (φ₂ 0)‖ → ‖P_poly.derivative.eval (φ₂ 0)‖ ≤ Q_hi →
            DifferentiableOn ℂ φ₁ (Metric.ball 0 1) → InjOn φ₁ (Metric.ball 0 1) →
            (∀ ξ ∈ Metric.ball (0 : ℂ) 1, P_poly.eval (φ₁ ξ) = w₁ + (t₁ : ℂ) * ξ) →
            Tendsto (fun s : ℝ => φ₁ ((s : ℂ) * e₁)) (𝓝[<] 1) (𝓝 z₁) →
            DifferentiableOn ℂ φ₂ (Metric.ball 0 1) → InjOn φ₂ (Metric.ball 0 1) →
            (∀ ξ ∈ Metric.ball (0 : ℂ) 1, P_poly.eval (φ₂ ξ) = w₂ + (t₂ : ℂ) * ξ) →
            Tendsto (fun s : ℝ => φ₂ ((s : ℂ) * e₂)) (𝓝[<] 1) (𝓝 z₂) →
            min ‖z₁‖ ‖z₂‖ ≤ C * Real.sqrt (d : ℝ) * (Real.log (d : ℝ)) ^ 5 := by
  let c_lo : ℝ := 1 / J
  let c_hi : ℝ := 4 * (8 * J) ^ (25 * J ^ 2)
  have hc_lo_pos : 0 < c_lo := by dsimp [c_lo]; positivity
  have hc_lo_le_hi : c_lo ≤ c_hi := by
    dsimp [c_lo, c_hi]
    have h1 : 1 / J ≤ 1 := (div_le_one (by linarith)).mpr hJ
    have h2 : (1 : ℝ) ≤ (8 * J) ^ (25 * J ^ 2) := Real.one_le_rpow (by linarith) (by positivity)
    linarith
  obtain ⟨C_cnt, hC_cnt_pos, hsqrt_cnt⟩ :=
    prop_3_2_sqrt_counting_of_radial_tail J c_lo c_hi (by linarith) hc_lo_pos hc_lo_le_hi
  let m : ℝ := min a (min δ 1) / 1000
  have hm_pos : 0 < m := by dsimp [m]; positivity
  have hm_le_a : m ≤ a / 1000 := by dsimp [m]; linarith [min_le_left a (min δ 1)]
  have hm_le_δ : m ≤ δ / 1000 := by dsimp [m]; linarith [(min_le_right a (min δ 1)).trans (min_le_left δ 1)]
  have hm_le_1 : m ≤ 1 / 1000 := by dsimp [m]; linarith [(min_le_right a (min δ 1)).trans (min_le_right δ 1)]
  have ht_hi_pos : 0 < t_hi := lt_of_lt_of_le ht_lo ht_hi
  let Vmax : ℝ := B + t_hi
  have hVmax_pos : 0 < Vmax := by dsimp [Vmax]; linarith
  let T : ℝ := max (16 * t_hi / δ + 1)
    ((32 * t_hi ^ 2 * Q_hi * (2 * Vmax + δ) ^ 2) / a ^ 4 + 1)
  have hT_pos : 0 < T := lt_of_lt_of_le (by positivity : 0 < 16 * t_hi / δ + 1) (le_max_left _ _)
  let s_test : ℝ := 1 - 1 / (T + 2)
  have hs_test0 : 0 < s_test := by
    dsimp [s_test]
    have : 1 / (T + 2) < 1 / 2 := div_lt_div_of_pos_left one_pos (by norm_num) (by linarith)
    linarith
  have hs_test1 : s_test < 1 := by dsimp [s_test]; linarith [show (0 : ℝ) < 1 / (T + 2) by positivity]
  let c_min : ℝ := (1 / (8 * Real.pi)) * (Real.log 2 / 2) ^ 2
  have hcmin_pos : 0 < c_min := by
    dsimp [c_min]; have : 0 < Real.log 2 := Real.log_pos (by norm_num); positivity
  let r₀ : ℝ := max 1 (max (4 * (B + (t_hi / Q_lo) * (s_test / (1 - s_test) ^ 2)) + 1)
    (2 * m * (2 / a ^ 4) * (2 * Vmax + 1) ^ 2 + 1))
  have hr₀_ge1 : 1 ≤ r₀ := le_max_left _ _
  have hr₀_pos : 0 < r₀ := by linarith
  let C_P_lin : ℝ := max 0 (Real.log (2 / a ^ 4)) + 4 * Real.log (Vmax + 2) + 20 * (1 + 40 * C_cnt)
  have hCP_pos : 0 < C_P_lin := by
    have h1 : 0 ≤ max 0 (Real.log (2 / a ^ 4)) := le_max_left _ _
    have h2 : 0 ≤ Real.log (Vmax + 2) := Real.log_nonneg (by linarith)
    dsimp [C_P_lin]; linarith
  let K_P : ℝ := (48 * Real.pi / 7) * C_P_lin ^ 2
  let K_F : ℝ := (48 * Real.pi / 7) * (50 * C_cnt) ^ 2
  have hKP_pos : 0 < K_P := by dsimp [K_P]; positivity
  have hKF_pos : 0 < K_F := by dsimp [K_F]; positivity
  let K_H : ℝ := 48 * Real.pi / 7
  let K_I : ℝ := 4 * (48 * Real.pi / 7)
  have hKH_pos : 0 < K_H := by dsimp [K_H]; positivity
  have hKI_pos : 0 < K_I := by dsimp [K_I]; positivity
  let B_tel : ℝ := 9 * Real.log (16 * (18 : ℝ) ^ 4 * r₀) +
    Real.log (K_P / c_min) + 2 * Real.log (max 1 (K_H / c_min)) +
    2 * Real.log (max 1 (K_I / c_min)) + 2 * Real.log (max 1 (K_F / c_min)) + 1
  let C_final : ℝ := max (100 * (J + 1) / a * (16 * r₀ + 1))
    (8 * Real.exp (B_tel / 6) + 128 * r₀ + 1)
  have hCfinal_pos : 0 < C_final := by dsimp [C_final]; positivity
  have hlog_inf : Tendsto (fun d : ℕ => Real.log (d : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev1 : ∀ᶠ d : ℕ in atTop, 10 ≤ Real.log (d : ℝ) := hlog_inf.eventually_ge_atTop 10
  have hev2 : ∀ᶠ d : ℕ in atTop, 4 * t_hi ≤ (m / 100) * (Real.log (d : ℝ)) ^ 2 := by
    have hsq : Tendsto (fun d : ℕ => (m / 100) * (Real.log (d : ℝ)) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hlog_inf |>.const_mul_atTop (by positivity)
    exact hsq.eventually_ge_atTop (4 * t_hi)
  have hev3 : ∀ᶠ d : ℕ in atTop,
      4 * ((48 * Real.pi / 7) * (2 * Real.log (d : ℝ)) ^ 2) * 72 ≤ c_min * (Real.log (d : ℝ)) ^ 4 := by
    filter_upwards [hlog_inf.eventually_ge_atTop (max 1 (Real.sqrt (4 * (4 * (48 * Real.pi / 7)) * 72 / c_min) + 1))] with d hd
    have hL1 : 1 ≤ Real.log (d : ℝ) := (le_max_left _ _).trans hd
    have hLrt : Real.sqrt (4 * (4 * (48 * Real.pi / 7)) * 72 / c_min) ≤ Real.log (d : ℝ) := by
      linarith [(le_max_right _ _).trans hd]
    have hsq : 4 * (4 * (48 * Real.pi / 7)) * 72 / c_min ≤ (Real.log (d : ℝ)) ^ 2 := by
      rw [← Real.sq_sqrt (by positivity : 0 ≤ 4 * (4 * (48 * Real.pi / 7)) * 72 / c_min)]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hLrt 2
    have hmul := (div_le_iff₀ hcmin_pos).mp hsq
    have hpow4 : (Real.log (d : ℝ)) ^ 4 = (Real.log (d : ℝ)) ^ 2 * (Real.log (d : ℝ)) ^ 2 := by ring
    rw [hpow4]
    have hL2_nn : 0 ≤ (Real.log (d : ℝ)) ^ 2 := sq_nonneg _
    nlinarith
  have hev4 : ∀ᶠ d : ℕ in atTop, (m / 100) / ((d : ℝ) ^ 2) ≤ (m / (4 * (a * (d : ℝ) / (100 * (J + 1))))) * r₀ := by
    filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (a / (25 * (J + 1) * r₀)) + 2)] with d hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    have hd_ge : a / (25 * (J + 1) * r₀) ≤ (d : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (show Nat.ceil (a / (25 * (J + 1) * r₀)) ≤ d by omega))
    have h1 := (div_le_iff₀ (by positivity : 0 < 25 * (J + 1) * r₀)).mp hd_ge
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hrew : m / 100 * (4 * (a * (d : ℝ) / (100 * (J + 1)))) = (m * (d : ℝ)) * (4 * a / (10000 * (J + 1))) := by
      have hJ1 : (J + 1 : ℝ) ≠ 0 := by linarith
      field_simp [hJ1]; ring
    have hrew2 : m * r₀ * (d : ℝ) ^ 2 = (m * (d : ℝ)) * (r₀ * (d : ℝ)) := by ring
    rw [hrew, hrew2]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hev5 : ∀ᶠ d : ℕ in atTop,
      Real.exp (B_tel / 6) * Real.sqrt (d : ℝ) * (Real.log (d : ℝ)) ^ 5 < a * (d : ℝ) / (100 * (J + 1)) :=
    eventually_coalescence_bound_lt_linear ha (by positivity : 0 < 100 * (J + 1)) (Real.exp_pos _).le
  have hev6 : ∀ᶠ d : ℕ in atTop, 16 * r₀ + 1 < a * (d : ℝ) / (100 * (J + 1)) := by
    have hlin : Tendsto (fun d : ℕ => a * (d : ℝ) / (100 * (J + 1))) atTop atTop :=
      (tendsto_natCast_atTop_atTop.const_mul_atTop ha).atTop_div_const (by positivity)
    exact hlin.eventually_gt_atTop (16 * r₀ + 1)
  have hev_all := (Filter.eventually_ge_atTop 3).and (hev1.and (hev2.and (hev3.and (hev4.and (hev5.and hev6)))))
  obtain ⟨d₀, hd₀⟩ := Filter.eventually_atTop.mp hev_all
  refine ⟨C_final, max 3 d₀, hCfinal_pos, le_max_left _ _, ?_⟩
  intro d hd P_poly f hP hinv hD w₁ w₂ v₁ v₂ e₁ e₂ z₁ z₂ t₁ t₂ φ₁ φ₂
    ht1_lo ht1_hi ht2_lo ht2_hi he1 he2 hv1 hv2 hv1_a hv2_a hv12_δ hw1_B hw2_B hφ1_B hφ2_B
    hQ1_lo hQ1_hi hQ2_lo hQ2_hi hφ1_diff hφ1_inj hφ1_inv hφ1_end hφ2_diff hφ2_inj hφ2_inv hφ2_end
  obtain ⟨hd3, hL10, ht_sm, hL4_big, hd2_big, hR_lt_lin, h16r0_lt_lin⟩ := hd₀ d (le_trans (le_max_right 3 d₀) hd)
  have hd2 : 2 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL_ge1 : 1 ≤ Real.log (d : ℝ) := by linarith
  set R : ℝ := min (a * (d : ℝ) / (100 * (J + 1))) (min (‖z₁‖ / 8) (‖z₂‖ / 8))
  by_cases hR_small : R ≤ 16 * r₀
  · have hmin_eq : min (‖z₁‖ / 8) (‖z₂‖ / 8) = min ‖z₁‖ ‖z₂‖ / 8 := by
      rcases le_total ‖z₁‖ ‖z₂‖ with h | h
      · rw [min_eq_left h, min_eq_left (div_le_div_of_nonneg_right h (by norm_num))]
      · rw [min_eq_right h, min_eq_right (div_le_div_of_nonneg_right h (by norm_num))]
    have hmin_le : min ‖z₁‖ ‖z₂‖ / 8 ≤ 16 * r₀ := by
      dsimp [R] at hR_small
      rw [min_le_iff] at hR_small
      rcases hR_small with h1 | h2
      · exfalso; linarith
      · rwa [← hmin_eq]
    have h1 : min ‖z₁‖ ‖z₂‖ ≤ 128 * r₀ := by linarith
    have hC_ge : 128 * r₀ ≤ C_final := by dsimp [C_final]; linarith [le_max_right (100 * (J + 1) / a * (16 * r₀ + 1)) (8 * Real.exp (B_tel / 6) + 128 * r₀ + 1), Real.exp_pos (B_tel / 6)]
    have hsqrt_ge1 : 1 ≤ Real.sqrt (d : ℝ) := by rw [Real.le_sqrt (by norm_num) hd_pos.le]; norm_num; exact_mod_cast (show 1 ≤ d by omega)
    have hpow5_ge1 : 1 ≤ (Real.log (d : ℝ)) ^ 5 := one_le_pow₀ hL_ge1
    calc min ‖z₁‖ ‖z₂‖ ≤ 128 * r₀ := h1
      _ ≤ C_final := hC_ge
      _ = C_final * 1 * 1 := by ring
      _ ≤ C_final * Real.sqrt (d : ℝ) * (Real.log (d : ℝ)) ^ 5 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_ge1 hCfinal_pos.le) hpow5_ge1 zero_le_one (by positivity)
  push_neg at hR_small
  have hR_ge1 : 1 ≤ R := by linarith
  have hR_pos : 0 < R := by linarith
  have hR_le_lin : R ≤ a * (d : ℝ) / (100 * (J + 1)) := min_le_left _ _
  have h8R_z1 : 8 * R ≤ ‖z₁‖ := by
    have : R ≤ ‖z₁‖ / 8 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have h8R_z2 : 8 * R ≤ ‖z₂‖ := by
    have : R ≤ ‖z₂‖ / 8 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have hcount : ∀ s : ℝ, 0 < s →
      (((criticalCopies P_poly).filter (fun c => ‖c‖ ≤ s)).card : ℝ) ≤ C_cnt * Real.sqrt ((d : ℝ) * s) := by
    obtain ⟨f', ρ', v', c₁', hinv', hsing', hRG, hscale_lo, hscale_hi⟩ :=
      prop_3_1_lemniscate_scale_given_conformal section2_conformal_height_fact d hd2 P_poly hP
    have hρ'_eq : ρ' = 1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hinv'.2.2.2.2 1 f hlt hinv.2.1 hinv.2.2.1 hinv.2.2.2.1
      · exact hinv.2.2.2.2 ρ' f' hgt hinv'.2.1 hinv'.2.2.1 hinv'.2.2.2.1
    rw [hρ'_eq, mul_one] at hscale_lo hscale_hi
    have hX_pos_top : 0 < (d : ℝ) * dualSmaleD0 P_poly := by
      have hlin := thm_1_3_linear_bound_unconditional d hd2 P_poly hP.1 0 (by rw [hP.2.2]; exact one_ne_zero)
      change 2 / (5 * (d : ℝ)) < dualSmaleD0 P_poly at hlin
      have := mul_lt_mul_of_pos_left hlin hd_pos
      field_simp [hd_pos.ne'] at this; linarith
    have hRmax_pos : 0 < maxCritRadius P_poly := by
      have hden_pos : 0 < 4 * (4 * (2 * ((d : ℝ) * dualSmaleD0 P_poly)) ^ (1 / ((d - 1 : ℕ) : ℝ))) ^ (25 * ((d : ℝ) * dualSmaleD0 P_poly) ^ 2) := by
        positivity
      have h1 : 0 < (d : ℝ) / maxCritRadius P_poly := lt_of_lt_of_le (div_pos one_pos hden_pos) hscale_lo
      by_contra hle; push_neg at hle
      rcases eq_or_lt_of_le hle with h0 | hneg
      · rw [h0, div_zero] at h1; exact lt_irrefl 0 h1
      · exact not_lt_of_ge (div_nonpos_of_nonneg_of_nonpos hd_pos.le hneg.le) h1
    have hRmax_lo : c_lo * (d : ℝ) ≤ maxCritRadius P_poly := by
      dsimp [c_lo]; rw [one_div, inv_mul_eq_div, div_le_iff₀ (by linarith)]
      have h1 : (d : ℝ) ≤ ((d : ℝ) * dualSmaleD0 P_poly) * maxCritRadius P_poly := (div_le_iff₀ hRmax_pos).mp hscale_hi
      have h2 : ((d : ℝ) * dualSmaleD0 P_poly) * maxCritRadius P_poly ≤ J * maxCritRadius P_poly :=
        mul_le_mul_of_nonneg_right hD hRmax_pos.le
      linarith
    have hRmax_hi : maxCritRadius P_poly ≤ c_hi * (d : ℝ) := by
      set Xv := (d : ℝ) * dualSmaleD0 P_poly
      set K := 4 * (2 * Xv) ^ (1 / ((d - 1 : ℕ) : ℝ))
      have hXv_pos : 0 < Xv := hX_pos_top
      have hK_le : K ≤ 8 * J := by
        dsimp [K]
        have h2X_le : 2 * Xv ≤ 2 * J := by linarith
        have h1n_le1 : 1 / ((d - 1 : ℕ) : ℝ) ≤ 1 := by
          rw [div_le_one (Nat.cast_pos.mpr (by omega))]; exact_mod_cast (show 1 ≤ d - 1 by omega)
        have hrpow_le : (2 * Xv) ^ (1 / ((d - 1 : ℕ) : ℝ)) ≤ 2 * J := by
          by_cases h2X1 : 1 ≤ 2 * Xv
          · exact (Real.rpow_le_rpow_of_exponent_le h2X1 h1n_le1).trans (by rw [Real.rpow_one]; exact h2X_le)
          · push_neg at h2X1
            have h1 : (2 * Xv) ^ (1 / ((d - 1 : ℕ) : ℝ)) ≤ 1 :=
              Real.rpow_le_one (by positivity) h2X1.le (by positivity)
            linarith
        linarith
      have hK_ge1 : 1 ≤ K := by
        have hlin := thm_1_3_linear_bound_unconditional d hd2 P_poly hP.1 0 (by rw [hP.2.2]; exact one_ne_zero)
        change 2 / (5 * (d : ℝ)) < dualSmaleD0 P_poly at hlin
        have hXv_ge : 2 / 5 < Xv := by
          have hmul := mul_lt_mul_of_pos_left hlin hd_pos
          have hrew : (d : ℝ) * (2 / (5 * (d : ℝ))) = 2 / 5 := by field_simp [hd_pos.ne']
          rw [hrew] at hmul
          exact hmul
        have h1n_le1 : 1 / ((d - 1 : ℕ) : ℝ) ≤ 1 := by
          rw [div_le_one (Nat.cast_pos.mpr (by omega))]; exact_mod_cast (show 1 ≤ d - 1 by omega)
        have h2X_ge : (4 / 5 : ℝ) ≤ (2 * Xv) ^ (1 / ((d - 1 : ℕ) : ℝ)) := by
          by_cases h2X1 : 1 ≤ 2 * Xv
          · exact le_trans (by norm_num) (Real.one_le_rpow h2X1 (by positivity))
          · push_neg at h2X1
            have h1 : (4 / 5 : ℝ) ^ (1 : ℝ) ≤ (2 * Xv) ^ (1 : ℝ) := by simp; linarith
            exact le_trans (by simpa using h1) (Real.rpow_le_rpow_of_exponent_ge (by positivity) h2X1.le h1n_le1)
        dsimp [K]; linarith
      have hpow_le : K ^ (25 * Xv ^ 2) ≤ (8 * J) ^ (25 * J ^ 2) := by
        have hsq : Xv ^ 2 ≤ J ^ 2 := sq_le_sq' (by linarith) hD
        calc K ^ (25 * Xv ^ 2) ≤ (8 * J) ^ (25 * Xv ^ 2) := Real.rpow_le_rpow (by linarith) hK_le (by positivity)
          _ ≤ (8 * J) ^ (25 * J ^ 2) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have h1 : maxCritRadius P_poly ≤ (d : ℝ) * (4 * K ^ (25 * Xv ^ 2)) := by
        have hdiv := (div_le_div_iff₀ (by positivity : (0 : ℝ) < 4 * K ^ (25 * Xv ^ 2)) hRmax_pos).mp hscale_lo
        linarith
      have h2 : 4 * K ^ (25 * Xv ^ 2) ≤ c_hi := by
        dsimp [c_hi]; exact mul_le_mul_of_nonneg_left hpow_le (by norm_num)
      exact h1.trans ((mul_le_mul_of_nonneg_left h2 hd_pos.le).trans (le_of_eq (mul_comm _ _)))
    refine hsqrt_cnt d hd2 P_poly hP hRmax_lo hRmax_hi (fun c hc => ?_) (fun s hs => ?_)
    · have hP'_ne : P_poly.derivative ≠ 0 := by
        intro hz; have := congrArg (fun q : ℂ[X] => q.eval 0) hz; simp [hP.2.2] at this
      exact first_inverse_crit_ge_quarter hP hinv ((Polynomial.mem_roots hP'_ne).mp hc)
    · have hrt := prop_3_2_radial_tail d hd2 P_poly hP s hs
      have ht := hrt.1.trans hrt.2
      have hX_pos : 0 < (d : ℝ) * dualSmaleD0 P_poly := hX_pos_top
      have hlog_le : Real.log ((d : ℝ) * dualSmaleD0 P_poly / ((d : ℝ) * s)) ≤ Real.log (J / ((d : ℝ) * s)) :=
        Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hD (by positivity))
      linarith
  have hcrit_small : ∀ c ∈ Metric.ball (0 : ℂ) (2 * R), P_poly.derivative.eval c = 0 → ‖P_poly.eval c‖ ≤ a / 50 := by
    intro c hcB hcQ
    have hD_ge := (dualSmaleD_attained d hd2 P_poly hP.1 0 (by rw [hP.2.2]; exact one_ne_zero)).2.2.2.2 c hcQ
    have hsec : ‖P_poly.eval c‖ / ‖c‖ ≤ dualSmaleD0 P_poly := by
      simpa [secantRatio, hP.2.1, hP.2.2, dualSmaleD0] using hD_ge
    have hc_pos : 0 < ‖c‖ := lt_of_lt_of_le (by norm_num) (first_inverse_crit_ge_quarter hP hinv hcQ)
    have h1 : ‖P_poly.eval c‖ ≤ dualSmaleD0 P_poly * ‖c‖ := (div_le_iff₀ hc_pos).mp hsec
    have h2 : ‖c‖ < 2 * R := mem_ball_zero_iff.mp hcB
    have h3 : (d : ℝ) * ‖P_poly.eval c‖ ≤ J * (2 * R) :=
      calc (d : ℝ) * ‖P_poly.eval c‖ ≤ (d : ℝ) * (dualSmaleD0 P_poly * ‖c‖) := mul_le_mul_of_nonneg_left h1 hd_pos.le
        _ = ((d : ℝ) * dualSmaleD0 P_poly) * ‖c‖ := by ring
        _ ≤ J * (2 * R) := mul_le_mul hD h2.le (norm_nonneg _) (by linarith)
    have h4 : 2 * R ≤ a * (d : ℝ) / (50 * (J + 1)) := by
      have hrew : 2 * (a * (d : ℝ) / (100 * (J + 1))) = a * (d : ℝ) / (50 * (J + 1)) := by
        field_simp [show (J + 1 : ℝ) ≠ 0 by linarith]; ring
      linarith
    have h5 : J * (a * (d : ℝ) / (50 * (J + 1))) ≤ (d : ℝ) * (a / 50) := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      have hle : J * (a * (d : ℝ)) ≤ (J + 1) * (a * (d : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have hrew : (d : ℝ) * (a / 50) * (50 * (J + 1)) = (J + 1) * (a * (d : ℝ)) := by ring
      linarith
    have h6 : (d : ℝ) * ‖P_poly.eval c‖ ≤ (d : ℝ) * (a / 50) :=
      h3.trans ((mul_le_mul_of_nonneg_left h4 (by linarith)).trans h5)
    exact le_of_mul_le_mul_left h6 hd_pos
  have hlog32_lt : 5 * Real.sqrt 2 * Real.log 32 + 1 < 30 := by
    have hrt2 : Real.sqrt 2 ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hlog32 : Real.log 32 ≤ 7 / 2 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have he1 : (271 / 100 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have he7 : (32 : ℝ) ^ 2 < Real.exp 7 := by
        have hp : (271 / 100 : ℝ) ^ 7 < (Real.exp 1) ^ 7 := pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
        have hnum : (32 : ℝ) ^ 2 < (271 / 100 : ℝ) ^ 7 := by norm_num
        rw [← Real.exp_nat_mul] at hp
        simpa using hnum.trans hp
      have hsq : Real.exp 7 = (Real.exp (7 / 2 : ℝ)) ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
      rw [hsq] at he7
      exact le_of_lt ((sq_lt_sq₀ (by norm_num) (Real.exp_pos _).le).mp he7)
    have hmul : 5 * Real.sqrt 2 * Real.log 32 ≤ 5 * (3 / 2) * (7 / 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hrt2 (by norm_num)) hlog32 (Real.log_nonneg (by norm_num)) (by norm_num)
    linarith
  have hcrit_sep : ∀ (v : ℂ), a ≤ ‖v‖ → ∀ c ∈ Metric.ball (0 : ℂ) (2 * R), P_poly.derivative.eval c = 0 →
      (5 * Real.sqrt 2 * Real.log 32 + 1) * m < ‖P_poly.eval c - v‖ := by
    intro v hva c hcB hcQ
    have htri := norm_sub_norm_le v (P_poly.eval c)
    rw [norm_sub_rev] at htri
    have hPc := hcrit_small c hcB hcQ
    have h1 : 49 * a / 50 ≤ ‖P_poly.eval c - v‖ := by linarith
    have hm_pos' : 0 < m := by dsimp [m]; positivity
    have h2 : (5 * Real.sqrt 2 * Real.log 32 + 1) * m < 30 * (a / 1000) :=
      lt_of_lt_of_le (mul_lt_mul_of_pos_right hlog32_lt hm_pos') (mul_le_mul_of_nonneg_left hm_le_a (by norm_num))
    linarith
  let F_P : ℂ → ℂ := fun z =>
    ((2 / a ^ 4 : ℝ) : ℂ) * P_poly.derivative.eval z * (P_poly.eval z - v₁) ^ 2 * (P_poly.eval z - v₂) ^ 2
  let P_ph : ℂ → ℝ := fun z => max (Real.log ‖F_P z‖) 0
  have hFP_diff : DifferentiableOn ℂ F_P (Metric.ball 0 (2 * R)) :=
    ((((differentiable_const _).mul P_poly.derivative.differentiable).mul
      ((P_poly.differentiable.sub (differentiable_const v₁)).pow 2)).mul
      ((P_poly.differentiable.sub (differentiable_const v₂)).pow 2)).differentiableOn
  have hP_ph : IsSubharmonicPhase P_ph 0 (2 * R) := isSubharmonicPhase_log_norm_pos hFP_diff
  have hP_at0 : Real.log 2 ≤ P_ph 0 := by
    refine le_max_left _ _ |> le_trans ?_
    apply Real.log_le_log (by norm_num)
    dsimp [F_P]
    rw [hP.2.1, hP.2.2, mul_one, zero_sub, zero_sub, norm_mul, norm_mul, norm_pow, norm_pow,
      norm_neg, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h1 : a ^ 2 ≤ ‖v₁‖ ^ 2 := pow_le_pow_left₀ ha.le hv1_a 2
    have h2 : a ^ 2 ≤ ‖v₂‖ ^ 2 := pow_le_pow_left₀ ha.le hv2_a 2
    have h3 : a ^ 4 ≤ ‖v₁‖ ^ 2 * ‖v₂‖ ^ 2 := by
      rw [show a ^ 4 = a ^ 2 * a ^ 2 by ring]
      exact mul_le_mul h1 h2 (sq_nonneg a) (sq_nonneg _)
    have h4 : (2 / a ^ 4) * a ^ 4 = 2 := by field_simp [ha.ne']
    have h5 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 2 / a ^ 4 by positivity)
    linarith
  have hP_pos0 : 0 < P_ph 0 := lt_of_lt_of_le (Real.log_pos (by norm_num)) hP_at0
  have hv1_le_V : ‖v₁‖ ≤ Vmax := by
    rw [hv1]; calc ‖w₁ + (t₁ : ℂ) * e₁‖ ≤ ‖w₁‖ + ‖(t₁ : ℂ) * e₁‖ := norm_add_le _ _
      _ = ‖w₁‖ + t₁ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), he1, mul_one]
      _ ≤ B + t_hi := by linarith
  have hv2_le_V : ‖v₂‖ ≤ Vmax := by
    rw [hv2]; calc ‖w₂ + (t₂ : ℂ) * e₂‖ ≤ ‖w₂‖ + ‖(t₂ : ℂ) * e₂‖ := norm_add_le _ _
      _ = ‖w₂‖ + t₂ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), he2, mul_one]
      _ ≤ B + t_hi := by linarith
  have hv12_le : ‖v₁ - v₂‖ ≤ 2 * Vmax := (norm_sub_le v₁ v₂).trans (by linarith)
  have hH1_disj_P : ∀ z ∈ Metric.ball (0 : ℂ) (2 * R), P_ph z * coalescenceH P_poly w₁ e₁ t₁ T φ₁ z = 0 := by
    intro z _
    by_cases hHpos : 0 < coalescenceH P_poly w₁ e₁ t₁ T φ₁ z
    · dsimp [coalescenceH] at hHpos
      split_ifs at hHpos with hzU
      · rcases hzU with ⟨ξ, hξ, rfl⟩
        have hξ_eq : (P_poly.eval (φ₁ ξ) - w₁) / (t₁ : ℂ) = ξ := by
          rw [hφ1_inv ξ hξ, add_sub_cancel_left, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (by linarith))]
        rw [hξ_eq] at hHpos
        have hgt : T < ((e₁ + ξ) / (e₁ - ξ)).re := by linarith [(lt_max_iff.mp hHpos).resolve_right (lt_irrefl 0)]
        have hT1 : 16 * t₁ / δ < T := by
          have : 16 * t₁ / δ ≤ 16 * t_hi / δ := div_le_div_of_nonneg_right (by linarith) hδ.le
          exact lt_of_le_of_lt this (lt_of_lt_of_le (by linarith) (le_max_left _ _))
        have hT2 : (32 * t₁ ^ 2 * ‖P_poly.derivative.eval (φ₁ 0)‖ * (‖v₁ - v₂‖ + δ) ^ 2) / a ^ 4 < T := by
          have hnum : 32 * t₁ ^ 2 * ‖P_poly.derivative.eval (φ₁ 0)‖ * (‖v₁ - v₂‖ + δ) ^ 2 ≤
              32 * t_hi ^ 2 * Q_hi * (2 * Vmax + δ) ^ 2 := by
            have ht2 : t₁ ^ 2 ≤ t_hi ^ 2 := pow_le_pow_left₀ (by linarith) ht1_hi 2
            have hv2' : (‖v₁ - v₂‖ + δ) ^ 2 ≤ (2 * Vmax + δ) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
            have hQhi_nn : 0 ≤ Q_hi := (lt_of_lt_of_le hQ_lo hQ_hi).le
            exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left ht2 (by norm_num)) hQ1_hi (norm_nonneg _) (by positivity))
              hv2' (by positivity) (by positivity)
          have hdiv := div_le_div_of_nonneg_right hnum (by positivity : 0 ≤ a ^ 4)
          exact lt_of_le_of_lt hdiv (lt_of_lt_of_le (by linarith) (le_max_right _ _))
        have hbd := (coalescence_H_disjoint_P (by linarith) ha hδ he1 hv1 hφ1_diff hφ1_inj hφ1_inv hT_pos hT1 hT2 hξ hgt).2
        have hP0 : P_ph (φ₁ ξ) = 0 := by
          dsimp [P_ph, F_P]
          by_cases h0 : ‖((2 / a ^ 4 : ℝ) : ℂ) * P_poly.derivative.eval (φ₁ ξ) *
              (P_poly.eval (φ₁ ξ) - v₁) ^ 2 * (P_poly.eval (φ₁ ξ) - v₂) ^ 2‖ = 0
          · simp only [h0, Real.log_zero, max_self]
          · exact max_eq_right (Real.log_nonpos (norm_nonneg _) hbd)
        rw [hP0, zero_mul]
      · exact (lt_irrefl 0 hHpos).elim
    · have hH0 : coalescenceH P_poly w₁ e₁ t₁ T φ₁ z = 0 := le_antisymm (not_lt.mp hHpos)
        (by dsimp [coalescenceH]; split_ifs <;> [exact le_max_right _ _; exact le_rfl])
      rw [hH0, mul_zero]
  have hH2_disj_P : ∀ z ∈ Metric.ball (0 : ℂ) (2 * R), P_ph z * coalescenceH P_poly w₂ e₂ t₂ T φ₂ z = 0 := by
    intro z _
    by_cases hHpos : 0 < coalescenceH P_poly w₂ e₂ t₂ T φ₂ z
    · dsimp [coalescenceH] at hHpos
      split_ifs at hHpos with hzU
      · rcases hzU with ⟨ξ, hξ, rfl⟩
        have hξ_eq : (P_poly.eval (φ₂ ξ) - w₂) / (t₂ : ℂ) = ξ := by
          rw [hφ2_inv ξ hξ, add_sub_cancel_left, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (by linarith))]
        rw [hξ_eq] at hHpos
        have hgt : T < ((e₂ + ξ) / (e₂ - ξ)).re := by linarith [(lt_max_iff.mp hHpos).resolve_right (lt_irrefl 0)]
        have hT1 : 16 * t₂ / δ < T := by
          have : 16 * t₂ / δ ≤ 16 * t_hi / δ := div_le_div_of_nonneg_right (by linarith) hδ.le
          exact lt_of_le_of_lt this (lt_of_lt_of_le (by linarith) (le_max_left _ _))
        have hT2 : (32 * t₂ ^ 2 * ‖P_poly.derivative.eval (φ₂ 0)‖ * (‖v₂ - v₁‖ + δ) ^ 2) / a ^ 4 < T := by
          rw [norm_sub_rev]
          have hnum : 32 * t₂ ^ 2 * ‖P_poly.derivative.eval (φ₂ 0)‖ * (‖v₁ - v₂‖ + δ) ^ 2 ≤
              32 * t_hi ^ 2 * Q_hi * (2 * Vmax + δ) ^ 2 := by
            have ht2 : t₂ ^ 2 ≤ t_hi ^ 2 := pow_le_pow_left₀ (by linarith) ht2_hi 2
            have hv2' : (‖v₁ - v₂‖ + δ) ^ 2 ≤ (2 * Vmax + δ) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
            have hQhi_nn : 0 ≤ Q_hi := (lt_of_lt_of_le hQ_lo hQ_hi).le
            exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left ht2 (by norm_num)) hQ2_hi (norm_nonneg _) (by positivity))
              hv2' (by positivity) (by positivity)
          have hdiv := div_le_div_of_nonneg_right hnum (by positivity : 0 ≤ a ^ 4)
          exact lt_of_le_of_lt hdiv (lt_of_lt_of_le (by linarith) (le_max_right _ _))
        have hbd := (coalescence_H_disjoint_P (by linarith) ha hδ he2 hv2 hφ2_diff hφ2_inj hφ2_inv hT_pos hT1 hT2 hξ hgt).2
        have hP0 : P_ph (φ₂ ξ) = 0 := by
          dsimp [P_ph, F_P]
          have hcomm : ((2 / a ^ 4 : ℝ) : ℂ) * P_poly.derivative.eval (φ₂ ξ) *
              (P_poly.eval (φ₂ ξ) - v₁) ^ 2 * (P_poly.eval (φ₂ ξ) - v₂) ^ 2 =
              ((2 / a ^ 4 : ℝ) : ℂ) * P_poly.derivative.eval (φ₂ ξ) *
              (P_poly.eval (φ₂ ξ) - v₂) ^ 2 * (P_poly.eval (φ₂ ξ) - v₁) ^ 2 := by ring
          rw [hcomm]
          by_cases h0 : ‖((2 / a ^ 4 : ℝ) : ℂ) * P_poly.derivative.eval (φ₂ ξ) *
              (P_poly.eval (φ₂ ξ) - v₂) ^ 2 * (P_poly.eval (φ₂ ξ) - v₁) ^ 2‖ = 0
          · simp only [h0, Real.log_zero, max_self]
          · exact max_eq_right (Real.log_nonpos (norm_nonneg _) hbd)
        rw [hP0, zero_mul]
      · exact (lt_irrefl 0 hHpos).elim
    · have hH0 : coalescenceH P_poly w₂ e₂ t₂ T φ₂ z = 0 := le_antisymm (not_lt.mp hHpos)
        (by dsimp [coalescenceH]; split_ifs <;> [exact le_max_right _ _; exact le_rfl])
      rw [hH0, mul_zero]
  have hN_disj_P_gen : ∀ (vi vj : ℂ), (vi = v₁ ∧ vj = v₂) ∨ (vi = v₂ ∧ vj = v₁) →
      ∀ (h' M' : ℝ), 0 < h' → h' ≤ m / r₀ → 0 < M' → M' ≤ m →
      ∀ z : ℂ, ‖z‖ * h' ≤ M' → P_ph z * switchingPhaseN P_poly vi h' M' z = 0 := by
    intro vi vj hpair h' M' hh' hh'_le hM' hM'_le z hzh
    by_cases hNpos : 0 < switchingPhaseN P_poly vi h' M' z
    · have hbd := (switching_phase_N_bounds hh' hM' hzh rfl).1 hNpos
      have hFvi : ‖P_poly.eval z - vi‖ ≤ 1 := by nlinarith [hbd.2.2]
      have hFvj : ‖P_poly.eval z - vj‖ ≤ 2 * Vmax + 1 := by
        have htri : ‖P_poly.eval z - vj‖ ≤ ‖P_poly.eval z - vi‖ + ‖vi - vj‖ := by
          calc ‖P_poly.eval z - vj‖ = ‖(P_poly.eval z - vi) + (vi - vj)‖ := by ring_nf
            _ ≤ _ := norm_add_le _ _
        have hvij : ‖vi - vj‖ ≤ 2 * Vmax := by
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hv12_le
          · rw [norm_sub_rev]; exact hv12_le
        linarith
      have hFP_le1 : ‖F_P z‖ ≤ 1 := by
        have hFP_eq : ‖F_P z‖ = (2 / a ^ 4) * ‖P_poly.derivative.eval z‖ * ‖P_poly.eval z - vi‖ ^ 2 * ‖P_poly.eval z - vj‖ ^ 2 := by
          dsimp [F_P]
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          · rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; ring
        rw [hFP_eq]
        have h1 : (2 / a ^ 4) * ‖P_poly.derivative.eval z‖ * ‖P_poly.eval z - vi‖ ^ 2 * ‖P_poly.eval z - vj‖ ^ 2 ≤
            (2 / a ^ 4) * (m / r₀) * 1 ^ 2 * (2 * Vmax + 1) ^ 2 := by
          have hsq1 : ‖P_poly.eval z - vi‖ ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hFvi 2
          have hsq2 : ‖P_poly.eval z - vj‖ ^ 2 ≤ (2 * Vmax + 1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hFvj 2
          have hQle : ‖P_poly.derivative.eval z‖ ≤ m / r₀ := hbd.1.le.trans hh'_le
          gcongr
        have hr0_ge : 2 * m * (2 / a ^ 4) * (2 * Vmax + 1) ^ 2 ≤ r₀ := by
          dsimp [r₀]; linarith [le_trans (le_max_right (4 * (B + t_hi / Q_lo * (s_test / (1 - s_test) ^ 2)) + 1)
              (2 * m * (2 / a ^ 4) * (2 * Vmax + 1) ^ 2 + 1)) (le_max_right 1 _)]
        have h2 : (2 / a ^ 4) * (m / r₀) * 1 ^ 2 * (2 * Vmax + 1) ^ 2 ≤ 1 := by
          have hrew : (2 / a ^ 4) * (m / r₀) * 1 ^ 2 * (2 * Vmax + 1) ^ 2 =
              (m * (2 / a ^ 4) * (2 * Vmax + 1) ^ 2) / r₀ := by ring
          rw [hrew, div_le_one hr₀_pos]
          have hpos_m : 0 < m * (2 / a ^ 4) * (2 * Vmax + 1) ^ 2 := by positivity
          linarith [hr0_ge]
        exact h1.trans h2
      have hP0 : P_ph z = 0 := by
        dsimp [P_ph]; by_cases h0 : ‖F_P z‖ = 0
        · simp only [h0, Real.log_zero, max_self]
        · exact max_eq_right (Real.log_nonpos (norm_nonneg _) hFP_le1)
      rw [hP0, zero_mul]
    · have hN0 : switchingPhaseN P_poly vi h' M' z = 0 := le_antisymm (not_lt.mp hNpos)
        (by dsimp [switchingPhaseN]; split_ifs <;> [exact le_max_right _ _; exact le_rfl])
      rw [hN0, mul_zero]
  have htest_pt : ∀ (w e : ℂ) (t : ℝ) (φ : ℂ → ℂ),
      t_lo ≤ t → t ≤ t_hi → ‖e‖ = 1 → ‖φ 0‖ ≤ B → Q_lo ≤ ‖P_poly.derivative.eval (φ 0)‖ →
      DifferentiableOn ℂ φ (Metric.ball 0 1) → InjOn φ (Metric.ball 0 1) →
      (∀ ξ ∈ Metric.ball (0 : ℂ) 1, P_poly.eval (φ ξ) = w + (t : ℂ) * ξ) →
      φ ((s_test : ℂ) * e) ∈ Metric.ball (0 : ℂ) (r₀ / 4) ∧
      Real.log 2 / 2 ≤ coalescenceH P_poly w e t T φ (φ ((s_test : ℂ) * e)) := by
    intro w e t φ htlo hthi he hφB hQlo hφd hφi hφinv
    have hξ_mem : (s_test : ℂ) * e ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_test0.le, he, mul_one]; exact hs_test1
    have hd0_ne : deriv φ 0 ≠ 0 := deriv_ne_zero_of_injOn isOpen_ball hφd hφi 0 (mem_ball_self zero_lt_one)
    have hchain0 : P_poly.derivative.eval (φ 0) * deriv φ 0 = (t : ℂ) := by
      have h1 := (P_poly.hasDerivAt (φ 0)).comp 0 (hφd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasDerivAt
      have h2 : HasDerivAt (fun u : ℂ => w + (t : ℂ) * u) (t : ℂ) 0 := by simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (t : ℂ)).const_add w
      have hev : (fun u => P_poly.eval (φ u)) =ᶠ[𝓝 (0 : ℂ)] fun u => w + (t : ℂ) * u :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) hφinv
      simpa [Function.comp_def] using (h1.congr_of_eventuallyEq hev.symm).unique h2
    have hd0_le : ‖deriv φ 0‖ ≤ t_hi / Q_lo := by
      have ht_nn : 0 ≤ t := (lt_of_lt_of_le ht_lo htlo).le
      have h1 : ‖P_poly.derivative.eval (φ 0)‖ * ‖deriv φ 0‖ = t := by
        have := congrArg norm hchain0
        simpa [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_nn] using this
      rw [le_div_iff₀ hQ_lo]
      calc ‖deriv φ 0‖ * Q_lo ≤ ‖deriv φ 0‖ * ‖P_poly.derivative.eval (φ 0)‖ := mul_le_mul_of_nonneg_left hQlo (norm_nonneg _)
        _ = t := by rw [mul_comm]; exact h1
        _ ≤ t_hi := hthi
    let g : ℂ → ℂ := fun ξ => (φ ξ - φ 0) / deriv φ 0
    have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) := (hφd.sub (differentiableOn_const _)).div_const _
    have hg_inj : InjOn g (Metric.ball 0 1) := fun z₁ hz₁ z₂ hz₂ heq =>
      hφi hz₁ hz₂ (sub_left_inj.mp ((div_left_inj' hd0_ne).mp heq))
    have hg0 : g 0 = 0 := by simp [g]
    have hdg0 : deriv g 0 = 1 := by
      have h1 := (((hφd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasDerivAt.sub_const (φ 0)).div_const (deriv φ 0)).deriv
      change deriv g 0 = 1; rw [h1, div_self hd0_ne]
    have hgr := (koebe_growth hg_diff hg_inj hg0 hdg0 hξ_mem).2
    have hξ_norm : ‖(s_test : ℂ) * e‖ = s_test := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_test0.le, he, mul_one]
    rw [hξ_norm] at hgr
    have hφ_norm : ‖φ ((s_test : ℂ) * e)‖ ≤ B + (t_hi / Q_lo) * (s_test / (1 - s_test) ^ 2) := by
      have hsub : ‖φ ((s_test : ℂ) * e) - φ 0‖ ≤ (t_hi / Q_lo) * (s_test / (1 - s_test) ^ 2) := by
        dsimp [g] at hgr; rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hd0_ne)] at hgr
        have := mul_le_mul_of_nonneg_left hd0_le (show (0 : ℝ) ≤ s_test / (1 - s_test) ^ 2 by positivity)
        linarith
      have htri : ‖φ ((s_test : ℂ) * e)‖ ≤ ‖φ 0‖ + ‖φ ((s_test : ℂ) * e) - φ 0‖ := by
        calc ‖φ ((s_test : ℂ) * e)‖ = ‖φ 0 + (φ ((s_test : ℂ) * e) - φ 0)‖ := by ring_nf
          _ ≤ _ := norm_add_le _ _
      linarith
    constructor
    · rw [mem_ball_zero_iff]
      have hr0_big : 4 * (B + (t_hi / Q_lo) * (s_test / (1 - s_test) ^ 2)) + 1 ≤ r₀ :=
        le_trans (le_max_left _ _) (le_max_right 1 _)
      linarith
    · dsimp [coalescenceH]
      rw [if_pos ⟨(s_test : ℂ) * e, hξ_mem, rfl⟩, hφinv _ hξ_mem, add_sub_cancel_left,
        mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (by linarith))]
      refine le_trans ?_ (le_max_left _ _)
      have hne : e - (s_test : ℂ) * e ≠ 0 := by
        intro h0
        have h1 : ((1 - s_test : ℝ) : ℂ) * e = 0 := by push_cast; linear_combination h0
        have h2 := congrArg norm h1
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), he, mul_one, norm_zero] at h2
        linarith
      rw [cayley_poisson_re_eq he hne, hξ_norm]
      have hden : ‖e - (s_test : ℂ) * e‖ = 1 - s_test := by
        have h1 : e - (s_test : ℂ) * e = ((1 - s_test : ℝ) : ℂ) * e := by push_cast; ring
        rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), he, mul_one]
      rw [hden]
      have hval : (1 - s_test ^ 2) / (1 - s_test) ^ 2 = 2 * T + 3 := by
        dsimp [s_test]; field_simp [show T + 2 ≠ 0 by linarith]; ring
      rw [hval]
      have hlog2 : Real.log 2 ≤ 1 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]; linarith [Real.add_one_le_exp (1 : ℝ)]
      linarith
  obtain ⟨hy1_ball, hH1_y1⟩ := htest_pt w₁ e₁ t₁ φ₁ ht1_lo ht1_hi he1 hφ1_B hQ1_lo hφ1_diff hφ1_inj hφ1_inv
  obtain ⟨hy2_ball, hH2_y2⟩ := htest_pt w₂ e₂ t₂ φ₂ ht2_lo ht2_hi he2 hφ2_B hQ2_lo hφ2_diff hφ2_inj hφ2_inv
  have hH1_phase : IsSubharmonicPhase (coalescenceH P_poly w₁ e₁ t₁ T φ₁) 0 (2 * R) :=
    isSubharmonicPhase_coalescenceH (by linarith) hR_pos hT_pos he1 hv1 hφ1_diff hφ1_inj hφ1_inv hφ1_end h8R_z1
      (fun c hc hQc hPv => by
        have := hcrit_sep v₁ hv1_a c hc hQc
        rw [hPv, sub_self, norm_zero] at this
        have hlog32 : 0 < Real.log 32 := Real.log_pos (by norm_num)
        have hpos : 0 < (5 * Real.sqrt 2 * Real.log 32 + 1) * m := by positivity
        linarith)
  have hH2_phase : IsSubharmonicPhase (coalescenceH P_poly w₂ e₂ t₂ T φ₂) 0 (2 * R) :=
    isSubharmonicPhase_coalescenceH (by linarith) hR_pos hT_pos he2 hv2 hφ2_diff hφ2_inj hφ2_inv hφ2_end h8R_z2
      (fun c hc hQc hPv => by
        have := hcrit_sep v₂ hv2_a c hc hQc
        rw [hPv, sub_self, norm_zero] at this
        have hlog32 : 0 < Real.log 32 := Real.log_pos (by norm_num)
        have hpos : 0 < (5 * Real.sqrt 2 * Real.log 32 + 1) * m := by positivity
        linarith)
  have hP_lo : c_min ≤ dirichletEnergy P_ph 0 r₀ :=
    lemma_4_1_a_pos_support_lower hP_ph hH1_phase hH1_disj_P hr₀_pos (by linarith)
      (mem_ball_self (by positivity)) (by have : 0 < Real.log 2 := Real.log_pos (by norm_num); positivity)
      (by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]) hy1_ball
      (lt_of_lt_of_le (by have : 0 < Real.log 2 := Real.log_pos (by norm_num); positivity) hH1_y1)
  have hH1_lo : c_min ≤ dirichletEnergy (coalescenceH P_poly w₁ e₁ t₁ T φ₁) 0 r₀ :=
    lemma_4_1_a_pos_support_lower hH1_phase hP_ph (fun z hz => by rw [mul_comm]; exact hH1_disj_P z hz)
      hr₀_pos (by linarith) hy1_ball (by have : 0 < Real.log 2 := Real.log_pos (by norm_num); positivity) hH1_y1
      (mem_ball_self (by positivity)) hP_pos0
  have hH2_lo : c_min ≤ dirichletEnergy (coalescenceH P_poly w₂ e₂ t₂ T φ₂) 0 r₀ :=
    lemma_4_1_a_pos_support_lower hH2_phase hP_ph (fun z hz => by rw [mul_comm]; exact hH2_disj_P z hz)
      hr₀_pos (by linarith) hy2_ball (by have : 0 < Real.log 2 := Real.log_pos (by norm_num); positivity) hH2_y2
      (mem_ball_self (by positivity)) hP_pos0
  obtain ⟨hlog_pt, hlog_L2⟩ := poly_and_deriv_log_L2_bounds_of_sqrt_counting hd2 hP hC_cnt_pos.le hR_ge1 hcount
  have hP_hi : dirichletEnergy P_ph 0 (R / 16) ≤ K_P * (d : ℝ) * R := by
    have hcut := lemma_4_1_a_cutoff_upper hP_ph (by positivity : 0 < R / 16) (by linarith)
    have hpt : ∀ z ∈ Metric.ball (0 : ℂ) (2 * (R / 16)), P_ph z ≤ C_P_lin * Real.sqrt ((d : ℝ) * R) := by
      intro z hz
      have hz2R : z ∈ Metric.closedBall (0 : ℂ) (2 * R) :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hz)
      obtain ⟨hQlog, hPlog⟩ := hlog_pt z hz2R
      have hrt_ge1 : 1 ≤ Real.sqrt ((d : ℝ) * R) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num
        exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast (show 1 ≤ d by omega)) hR_ge1
      have hlog2R_le : Real.log (2 * R) ≤ 2 * Real.sqrt ((d : ℝ) * R) := by
        have h1 : Real.log (Real.sqrt (2 * R)) ≤ Real.sqrt (2 * R) - 1 :=
          Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by positivity))
        have h2 : Real.log (2 * R) = 2 * Real.log (Real.sqrt (2 * R)) := by
          rw [show (2 : ℝ) * Real.log (Real.sqrt (2 * R)) = ((2 : ℕ) : ℝ) * Real.log (Real.sqrt (2 * R)) by norm_num,
            ← Real.log_pow, Real.sq_sqrt (by positivity)]
        have h3 : Real.sqrt (2 * R) ≤ Real.sqrt ((d : ℝ) * R) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by exact_mod_cast hd2) hR_pos.le)
        linarith
      have hPv_le : ∀ v : ℂ, ‖v‖ ≤ Vmax → Real.log ‖P_poly.eval z - v‖ ≤ Real.log (Vmax + 2) + 2 * Real.sqrt ((d : ℝ) * R) + 40 * C_cnt * Real.sqrt ((d : ℝ) * R) := by
        intro v hvV
        by_cases h0 : ‖P_poly.eval z - v‖ = 0
        · rw [h0, Real.log_zero]; linarith [Real.log_nonneg (show 1 ≤ Vmax + 2 by linarith),
            show 0 ≤ 2 * Real.sqrt ((d : ℝ) * R) + 40 * C_cnt * Real.sqrt ((d : ℝ) * R) by positivity]
        · have htri : ‖P_poly.eval z - v‖ ≤ ‖P_poly.eval z‖ + Vmax := (norm_sub_le _ _).trans (by linarith)
          have hPnorm : ‖P_poly.eval z‖ ≤ 2 * R * Real.exp (40 * C_cnt * Real.sqrt ((d : ℝ) * R)) := by
            by_cases hP0 : ‖P_poly.eval z‖ = 0
            · rw [hP0]; positivity
            · rw [← Real.log_le_log_iff (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hP0)) (by positivity),
                Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
              exact hPlog
          have hsum_le : ‖P_poly.eval z‖ + Vmax ≤ (Vmax + 2) * (2 * R) * Real.exp (40 * C_cnt * Real.sqrt ((d : ℝ) * R)) := by
            set E_exp : ℝ := Real.exp (40 * C_cnt * Real.sqrt ((d : ℝ) * R))
            have he1 : 1 ≤ E_exp := Real.one_le_exp (by positivity)
            have h2RE : 1 ≤ (2 * R) * E_exp := one_le_mul_of_one_le_of_one_le (by linarith) he1
            have hVle : Vmax ≤ Vmax * ((2 * R) * E_exp) := by
              simpa using mul_le_mul_of_nonneg_left h2RE hVmax_pos.le
            have hadd : ‖P_poly.eval z‖ + Vmax ≤ (Vmax + 1) * (2 * R) * E_exp := by linarith
            have hstep : (Vmax + 1) * (2 * R) * E_exp ≤ (Vmax + 2) * (2 * R) * E_exp :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity)
            exact hadd.trans hstep
          have hlog := Real.log_le_log (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)) (htri.trans hsum_le)
          rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by positivity) (by positivity), Real.log_exp] at hlog
          linarith
      dsimp [P_ph]
      apply max_le _ (by positivity)
      by_cases hF0 : ‖F_P z‖ = 0
      · rw [hF0, Real.log_zero]; positivity
      · dsimp [F_P] at hF0 ⊢
        rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hF0 ⊢
        have hnz1 : ‖P_poly.derivative.eval z‖ ≠ 0 := fun h => hF0 (by simp [h])
        have hnz2 : ‖P_poly.eval z - v₁‖ ≠ 0 := fun h => hF0 (by simp [h])
        have hnz3 : ‖P_poly.eval z - v₂‖ ≠ 0 := fun h => hF0 (by simp [h])
        rw [Real.log_mul (by positivity) (pow_ne_zero 2 hnz3),
          Real.log_mul (by positivity) (pow_ne_zero 2 hnz2),
          Real.log_mul (by positivity) hnz1, Real.log_pow, Real.log_pow]
        push_cast
        have hb1 := hPv_le v₁ hv1_le_V
        have hb2 := hPv_le v₂ hv2_le_V
        have ha4 : Real.log (2 / a ^ 4) ≤ max 0 (Real.log (2 / a ^ 4)) := le_max_right _ _
        have hlin_sum : max 0 (Real.log (2 / a ^ 4)) + 4 * Real.log (Vmax + 2) + (8 + 200 * C_cnt) * Real.sqrt ((d : ℝ) * R) ≤
            C_P_lin * Real.sqrt ((d : ℝ) * R) := by
          dsimp [C_P_lin]
          have hlogV_nn : 0 ≤ Real.log (Vmax + 2) := Real.log_nonneg (by linarith)
          have hA_nn : 0 ≤ max 0 (Real.log (2 / a ^ 4)) + 4 * Real.log (Vmax + 2) :=
            add_nonneg (le_max_left _ _) (mul_nonneg (by norm_num) hlogV_nn)
          have hA_mul : max 0 (Real.log (2 / a ^ 4)) + 4 * Real.log (Vmax + 2) ≤
              (max 0 (Real.log (2 / a ^ 4)) + 4 * Real.log (Vmax + 2)) * Real.sqrt ((d : ℝ) * R) := by
            simpa using mul_le_mul_of_nonneg_left hrt_ge1 hA_nn
          have hB_mul : (8 + 200 * C_cnt) * Real.sqrt ((d : ℝ) * R) ≤ 20 * (1 + 40 * C_cnt) * Real.sqrt ((d : ℝ) * R) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
          linarith
        linarith
    have havg := discAvgSq_le_sq_of_bound hP_ph (by positivity : 0 < 2 * (R / 16)) (by linarith) (by positivity) hpt
    have hsq : (C_P_lin * Real.sqrt ((d : ℝ) * R)) ^ 2 = C_P_lin ^ 2 * ((d : ℝ) * R) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    rw [hsq] at havg
    have h1 := hcut.trans (mul_le_mul_of_nonneg_left havg (by positivity))
    dsimp [K_P]; linarith
  have hNfin_hi : ∀ v : ℂ, a ≤ ‖v‖ → dirichletEnergy (switchingPhaseN P_poly v (m / (2 * R)) m) 0 (R / 16) ≤ K_F * (d : ℝ) * R := by
    intro v hva
    have hN_ph : IsSubharmonicPhase (switchingPhaseN P_poly v (m / (2 * R)) m) 0 (2 * R) :=
      isSubharmonicPhase_switchingN (by positivity) hm_pos (by positivity)
        (by field_simp [hR_pos.ne']; linarith) (hcrit_sep v hva)
    have hcut := lemma_4_1_a_cutoff_upper hN_ph (by positivity : 0 < R / 16) (by linarith)
    rw [discAvgSq_eq_setIntegral hN_ph (by positivity : 0 < 2 * (R / 16)) (by linarith)] at hcut
    have hpt_le : ∀ z ∈ Metric.ball (0 : ℂ) (2 * (R / 16)),
        (switchingPhaseN P_poly v (m / (2 * R)) m z) ^ 2 ≤ (logNeg ‖P_poly.derivative.eval z‖) ^ 2 := by
      intro z hz
      have hN_nn : 0 ≤ switchingPhaseN P_poly v (m / (2 * R)) m z := hN_ph.nonneg z (Metric.ball_subset_ball (by linarith) hz)
      refine pow_le_pow_left₀ hN_nn ?_ 2
      by_cases hNpos : 0 < switchingPhaseN P_poly v (m / (2 * R)) m z
      · have hQ_nz : P_poly.derivative.eval z ≠ 0 := by
          intro h0; have h1 := hcrit_sep v hva z (Metric.ball_subset_ball (by linarith) hz) h0
          have h2 := (switching_phase_N_bounds (by positivity : 0 < m / (2 * R)) hm_pos
            (by
              have hz_lt : ‖z‖ < 2 * (R / 16) := mem_ball_zero_iff.mp hz
              rw [mul_div_assoc', div_le_iff₀ (by positivity)]
              exact (mul_le_mul_of_nonneg_right (show ‖z‖ ≤ 2 * R by linarith) hm_pos.le).trans (le_of_eq (mul_comm _ _))) rfl).1 hNpos
          linarith [h2.2.2]
        have hQ_pos : 0 < ‖P_poly.derivative.eval z‖ := norm_pos_iff.mpr hQ_nz
        dsimp [switchingPhaseN] at hNpos ⊢
        split_ifs at hNpos ⊢ with hZ1
        · have hZ_norm : ‖P_poly.derivative.eval z / ((m / (2 * R) : ℝ) : ℂ)‖ = ‖P_poly.derivative.eval z‖ / (m / (2 * R)) := by
            rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          rw [hZ_norm] at hZ1 ⊢
          have hPsi_nn : 0 ≤ -Real.log (‖P_poly.derivative.eval z‖ / (m / (2 * R))) + 1 - ‖P_poly.derivative.eval z‖ / (m / (2 * R)) :=
            (switchingPsi_subharmonic_bounds (div_pos hQ_pos (by positivity)) hZ1.le).1
          set S_exp : ℝ := Real.exp ((P_poly.eval z - z * P_poly.derivative.eval z - v).re / (5 * m)) +
              Real.exp (-(P_poly.eval z - z * P_poly.derivative.eval z - v).re / (5 * m)) +
              Real.exp ((P_poly.eval z - z * P_poly.derivative.eval z - v).im / (5 * m)) +
              Real.exp (-(P_poly.eval z - z * P_poly.derivative.eval z - v).im / (5 * m))
          have hsub_le : -Real.log (‖P_poly.derivative.eval z‖ / (m / (2 * R))) -
              (-Real.log (‖P_poly.derivative.eval z‖ / (m / (2 * R))) + 1 - ‖P_poly.derivative.eval z‖ / (m / (2 * R))) / 32 * S_exp ≤
              -Real.log (‖P_poly.derivative.eval z‖ / (m / (2 * R))) := by
            have hS_nn : 0 ≤ S_exp := by dsimp [S_exp]; positivity
            have hterm_nn : 0 ≤ (-Real.log (‖P_poly.derivative.eval z‖ / (m / (2 * R))) + 1 - ‖P_poly.derivative.eval z‖ / (m / (2 * R))) / 32 * S_exp :=
              mul_nonneg (div_nonneg hPsi_nn (by norm_num)) hS_nn
            linarith
          have hlog_le : -Real.log (‖P_poly.derivative.eval z‖ / (m / (2 * R))) ≤ -Real.log ‖P_poly.derivative.eval z‖ := by
            rw [Real.log_div hQ_pos.ne' (by positivity)]
            have hm_lt1 : m / (2 * R) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
            linarith [Real.log_nonpos (by positivity) hm_lt1]
          dsimp only [logNeg]
          change max (-Real.log (‖P_poly.derivative.eval z‖ / (m / (2 * R))) -
              (-Real.log (‖P_poly.derivative.eval z‖ / (m / (2 * R))) + 1 - ‖P_poly.derivative.eval z‖ / (m / (2 * R))) / 32 * S_exp) 0 ≤
              max 0 (-Real.log ‖P_poly.derivative.eval z‖)
          exact max_le ((hsub_le.trans hlog_le).trans (le_max_right 0 _)) (le_max_left _ _)
        · exact (lt_irrefl 0 hNpos).elim
      · dsimp only [logNeg]; linarith [le_max_left 0 (-Real.log ‖P_poly.derivative.eval z‖)]
    have hL2 := hlog_L2 (2 * (R / 16)) (by linarith) (by linarith)
    have hint_N : IntegrableOn (fun z => (switchingPhaseN P_poly v (m / (2 * R)) m z) ^ 2)
        (Metric.ball (0 : ℂ) (2 * (R / 16))) volume :=
      ((hN_ph.continuousOn.mono (closedBall_subset_ball (by linarith))).pow 2).integrableOn_compact
        (isCompact_closedBall 0 _) |>.mono_set ball_subset_closedBall
    have hint_logNeg : IntegrableOn (fun z => (logNeg ‖P_poly.derivative.eval z‖) ^ 2)
        (Metric.ball (0 : ℂ) (2 * (R / 16))) volume := by
      have hP'_ne : P_poly.derivative ≠ 0 := by
        intro hz; have := congrArg (fun q : ℂ[X] => q.eval 0) hz; simp [hP.2.2] at this
      have hsp : P_poly.derivative.Splits := IsAlgClosed.splits _
      let a_lead : ℂ := P_poly.derivative.leadingCoeff
      have ha_ne : a_lead ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP'_ne
      have hmeas : AEStronglyMeasurable (fun z => (logNeg ‖P_poly.derivative.eval z‖) ^ 2)
          (volume.restrict (Metric.ball (0 : ℂ) (2 * (R / 16)))) := by
        unfold logNeg
        exact ((measurable_const.max (Real.measurable_log.comp
          (continuous_norm.comp P_poly.derivative.continuous).measurable).neg).pow_const 2).aestronglyMeasurable
      have hpt_dom : ∀ z : ℂ, logNeg ‖P_poly.derivative.eval z‖ ≤
          logNeg ‖a_lead‖ + ((criticalCopies P_poly).map (fun c => logPos (1 / ‖z - c‖))).sum := by
        intro z
        by_cases hQz0 : P_poly.derivative.eval z = 0
        · simp [hQz0, logNeg]; exact add_nonneg (le_max_left _ _) (Multiset.sum_nonneg fun x hx => by
            rcases Multiset.mem_map.mp hx with ⟨_, _, rfl⟩; exact le_max_left _ _)
        · have heval : P_poly.derivative.eval z = a_lead * ((criticalCopies P_poly).map (fun c => z - c)).prod := by
            have h := congr_arg (fun q : ℂ[X] => q.eval z) hsp.eq_prod_roots
            simpa [a_lead, criticalCopies, Polynomial.eval_mul, Polynomial.eval_multiset_prod,
              Multiset.map_map, Function.comp_def] using h
          have hprod_ne : ((criticalCopies P_poly).map (fun c => z - c)).prod ≠ 0 := by
            intro h0; apply hQz0; rw [heval]; simp [criticalCopies] at h0 ⊢; exact Or.inr h0
          have hind : ∀ M : Multiset ℂ, (M.map (fun c => z - c)).prod ≠ 0 →
              -Real.log ‖(M.map (fun c => z - c)).prod‖ ≤ (M.map (fun c => logPos (1 / ‖z - c‖))).sum := by
            intro M; induction M using Multiset.induction_on with
            | empty => intro _; simp
            | cons b M ih =>
              intro hne; simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, norm_mul] at hne ⊢
              have hb : z - b ≠ 0 := left_ne_zero_of_mul hne
              have hM : (M.map (fun c => z - c)).prod ≠ 0 := right_ne_zero_of_mul hne
              rw [Real.log_mul (norm_pos_iff.mpr hb).ne' (norm_pos_iff.mpr hM).ne']
              have h1 : -Real.log ‖z - b‖ = Real.log (1 / ‖z - b‖) := by
                rw [Real.log_div one_ne_zero (norm_pos_iff.mpr hb).ne', Real.log_one, zero_sub]
              have hle_pos : Real.log (1 / ‖z - b‖) ≤ logPos (1 / ‖z - b‖) := le_max_right 0 _
              linarith [h1, ih hM, hle_pos]
          have hsum := hind (criticalCopies P_poly) hprod_ne
          have hlog : -Real.log ‖P_poly.derivative.eval z‖ = -Real.log ‖a_lead‖ + -Real.log ‖((criticalCopies P_poly).map (fun c => z - c)).prod‖ := by
            rw [heval, norm_mul, Real.log_mul (norm_pos_iff.mpr ha_ne).ne' (norm_pos_iff.mpr hprod_ne).ne']; ring
          dsimp only [logNeg]
          exact max_le (add_nonneg (le_max_left _ _) (Multiset.sum_nonneg fun x hx => by
            rcases Multiset.mem_map.mp hx with ⟨_, _, rfl⟩; exact le_max_left _ _))
            (by linarith [le_max_right 0 (-Real.log ‖a_lead‖)])
      have hlp_single : ∀ c : ℂ, MemLp (fun z => logPos (1 / ‖z - c‖)) 2
          (volume.restrict (Metric.ball (0 : ℂ) (2 * (R / 16)))) := by
        intro c
        have hmeas_c : Measurable (fun z : ℂ => logPos (1 / ‖z - c‖)) := by
          unfold logPos
          exact measurable_const.max (Real.measurable_log.comp
            (measurable_const.div (continuous_norm.comp (continuous_id.sub continuous_const)).measurable))
        rw [memLp_two_iff_integrable_sq hmeas_c.aestronglyMeasurable]
        have hdom : ∀ z : ℂ, (logPos (1 / ‖z - c‖)) ^ 2 ≤ 16 * (Metric.ball c 1).indicator (fun w => ‖w - c‖ ^ (-(1 / 2 : ℝ))) z := by
          intro z; by_cases hz : z ∈ Metric.ball c 1
          · rw [Set.indicator_of_mem hz]
            by_cases hzc : z = c
            · simp [hzc, logPos]
            · have hpos : 0 < ‖z - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzc)
              have hlt : ‖z - c‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hz
              have hu1 : 1 ≤ 1 / ‖z - c‖ := (one_le_div hpos).mpr hlt.le
              have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (div_pos one_pos hpos) (1 / 4 : ℝ))
              rw [Real.log_rpow (div_pos one_pos hpos)] at h1
              have hsq := pow_le_pow_left₀ (Real.log_nonneg hu1) (show Real.log (1 / ‖z - c‖) ≤ 4 * (1 / ‖z - c‖) ^ (1 / 4 : ℝ) by linarith) 2
              rw [mul_pow, ← Real.rpow_natCast ((1 / ‖z - c‖) ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul (by positivity)] at hsq
              have hexp : (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 := by norm_num
              rw [hexp, show (4 : ℝ) ^ 2 = 16 by norm_num, one_div, Real.inv_rpow hpos.le, ← Real.rpow_neg hpos.le] at hsq
              dsimp only [logPos]; rw [max_eq_right (Real.log_nonneg hu1), one_div]; exact hsq
          · rw [Set.indicator_of_notMem hz, mul_zero]
            have hge : 1 ≤ ‖z - c‖ := not_lt.mp (by simpa [mem_ball, dist_eq_norm] using hz)
            dsimp only [logPos]
            rw [max_eq_left (Real.log_nonpos (by positivity) ((div_le_one (by linarith)).mpr hge))]
            norm_num
        have hc_ind : Integrable (fun w : ℂ => (Metric.ball c 1).indicator (fun z : ℂ => ‖z - c‖ ^ (-(1 / 2 : ℝ))) w) volume := by
          have h0 : IntegrableOn (fun w : ℂ => ‖w‖ ^ (-(1 / 2 : ℝ))) (Metric.ball (0 : ℂ) 1) volume := by
            refine ⟨(continuous_norm.measurable.pow_const _).aestronglyMeasurable, ?_⟩
            rw [HasFiniteIntegral, ← lintegral_indicator isOpen_ball.measurableSet, ← Complex.lintegral_comp_polarCoord_symm]
            have hle : (∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 *
                (Metric.ball (0 : ℂ) 1).indicator (fun w => ‖‖w‖ ^ (-(1 / 2 : ℝ))‖ₑ) (Complex.polarCoord.symm p)) ≤
                ENNReal.ofReal (2 * Real.pi) := by
              have hpt : ∀ p ∈ polarCoord.target, ENNReal.ofReal p.1 *
                  (Metric.ball (0 : ℂ) 1).indicator (fun w => ‖‖w‖ ^ (-(1 / 2 : ℝ))‖ₑ) (Complex.polarCoord.symm p) ≤
                  (Set.Ioo 0 1 ×ˢ Set.Ioo (-Real.pi) Real.pi).indicator (fun _ => 1) p := by
                rintro ⟨ρ, θ⟩ ⟨hρ0, hθ⟩
                have hnorm : ‖Complex.polarCoord.symm (ρ, θ)‖ = ρ := by rw [Complex.norm_polarCoord_symm, abs_of_pos hρ0]
                by_cases hρ1 : ρ < 1
                · have h1 : Complex.polarCoord.symm (ρ, θ) ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hnorm]; exact hρ1
                  have h2 : (ρ, θ) ∈ Set.Ioo 0 1 ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨⟨hρ0, hρ1⟩, hθ⟩
                  rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, hnorm,
                    Real.enorm_eq_ofReal (Real.rpow_nonneg hρ0.le _), ← ENNReal.ofReal_mul hρ0.le, ← ENNReal.ofReal_one]
                  apply ENNReal.ofReal_le_ofReal
                  have hmul_ρ : ρ * ρ ^ (-(1 / 2 : ℝ)) = ρ ^ (1 / 2 : ℝ) :=
                    calc ρ * ρ ^ (-(1 / 2 : ℝ)) = ρ ^ (1 : ℝ) * ρ ^ (-(1 / 2 : ℝ)) := by rw [Real.rpow_one]
                      _ = ρ ^ ((1 : ℝ) + -(1 / 2 : ℝ)) := (Real.rpow_add hρ0 _ _).symm
                      _ = ρ ^ (1 / 2 : ℝ) := by norm_num
                  rw [hmul_ρ]; exact Real.rpow_le_one hρ0.le hρ1.le (by norm_num)
                · have h1 : Complex.polarCoord.symm (ρ, θ) ∉ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hnorm]; exact hρ1
                  rw [Set.indicator_of_notMem h1, mul_zero]; exact bot_le
              refine (setLIntegral_mono' (measurableSet_Ioi.prod measurableSet_Ioo) hpt).trans ?_
              rw [setLIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
                Set.inter_eq_left.mpr (Set.prod_mono (fun _ h => h.1) Subset.rfl),
                setLIntegral_const, one_mul, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
                sub_zero, sub_neg_eq_add, ← two_mul, ENNReal.ofReal_one, one_mul]
            exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top
          have h0_ind : Integrable ((Metric.ball (0 : ℂ) 1).indicator (fun w : ℂ => ‖w‖ ^ (-(1 / 2 : ℝ)))) volume :=
            h0.integrable_indicator isOpen_ball.measurableSet
          refine (h0_ind.comp_sub_right c).congr (Eventually.of_forall fun w => ?_)
          by_cases hw : w ∈ Metric.ball c 1
          · have hw0 : w - c ∈ Metric.ball (0 : ℂ) 1 := by simpa [mem_ball, dist_eq_norm] using hw
            simp [Set.indicator_of_mem hw, Set.indicator_of_mem hw0]
          · have hw0 : w - c ∉ Metric.ball (0 : ℂ) 1 := by simpa [mem_ball, dist_eq_norm] using hw
            simp [Set.indicator_of_notMem hw, Set.indicator_of_notMem hw0]
        exact (hc_ind.const_mul 16).integrableOn.mono'
          (hmeas_c.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun z => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hdom z)
      haveI : IsFiniteMeasure (volume.restrict (Metric.ball (0 : ℂ) (2 * (R / 16)))) :=
        ⟨by rw [Measure.restrict_apply_univ, Complex.volume_ball]; exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) ENNReal.coe_lt_top⟩
      have hsum_lp : MemLp (fun z => logNeg ‖a_lead‖ + ((criticalCopies P_poly).map (fun c => logPos (1 / ‖z - c‖))).sum) 2
          (volume.restrict (Metric.ball (0 : ℂ) (2 * (R / 16)))) := by
        refine (memLp_const _).add ?_
        have hind : ∀ M : Multiset ℂ, MemLp (fun z => (M.map (fun c => logPos (1 / ‖z - c‖))).sum) 2
            (volume.restrict (Metric.ball (0 : ℂ) (2 * (R / 16)))) := by
          intro M; induction M using Multiset.induction_on with
          | empty => simpa using (memLp_const (0 : ℝ))
          | cons b M ih =>
            have hadd : MemLp ((fun z => logPos (1 / ‖z - b‖)) + fun z => (M.map (fun c => logPos (1 / ‖z - c‖))).sum) 2
                (volume.restrict (Metric.ball (0 : ℂ) (2 * (R / 16)))) := (hlp_single b).add ih
            have heq : (fun z => ((b ::ₘ M).map (fun c => logPos (1 / ‖z - c‖))).sum) =
                ((fun z => logPos (1 / ‖z - b‖)) + fun z => (M.map (fun c => logPos (1 / ‖z - c‖))).sum) := by
              funext z; simp [Pi.add_apply]
            rw [heq]; exact hadd
        exact hind _
      have hrhs_int := (memLp_two_iff_integrable_sq hsum_lp.aestronglyMeasurable).mp hsum_lp
      exact hrhs_int.mono' hmeas (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (le_max_left _ _) (hpt_dom z) 2)
    have hmono := setIntegral_mono_on hint_N hint_logNeg isOpen_ball.measurableSet hpt_le
    have hmul := mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr (by positivity : 0 ≤ Real.pi * (2 * (R / 16)) ^ 2))
    have h1 := hcut.trans (mul_le_mul_of_nonneg_left (hmul.trans hL2) (by positivity))
    dsimp [K_F]; linarith
  have hX_m0 : (5 * Real.sqrt 2 * Real.log 32 + 1) * (m / 100) + m / 4 ≤ m := by
    have := mul_le_mul_of_nonneg_right hlog32_lt.le (show (0 : ℝ) ≤ m / 100 by positivity)
    linarith
  have hd2_big_R : (m / 100) / ((d : ℝ) ^ 2) ≤ (m / (4 * R)) * r₀ := by
    refine hd2_big.trans (mul_le_mul_of_nonneg_right ?_ hr₀_pos.le)
    exact div_le_div_of_nonneg_left hm_pos.le (by positivity) (by linarith)
  obtain ⟨S₁, hS1E0, hS1E1, hS1E2, _, hS1_disjP, hS1_supp⟩ :=
    coalescence_build_side_schedule hd3 hP (by linarith) hR_ge1 hT_pos ha hm_pos hr₀_pos hR_small
      he1 hv1 hφ1_diff hφ1_inj hφ1_inv hφ1_end h8R_z1 (hcrit_sep v₁ hv1_a)
      hP_ph hP_pos0 hH1_disj_P
      (fun h' M' hh' hh'_le hM' hM'_le z _ hzh => hN_disj_P_gen v₁ v₂ (Or.inl ⟨rfl, rfl⟩) h' M' hh'
        (hh'_le.trans (div_le_div_of_nonneg_left hm_pos.le hr₀_pos (by linarith))) hM' hM'_le z hzh)
      (fun S₁ hS1_r0 _ z hz => hN_disj_P_gen v₁ v₂ (Or.inl ⟨rfl, rfl⟩) ((m / 100) / S₁) (m / 100)
        (div_pos (by positivity) (lt_of_lt_of_le hr₀_pos hS1_r0))
        (div_le_div₀ hm_pos.le (by linarith) hr₀_pos hS1_r0)
        (by positivity) (by linarith) z
        (by
          have h1 : ‖z‖ < S₁ := mem_ball_zero_iff.mp hz
          rw [mul_div_assoc', div_le_iff₀ (by linarith)]
          exact (mul_le_mul_of_nonneg_right h1.le (by positivity)).trans (le_of_eq (mul_comm _ _))))
      hH1_lo (hNfin_hi v₁ hv1_a) (by positivity) hL10 (by linarith) hL4_big hd2_big_R hX_m0
  obtain ⟨S₂, hS2E0, hS2E1, hS2E2, _, hS2_disjP, hS2_supp⟩ :=
    coalescence_build_side_schedule hd3 hP (by linarith) hR_ge1 hT_pos ha hm_pos hr₀_pos hR_small
      he2 hv2 hφ2_diff hφ2_inj hφ2_inv hφ2_end h8R_z2 (hcrit_sep v₂ hv2_a)
      hP_ph hP_pos0 hH2_disj_P
      (fun h' M' hh' hh'_le hM' hM'_le z _ hzh => hN_disj_P_gen v₂ v₁ (Or.inr ⟨rfl, rfl⟩) h' M' hh'
        (hh'_le.trans (div_le_div_of_nonneg_left hm_pos.le hr₀_pos (by linarith))) hM' hM'_le z hzh)
      (fun S₁ hS1_r0 _ z hz => hN_disj_P_gen v₂ v₁ (Or.inr ⟨rfl, rfl⟩) ((m / 100) / S₁) (m / 100)
        (div_pos (by positivity) (lt_of_lt_of_le hr₀_pos hS1_r0))
        (div_le_div₀ hm_pos.le (by linarith) hr₀_pos hS1_r0)
        (by positivity) (by linarith) z
        (by
          have h1 : ‖z‖ < S₁ := mem_ball_zero_iff.mp hz
          rw [mul_div_assoc', div_le_iff₀ (by linarith)]
          exact (mul_le_mul_of_nonneg_right h1.le (by positivity)).trans (le_of_eq (mul_comm _ _))))
      hH2_lo (hNfin_hi v₂ hv2_a) (by positivity) hL10 (by linarith) hL4_big hd2_big_R hX_m0
  have hdisj_12 : ∀ j₁ j₂, S₁.active j₁ = true → S₂.active j₂ = true →
      ∀ z ∈ Metric.ball (0 : ℂ) (min (S₁.Rad j₁) (S₂.Rad j₂)), S₁.W j₁ z * S₂.W j₂ z = 0 := by
    intro j₁ j₂ ha1 ha2 z hz
    have hz1 : z ∈ Metric.ball (0 : ℂ) (S₁.Rad j₁) := Metric.ball_subset_ball (min_le_left _ _) hz
    have hz2 : z ∈ Metric.ball (0 : ℂ) (S₂.Rad j₂) := Metric.ball_subset_ball (min_le_right _ _) hz
    by_cases h1 : 0 < S₁.W j₁ z
    · by_cases h2 : 0 < S₂.W j₂ z
      · exfalso
        have hd1 := hS1_supp j₁ ha1 z hz1 h1
        have hd2 := hS2_supp j₂ ha2 z hz2 h2
        have hm_lt_δ : (5 * Real.sqrt 2 * Real.log 32 + 1) * m < δ / 2 := by
          have hlt := lt_of_lt_of_le (mul_lt_mul_of_pos_right hlog32_lt hm_pos) (mul_le_mul_of_nonneg_left hm_le_δ (by norm_num))
          linarith
        have hb1 : max (2 * t₁ / T) ((5 * Real.sqrt 2 * Real.log 32 + 1) * m) < δ / 2 := by
          apply max_lt
          · have hT1 : 16 * t_hi / δ < T := lt_of_lt_of_le (by linarith) (le_max_left _ _)
            rw [div_lt_div_iff₀ hT_pos (by norm_num)]
            have := (div_lt_iff₀ hδ).mp hT1; linarith
          · exact hm_lt_δ
        have hb2 : max (2 * t₂ / T) ((5 * Real.sqrt 2 * Real.log 32 + 1) * m) < δ / 2 := by
          apply max_lt
          · have hT1 : 16 * t_hi / δ < T := lt_of_lt_of_le (by linarith) (le_max_left _ _)
            rw [div_lt_div_iff₀ hT_pos (by norm_num)]
            have := (div_lt_iff₀ hδ).mp hT1; linarith
          · exact hm_lt_δ
        have htri : ‖v₁ - v₂‖ ≤ ‖P_poly.eval z - v₁‖ + ‖P_poly.eval z - v₂‖ := by
          calc ‖v₁ - v₂‖ = ‖-(P_poly.eval z - v₁) + (P_poly.eval z - v₂)‖ := by ring_nf
            _ ≤ ‖-(P_poly.eval z - v₁)‖ + ‖P_poly.eval z - v₂‖ := norm_add_le _ _
            _ = _ := by rw [norm_neg]
        linarith
      · rw [le_antisymm (not_lt.mp h2) ((S₂.hphase j₂ ha2).nonneg z hz2), mul_zero]
    · rw [le_antisymm (not_lt.mp h1) ((S₁.hphase j₁ ha1).nonneg z hz1), zero_mul]
  have htel_raw := three_phase_switching_telescope hr₀_pos (by linarith : r₀ < R / 16)
    hcmin_pos (by positivity) hcmin_pos (hP_ph.mono_radius (by linarith)) hP_lo hP_hi S₁ S₂
    (fun j hj z hz => hS1_disjP j hj z hz) (fun j hj z hz => hS2_disjP j hj z hz) hdisj_12
  have htel_log : 9 * Real.log R ≤ 3 * Real.log ((d : ℝ) * R) + 28 * Real.log (Real.log (d : ℝ)) + B_tel := by
    set L := Real.log (d : ℝ)
    have hL_pos : 0 < L := by linarith
    have hlog_lhs : Real.log ((R / 16 / ((18 : ℝ) ^ 4 * r₀)) ^ 9) =
        9 * Real.log R - 9 * Real.log (16 * (18 : ℝ) ^ 4 * r₀) := by
      have hrew : R / 16 / ((18 : ℝ) ^ 4 * r₀) = R / (16 * (18 : ℝ) ^ 4 * r₀) := by ring
      rw [hrew, Real.log_pow, Real.log_div hR_pos.ne' (by positivity)]; push_cast; ring
    have hdR_ge1 : 1 ≤ (d : ℝ) * R := one_le_mul_of_one_le_of_one_le (by exact_mod_cast (show 1 ≤ d by omega)) hR_ge1
    have hE0_le : max 1 (max 1 (K_H * L ^ 12) / c_min) ≤ max 1 (K_H / c_min) * L ^ 12 := by
      have hL12 : 1 ≤ L ^ 12 := one_le_pow₀ hL_ge1
      have hKH_big : 1 ≤ K_H * L ^ 12 :=
        one_le_mul_of_one_le_of_one_le (by dsimp [K_H]; linarith [Real.pi_gt_three]) hL12
      rw [max_eq_right hKH_big]
      apply max_le
      · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) hL12
      · have : K_H * L ^ 12 / c_min = (K_H / c_min) * L ^ 12 := by ring
        rw [this]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    have hE1_le : max 1 (max 1 (K_H * (2 * L) ^ 2) / c_min) ≤ max 1 (K_I / c_min) * L ^ 2 := by
      have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL_ge1
      have hrew : K_H * (2 * L) ^ 2 = K_I * L ^ 2 := by dsimp [K_H, K_I]; ring
      rw [hrew]
      have hKI_big : 1 ≤ K_I * L ^ 2 :=
        one_le_mul_of_one_le_of_one_le (by dsimp [K_I]; linarith [Real.pi_gt_three]) hL2
      rw [max_eq_right hKI_big]
      apply max_le
      · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) hL2
      · have : K_I * L ^ 2 / c_min = (K_I / c_min) * L ^ 2 := by ring
        rw [this]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    have hE2_le : max 1 (K_F * (d : ℝ) * R / c_min) ≤ max 1 (K_F / c_min) * ((d : ℝ) * R) := by
      apply max_le
      · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) hdR_ge1
      · have : K_F * (d : ℝ) * R / c_min = (K_F / c_min) * ((d : ℝ) * R) := by ring
        rw [this]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    have hrhs_le : (K_P * (d : ℝ) * R / c_min) *
          (∏ j : Fin 3, max 1 (S₁.E j / c_min)) * (∏ j : Fin 3, max 1 (S₂.E j / c_min)) ≤
        ((K_P / c_min) * (max 1 (K_H / c_min)) ^ 2 * (max 1 (K_I / c_min)) ^ 2 * (max 1 (K_F / c_min)) ^ 2) *
          ((d : ℝ) * R) ^ 3 * L ^ 28 := by
      simp only [Fin.prod_univ_three, hS1E0, hS1E1, hS1E2, hS2E0, hS2E1, hS2E2]
      have h1 : (max 1 (max 1 (K_H * L ^ 12) / c_min) * max 1 (max 1 (K_H * (2 * L) ^ 2) / c_min) *
          max 1 (K_F * (d : ℝ) * R / c_min)) ≤
          (max 1 (K_H / c_min) * L ^ 12) * (max 1 (K_I / c_min) * L ^ 2) *
          (max 1 (K_F / c_min) * ((d : ℝ) * R)) := by
        have hp2 : 0 ≤ max 1 (max 1 (K_H * (2 * L) ^ 2) / c_min) := by positivity
        have hp3 : 0 ≤ max 1 (K_F * (d : ℝ) * R / c_min) := by positivity
        exact mul_le_mul (mul_le_mul hE0_le hE1_le hp2 (by positivity)) hE2_le hp3 (by positivity)
      have h2 := mul_le_mul_of_nonneg_left (mul_le_mul h1 h1 (by positivity) (by positivity))
        (show 0 ≤ K_P * (d : ℝ) * R / c_min by positivity)
      have hrew : K_P * (d : ℝ) * R / c_min *
          ((max 1 (K_H / c_min) * L ^ 12 * (max 1 (K_I / c_min) * L ^ 2) * (max 1 (K_F / c_min) * ((d : ℝ) * R))) *
           (max 1 (K_H / c_min) * L ^ 12 * (max 1 (K_I / c_min) * L ^ 2) * (max 1 (K_F / c_min) * ((d : ℝ) * R)))) =
          ((K_P / c_min) * (max 1 (K_H / c_min)) ^ 2 * (max 1 (K_I / c_min)) ^ 2 * (max 1 (K_F / c_min)) ^ 2) *
            ((d : ℝ) * R) ^ 3 * L ^ 28 := by ring
      linarith
    have hlog_rhs := Real.log_le_log (by positivity) (htel_raw.trans hrhs_le)
    rw [hlog_lhs] at hlog_rhs
    have hposA : 0 < max 1 (K_H / c_min) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hposB : 0 < max 1 (K_I / c_min) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hposC : 0 < max 1 (K_F / c_min) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hrhs_log_eq : Real.log (((K_P / c_min) * (max 1 (K_H / c_min)) ^ 2 * (max 1 (K_I / c_min)) ^ 2 * (max 1 (K_F / c_min)) ^ 2) *
          ((d : ℝ) * R) ^ 3 * L ^ 28) =
        Real.log (K_P / c_min) + 2 * Real.log (max 1 (K_H / c_min)) + 2 * Real.log (max 1 (K_I / c_min)) +
          2 * Real.log (max 1 (K_F / c_min)) + 3 * Real.log ((d : ℝ) * R) + 28 * Real.log L := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
      push_cast; ring
    rw [hrhs_log_eq] at hlog_rhs
    dsimp [B_tel]; linarith
  have hR_bound := coalescence_three_phase_telescoping hd3 hR_pos htel_log
  have hmin_eq_R : min ‖z₁‖ ‖z₂‖ / 8 = R := by
    have hlt : R < a * (d : ℝ) / (100 * (J + 1)) := lt_of_le_of_lt hR_bound hR_lt_lin
    have h1 : min (‖z₁‖ / 8) (‖z₂‖ / 8) = min ‖z₁‖ ‖z₂‖ / 8 := by
      rcases le_total ‖z₁‖ ‖z₂‖ with h | h
      · rw [min_eq_left h, min_eq_left (div_le_div_of_nonneg_right h (by norm_num))]
      · rw [min_eq_right h, min_eq_right (div_le_div_of_nonneg_right h (by norm_num))]
    have hlt' : min (‖z₁‖ / 8) (‖z₂‖ / 8) < a * (d : ℝ) / (100 * (J + 1)) := by
      by_contra hge; push_neg at hge
      have hReq : R = a * (d : ℝ) / (100 * (J + 1)) := min_eq_left hge
      linarith
    have hReq : R = min (‖z₁‖ / 8) (‖z₂‖ / 8) := min_eq_right hlt'.le
    rw [hReq, h1]
  have hC_ge : 8 * Real.exp (B_tel / 6) ≤ C_final := by
    dsimp [C_final]; linarith [le_max_right (100 * (J + 1) / a * (16 * r₀ + 1)) (8 * Real.exp (B_tel / 6) + 128 * r₀ + 1)]
  have h1 : min ‖z₁‖ ‖z₂‖ ≤ 8 * Real.exp (B_tel / 6) * Real.sqrt (d : ℝ) * (Real.log (d : ℝ)) ^ 5 := by linarith
  exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_ge (Real.sqrt_nonneg _)) (by positivity))

/-- **Proposition 4.3 Corollary — Uniqueness of the Boundary Singularity (`|S| = 1`, line 623):**
    Along any normalized first-inverse-unit sequence `P_k` of degrees `d_k → ∞` with `d_k D(P_k) ≤ J`
    and `f_k → g` locally uniformly on `𝔻`, the boundary singular set `S` of `g` is a SINGLETON! -/
theorem prop_4_3_unique_boundary_singularity
    (d : ℕ → ℕ) (P : ℕ → ℂ[X]) (f : ℕ → ℂ → ℂ) (g : ℂ → ℂ) (J : ℝ)
    (hJ : 1 ≤ J) (hd2 : ∀ k, 2 ≤ d k) (hd_inf : Tendsto (fun k => (d k : ℝ)) atTop atTop)
    (hnorm : ∀ k, IsNormalized (d k) (P k))
    (hinv : ∀ k, IsFirstInverseBranch (P k) (f k) 1)
    (hD_le : ∀ k, (d k : ℝ) * dualSmaleD0 (P k) ≤ J)
    (hlim : TendstoLocallyUniformlyOn f g atTop (Metric.ball 0 1)) :
    ∃! A : ℂ, IsBoundarySingularity g A := by
  have h42 := prop_4_2_nontangential_escape d P f g J (by linarith) hd2 hd_inf hnorm hinv hD_le hlim
  have hex_sing : ∀ k, ∃ v c₁ : ℂ, IsFirstSingularTarget (P k) (f k) 1 v c₁ := by
    intro k
    obtain ⟨f', ρ', v', c₁', hinv', hsing', _, _, _⟩ :=
      prop_3_1_lemniscate_scale_given_conformal section2_conformal_height_fact (d k) (hd2 k) (P k) (hnorm k)
    have hρ1 : ρ' = 1 := by
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hinv'.2.2.2.2 1 (f k) hlt (hinv k).2.1 (hinv k).2.2.1 (hinv k).2.2.2.1
      · exact (hinv k).2.2.2.2 ρ' f' hgt hinv'.2.1 hinv'.2.2.1 hinv'.2.2.2.1
    subst hρ1
    have hfeq : Set.EqOn f' (f k) (Metric.ball 0 1) := by
      have hsd := (P k).hasStrictDerivAt 0
      rw [(hnorm k).2.2] at hsd
      obtain ⟨ε, hε, hball_inv⟩ := Metric.eventually_nhds_iff_ball.mp (hsd.eventually_left_inverse one_ne_zero)
      have hev1 := ((hinv'.2.1.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).tendsto).eventually
        (by rw [hinv'.2.2.1]; exact Metric.ball_mem_nhds 0 hε)
      have hev2 := (((hinv k).2.1.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).tendsto).eventually
        (by rw [(hinv k).2.2.1]; exact Metric.ball_mem_nhds 0 hε)
      have hev_eq : f' =ᶠ[𝓝 (0 : ℂ)] f k := by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one), hev1, hev2] with w hw h1 h2
        have e1 := hball_inv (f' w) h1; have e2 := hball_inv (f k w) h2
        rw [← e1, ← e2, hinv'.2.2.2.1 w hw, (hinv k).2.2.2.1 w hw]
      exact (hinv'.2.1.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
        ((hinv k).2.1.analyticOnNhd isOpen_ball) (convex_ball 0 1).isPreconnected (mem_ball_self zero_lt_one) hev_eq
    refine ⟨v', c₁', hsing'.1, hsing'.2.1, hsing'.2.2.1, hsing'.2.2.2.congr' ?_⟩
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs
    exact hfeq (by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1.le, hsing'.1, mul_one]; exact hs.2)
  choose v_seq c_seq hsing_seq using hex_sing
  obtain ⟨A₀, _, τ, hτ_mono, hAlim⟩ := (isCompact_sphere (0 : ℂ) 1).tendsto_subseq
    (fun k => by simpa [mem_sphere_zero_iff_norm] using (hsing_seq k).1)
  have hA₀_S : IsBoundarySingularity g A₀ := by
    have hlim_sub : TendstoLocallyUniformlyOn (f ∘ τ) g atTop (Metric.ball 0 1) := by
      intro u hu x hx
      obtain ⟨t, ht, htu⟩ := hlim u hu x hx
      exact ⟨t, ht, hτ_mono.tendsto_atTop.eventually htu⟩
    have h42_sub := prop_4_2_nontangential_escape (d ∘ τ) (P ∘ τ) (f ∘ τ) g J (by linarith)
      (fun k => hd2 (τ k)) (hd_inf.comp hτ_mono.tendsto_atTop) (fun k => hnorm (τ k))
      (fun k => hinv (τ k)) (fun k => hD_le (τ k)) hlim_sub
    exact h42_sub.2.2 (v_seq ∘ τ) (c_seq ∘ τ) A₀ (fun k => hsing_seq (τ k)) hAlim
  refine ⟨A₀, hA₀_S, fun A₁ hA₁_S => ?_⟩
  by_contra hne
  set δ : ℝ := ‖A₁ - A₀‖ / 2
  have hδ_pos : 0 < δ := half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  have hrecenter : ∀ A : ℂ, IsBoundarySingularity g A →
      ∃ (r_k : ℕ → ℝ) (v_k c_k : ℕ → ℂ) (φ_k : ℕ → ℂ → ℂ),
        Tendsto r_k atTop (𝓝 (1 / 2)) ∧
        Tendsto v_k atTop (𝓝 A) ∧
        (∀ k, 1 / 2 ≤ r_k k) ∧
        (∀ k, ‖v_k k - A / 2‖ = r_k k) ∧
        (∀ k, (P k).derivative.eval (c_k k) = 0 ∧ (P k).eval (c_k k) = v_k k) ∧
        (∀ k, φ_k k 0 = f k (A / 2) ∧ DifferentiableOn ℂ (φ_k k) (Metric.ball 0 1) ∧
          InjOn (φ_k k) (Metric.ball 0 1) ∧
          (∀ ξ ∈ Metric.ball (0 : ℂ) 1, (P k).eval (φ_k k ξ) = A / 2 + (r_k k : ℂ) * ξ) ∧
          Tendsto (fun s : ℝ => φ_k k ((s : ℂ) * ((v_k k - A / 2) / (r_k k : ℂ)))) (𝓝[<] 1) (𝓝 (c_k k))) := by
    intro A hAS
    set w : ℂ := A / 2
    have hw_mem : w ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff]; dsimp [w]; rw [norm_div, hAS.1, Complex.norm_ofNat]; norm_num
    have hex_k : ∀ k, ∃ (r : ℝ) (v c : ℂ) (φ : ℂ → ℂ),
        1 / 2 ≤ r ∧ ‖v - w‖ = r ∧ (P k).derivative.eval c = 0 ∧ (P k).eval c = v ∧
        φ 0 = f k w ∧ DifferentiableOn ℂ φ (Metric.ball 0 1) ∧ InjOn φ (Metric.ball 0 1) ∧
        (∀ ξ ∈ Metric.ball (0 : ℂ) 1, (P k).eval (φ ξ) = w + (r : ℂ) * ξ) ∧
        Tendsto (fun s : ℝ => φ ((s : ℂ) * ((v - w) / (r : ℂ)))) (𝓝[<] 1) (𝓝 c) ∧
        (∀ (r' : ℝ) (ψ : ℂ → ℂ), r < r' → DifferentiableOn ℂ ψ (Metric.ball w r') →
          ψ w = f k w → (∀ u ∈ Metric.ball w r', (P k).eval (ψ u) = u) → False) := by
      intro k
      set b := f k w
      have hPb : (P k).eval b = w := (hinv k).2.2.2.1 w hw_mem
      have hP'b_ne : (P k).derivative.eval b ≠ 0 := by
        have hf_at := ((hinv k).2.1.differentiableAt (isOpen_ball.mem_nhds hw_mem)).hasDerivAt
        have hcomp := ((P k).hasDerivAt b).comp w hf_at
        have hid : HasDerivAt (fun u => (P k).eval (f k u)) 1 w :=
          (hasDerivAt_id w).congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_ball.mem_nhds hw_mem) (hinv k).2.2.2.1)
        exact left_ne_zero_of_mul_eq_one (hcomp.unique hid)
      have hQnorm : IsNormalized (d k) (normalizePoly (P k) b) :=
        (affine_invariance (d k) (hd2 k) (P k) (hnorm k).1 b hP'b_ne).1
      obtain ⟨h_inv, ρQ, vQ, cQ, hQinv, hQsing, _, _, _⟩ :=
        prop_3_1_lemniscate_scale_given_conformal section2_conformal_height_fact (d k) (hd2 k) _ hQnorm
      set r : ℝ := ρQ * ‖(P k).derivative.eval b‖
      have hr_pos : 0 < r := mul_pos hQinv.1 (norm_pos_iff.mpr hP'b_ne)
      set α : ℂ := (P k).derivative.eval b
      set v : ℂ := w + α * vQ
      set c : ℂ := b + cQ
      let φ : ℂ → ℂ := fun ξ => b + h_inv (((r : ℂ) * ξ) / α)
      have hmaps_Q : MapsTo (fun ξ : ℂ => ((r : ℂ) * ξ) / α) (Metric.ball 0 1) (Metric.ball 0 ρQ) := fun ξ hξ => by
        rw [mem_ball_zero_iff, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
        dsimp [r, α]; rw [mul_right_comm, mul_div_cancel_right₀ _ (norm_pos_iff.mpr hP'b_ne).ne']
        have : ‖ξ‖ < 1 := mem_ball_zero_iff.mp hξ; nlinarith [hQinv.1]
      have hφ_diff : DifferentiableOn ℂ φ (Metric.ball 0 1) :=
        (differentiableOn_const b).add (hQinv.2.1.comp (((differentiableOn_const (r : ℂ)).mul differentiableOn_id).div_const α) hmaps_Q)
      have hφ_inv : ∀ ξ ∈ Metric.ball (0 : ℂ) 1, (P k).eval (φ ξ) = w + (r : ℂ) * ξ := fun ξ hξ => by
        have h1 := hQinv.2.2.2.1 _ (hmaps_Q hξ)
        dsimp [normalizePoly] at h1
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_comp,
          Polynomial.eval_add, Polynomial.eval_X] at h1
        rw [hPb] at h1
        have h2 := congrArg (α * ·) h1
        rw [← mul_assoc, mul_inv_cancel₀ hP'b_ne, one_mul, mul_div_cancel₀ _ hP'b_ne] at h2
        dsimp [φ]; rw [add_comm b]; linear_combination h2
      have hφ_inj : InjOn φ (Metric.ball 0 1) := fun ξ₁ hξ₁ ξ₂ hξ₂ heq => by
        have h1 := congrArg (P k).eval heq
        rw [hφ_inv ξ₁ hξ₁, hφ_inv ξ₂ hξ₂] at h1
        exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr_pos.ne') (add_left_cancel h1)
      have hmax : ∀ (r' : ℝ) (ψ : ℂ → ℂ), r < r' → DifferentiableOn ℂ ψ (Metric.ball w r') →
          ψ w = b → (∀ u ∈ Metric.ball w r', (P k).eval (ψ u) = u) → False := by
        intro r' ψ hr' hψd hψw hψinv
        let gQ : ℂ → ℂ := fun u => ψ (w + α * u) - b
        have hr'_Q : ρQ < r' / ‖α‖ := (lt_div_iff₀ (norm_pos_iff.mpr hP'b_ne)).mpr hr'
        have hmaps' : MapsTo (fun u : ℂ => w + α * u) (Metric.ball 0 (r' / ‖α‖)) (Metric.ball w r') := fun u hu => by
          rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul]
          have := (lt_div_iff₀ (norm_pos_iff.mpr hP'b_ne)).mp (mem_ball_zero_iff.mp hu); linarith
        refine hQinv.2.2.2.2 (r' / ‖α‖) gQ hr'_Q
          ((hψd.comp ((differentiableOn_const w).add ((differentiableOn_const α).mul differentiableOn_id)) hmaps').sub (differentiableOn_const b))
          (by simp [gQ, hψw]) (fun u hu => ?_)
        dsimp [normalizePoly, gQ]
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_comp,
          Polynomial.eval_add, Polynomial.eval_X, sub_add_cancel, hψinv _ (hmaps' hu), hPb, add_sub_cancel_left]
        rw [← mul_assoc, inv_mul_cancel₀ hP'b_ne, one_mul]
      have hr_ge : 1 / 2 ≤ r := by
        by_contra hlt; push_neg at hlt
        exact hmax (1 / 2) (f k) hlt
          ((hinv k).2.1.mono (fun u hu => by
            rw [mem_ball_zero_iff]
            have h1 : ‖u - w‖ < 1 / 2 := by simpa [mem_ball, dist_eq_norm] using hu
            have h2 : ‖w‖ = 1 / 2 := by dsimp [w]; rw [norm_div, hAS.1, Complex.norm_ofNat]
            calc ‖u‖ = ‖(u - w) + w‖ := by ring_nf
              _ ≤ ‖u - w‖ + ‖w‖ := norm_add_le _ _
              _ < 1 := by linarith))
          rfl (fun u hu => (hinv k).2.2.2.1 u (by
            rw [mem_ball_zero_iff]
            have h1 : ‖u - w‖ < 1 / 2 := by simpa [mem_ball, dist_eq_norm] using hu
            have h2 : ‖w‖ = 1 / 2 := by dsimp [w]; rw [norm_div, hAS.1, Complex.norm_ofNat]
            calc ‖u‖ = ‖(u - w) + w‖ := by ring_nf
              _ ≤ ‖u - w‖ + ‖w‖ := norm_add_le _ _
              _ < 1 := by linarith))
      refine ⟨r, v, c, φ, hr_ge, ?_, ?_, ?_, ?_, hφ_diff, hφ_inj, hφ_inv, ?_, hmax⟩
      · dsimp [v, r]; rw [add_sub_cancel_left, norm_mul, hQsing.1, mul_comm]
      · have hdQ := hQsing.2.1
        dsimp [normalizePoly] at hdQ
        have hderiv_eq : (C α⁻¹ * ((P k).comp (X + C b) - C ((P k).eval b))).derivative.eval cQ =
            α⁻¹ * (P k).derivative.eval (b + cQ) := by
          simp [Polynomial.derivative_mul, Polynomial.derivative_comp, Polynomial.eval_add, add_comm]
        rw [hderiv_eq] at hdQ
        exact (mul_eq_zero.mp hdQ).resolve_left (inv_ne_zero hP'b_ne)
      · have hvQ := hQsing.2.2.1
        dsimp [normalizePoly] at hvQ
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_comp,
          Polynomial.eval_add, Polynomial.eval_X, hPb] at hvQ
        have h2 := congrArg (α * ·) hvQ
        rw [← mul_assoc, mul_inv_cancel₀ hP'b_ne, one_mul] at h2
        dsimp [v, c]; rw [add_comm b cQ]; linear_combination h2
      · simp [φ, hQinv.2.2.1]
      · have hlim : Tendsto (fun s : ℝ => b + h_inv ((s : ℂ) * vQ)) (𝓝[<] 1) (𝓝 (b + cQ)) :=
          tendsto_const_nhds.add hQsing.2.2.2
        refine hlim.congr fun s => ?_
        dsimp [φ, v]
        have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
        congr 2; rw [add_sub_cancel_left]; field_simp [hr_ne, hP'b_ne]
    choose r_k v_k c_k φ_k hr_ge hv_norm hc_crit hc_val hφ0 hφd hφi hφinv hφend hmax using hex_k
    have hr_lim : Tendsto r_k atTop (𝓝 (1 / 2)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε; by_contra hnot; push_neg at hnot
      let bad : ℕ → ℕ := Nat.rec (hnot 0).choose (fun _ prev => (hnot (prev + 1)).choose)
      have hbad_strict : StrictMono bad := strictMono_nat_of_lt_succ fun n => by
        change bad n < (hnot (bad n + 1)).choose; have := (hnot (bad n + 1)).choose_spec.1; omega
      have hbad_ge : ∀ n, 1 / 2 + ε ≤ r_k (bad n) := fun n => by
        have h1 : ε ≤ dist (r_k (bad n)) (1 / 2) := by
          cases n with
          | zero => exact (hnot 0).choose_spec.2
          | succ m => exact (hnot (bad m + 1)).choose_spec.2
        rw [Real.dist_eq, abs_of_nonneg (by linarith [hr_ge (bad n)])] at h1; linarith
      let ρ₁ : ℝ := 1 / 2 + ε
      have hρ₁_pos : 0 < ρ₁ := by dsimp [ρ₁]; positivity
      have hdf_lim : Tendsto (fun k => deriv (f k) w) atTop (𝓝 (deriv g w)) :=
        (tendstoLocallyUniformlyOn_deriv isOpen_ball (fun k => (hinv k).2.1) hlim).tendsto_at hw_mem
      have hdg_ne : deriv g w ≠ 0 := by
        have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) :=
          hlim.differentiableOn (Eventually.of_forall fun k => (hinv k).2.1) isOpen_ball
        have hg_inj : InjOn g (Metric.ball 0 1) := by
          have hf_inj : ∀ k, InjOn (f k) (Metric.ball 0 1) := fun k u₁ hu₁ u₂ hu₂ heq => by
            rw [← (hinv k).2.2.2.1 u₁ hu₁, ← (hinv k).2.2.2.1 u₂ hu₂, heq]
          have hf'0 : ∀ k, deriv (f k) 0 = 1 := fun k => by
            have h1 := ((P k).hasDerivAt (f k 0)).comp 0 (((hinv k).2.1.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasDerivAt)
            have hid : HasDerivAt (fun u => (P k).eval (f k u)) 1 0 :=
              (hasDerivAt_id (0 : ℂ)).congr_of_eventuallyEq (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 zero_lt_one) (hinv k).2.2.2.1)
            simpa [(hinv k).2.2.1, (hnorm k).2.2] using h1.unique hid
          obtain ⟨φs, g', hφs_mono, _, hg'i, _, _, hlim', _⟩ :=
            schlicht_compactness f (fun k => (hinv k).2.1) hf_inj (fun k => (hinv k).2.2.1) hf'0
          exact hg'i.congr (fun z hz => tendsto_nhds_unique (hlim'.tendsto_at hz) ((hlim.tendsto_at hz).comp hφs_mono.tendsto_atTop))
        exact deriv_ne_zero_of_injOn isOpen_ball hg_diff hg_inj w hw_mem
      let hn : ℕ → ℂ → ℂ := fun n u => φ_k (bad n) ((u - w) / (r_k (bad n) : ℂ))
      have hmaps_n : ∀ n, MapsTo (fun u : ℂ => (u - w) / (r_k (bad n) : ℂ)) (Metric.ball w ρ₁) (Metric.ball 0 1) := fun n u hu => by
        rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith [hr_ge (bad n)]),
          div_lt_one (by linarith [hr_ge (bad n)])]
        have h1 : ‖u - w‖ < ρ₁ := by simpa [mem_ball, dist_eq_norm] using hu
        dsimp [ρ₁] at h1; linarith [hbad_ge n]
      have hhn_diff : ∀ n, DifferentiableOn ℂ (hn n) (Metric.ball w ρ₁) := fun n =>
        (hφd (bad n)).comp (((differentiableOn_id.sub (differentiableOn_const w)).div_const _)) (hmaps_n n)
      have hhn_inv : ∀ n, ∀ u ∈ Metric.ball w ρ₁, (P (bad n)).eval (hn n u) = u := fun n u hu => by
        dsimp [hn]; rw [hφinv (bad n) _ (hmaps_n n hu), mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (by linarith [hr_ge (bad n)])), add_sub_cancel]
      have hhn_eq_f : ∀ n, Set.EqOn (hn n) (f (bad n)) (Metric.ball w (1 / 2)) := fun n => by
        have hball_sub : Metric.ball w (1 / 2) ⊆ Metric.ball (0 : ℂ) 1 := fun u hu => by
          rw [mem_ball_zero_iff]; have h1 : ‖u - w‖ < 1 / 2 := by simpa [mem_ball, dist_eq_norm] using hu
          have h2 : ‖w‖ = 1 / 2 := by dsimp [w]; rw [norm_div, hAS.1, Complex.norm_ofNat]
          calc ‖u‖ = ‖(u - w) + w‖ := by ring_nf
            _ ≤ ‖u - w‖ + ‖w‖ := norm_add_le _ _
            _ < 1 := by linarith
        have hP'b_ne : (P (bad n)).derivative.eval (f (bad n) w) ≠ 0 := by
          have hf_at := ((hinv (bad n)).2.1.differentiableAt (isOpen_ball.mem_nhds hw_mem)).hasDerivAt
          have hcomp := ((P (bad n)).hasDerivAt (f (bad n) w)).comp w hf_at
          have hid : HasDerivAt (fun u => (P (bad n)).eval (f (bad n) u)) 1 w :=
            (hasDerivAt_id w).congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_ball.mem_nhds hw_mem) (hinv (bad n)).2.2.2.1)
          exact left_ne_zero_of_mul_eq_one (hcomp.unique hid)
        obtain ⟨δ₀, hδ₀, hball_inv⟩ := Metric.eventually_nhds_iff_ball.mp (((P (bad n)).hasStrictDerivAt (f (bad n) w)).eventually_left_inverse hP'b_ne)
        have hhn_w : hn n w = f (bad n) w := by dsimp [hn]; simp [hφ0 (bad n)]
        have hev1 := ((hhn_diff n).continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hρ₁_pos))).tendsto.eventually
          (by rw [hhn_w]; exact Metric.ball_mem_nhds _ hδ₀)
        have hev2 := ((hinv (bad n)).2.1.continuousOn.continuousAt (isOpen_ball.mem_nhds hw_mem)).tendsto.eventually
          (Metric.ball_mem_nhds _ hδ₀)
        have hev_eq : hn n =ᶠ[𝓝 w] f (bad n) := by
          filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2)), hev1, hev2] with u hu h1 h2
          have e1 := hball_inv (hn n u) h1; have e2 := hball_inv (f (bad n) u) h2
          rw [← e1, ← e2, hhn_inv n u (Metric.ball_subset_ball (by dsimp [ρ₁]; linarith) hu),
            (hinv (bad n)).2.2.2.1 u (hball_sub hu)]
        exact ((hhn_diff n).mono (Metric.ball_subset_ball (by dsimp [ρ₁]; linarith))).analyticOnNhd isOpen_ball |>.eqOn_of_preconnected_of_eventuallyEq
          (((hinv (bad n)).2.1.mono hball_sub).analyticOnNhd isOpen_ball) (convex_ball w (1 / 2)).isPreconnected
          (mem_ball_self (by norm_num)) hev_eq
      have hd_eq : ∀ n, deriv (hn n) w = deriv (f (bad n)) w := fun n =>
        Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))) (hhn_eq_f n))
      have hdf_ne : ∀ n, deriv (f (bad n)) w ≠ 0 := fun n => by
        have h1 := ((P (bad n)).hasDerivAt (f (bad n) w)).comp w
          (((hinv (bad n)).2.1.differentiableAt (isOpen_ball.mem_nhds hw_mem)).hasDerivAt)
        have hid : HasDerivAt (fun u => (P (bad n)).eval (f (bad n) u)) 1 w :=
          (hasDerivAt_id w).congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_ball.mem_nhds hw_mem) (hinv (bad n)).2.2.2.1)
        exact right_ne_zero_of_mul_eq_one (h1.unique hid)
      let Sn : ℕ → ℂ → ℂ := fun n ξ => (hn n (w + (ρ₁ : ℂ) * ξ) - f (bad n) w) / ((ρ₁ : ℂ) * deriv (f (bad n)) w)
      have hSn_maps : MapsTo (fun ξ : ℂ => w + (ρ₁ : ℂ) * ξ) (Metric.ball 0 1) (Metric.ball w ρ₁) := fun ξ hξ => by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ₁_pos.le]
        have := mem_ball_zero_iff.mp hξ; nlinarith
      have hSn_diff : ∀ n, DifferentiableOn ℂ (Sn n) (Metric.ball 0 1) := fun n =>
        (((hhn_diff n).comp ((differentiableOn_const w).add ((differentiableOn_const (ρ₁ : ℂ)).mul differentiableOn_id)) hSn_maps).sub
          (differentiableOn_const _)).div_const _
      have hSn_inj : ∀ n, InjOn (Sn n) (Metric.ball 0 1) := fun n ξ₁ hξ₁ ξ₂ hξ₂ heq => by
        have h1 := sub_left_inj.mp ((div_left_inj' (mul_ne_zero (Complex.ofReal_ne_zero.mpr hρ₁_pos.ne') (hdf_ne n))).mp heq)
        have h2 := congrArg (P (bad n)).eval h1
        rw [hhn_inv n _ (hSn_maps hξ₁), hhn_inv n _ (hSn_maps hξ₂)] at h2
        exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hρ₁_pos.ne') (add_left_cancel h2)
      have hSn0 : ∀ n, Sn n 0 = 0 := fun n => by dsimp [Sn]; simp [hn, hφ0 (bad n)]
      have hdSn0 : ∀ n, deriv (Sn n) 0 = 1 := fun n => by
        have hlin : HasDerivAt (fun ξ : ℂ => w + (ρ₁ : ℂ) * ξ) (ρ₁ : ℂ) 0 := by
          simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (ρ₁ : ℂ)).const_add w
        have hhnd : HasDerivAt (hn n) (deriv (hn n) (w + (ρ₁ : ℂ) * 0)) (w + (ρ₁ : ℂ) * 0) := by
          simpa using ((hhn_diff n).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hρ₁_pos))).hasDerivAt
        have hcomp := hhnd.comp (0 : ℂ) hlin
        have h1 := ((hcomp.sub_const (f (bad n) w)).div_const ((ρ₁ : ℂ) * deriv (f (bad n)) w)).deriv
        change deriv (fun x => ((hn n ∘ fun ξ => w + (ρ₁ : ℂ) * ξ) x - f (bad n) w) / ((ρ₁ : ℂ) * deriv (f (bad n)) w)) 0 = 1
        simp only [mul_zero, add_zero] at h1
        rw [h1, hd_eq n, mul_comm, div_self (mul_ne_zero (Complex.ofReal_ne_zero.mpr hρ₁_pos.ne') (hdf_ne n))]
      obtain ⟨τs, S_inf, hτs_mono, hS_inf_diff, _, _, _, hS_inf_lim, _⟩ := schlicht_compactness Sn hSn_diff hSn_inj hSn0 hdSn0
      let H_ext : ℂ → ℂ := fun u => g w + ((ρ₁ : ℂ) * deriv g w) * S_inf ((u - w) / (ρ₁ : ℂ))
      have hH_maps : MapsTo (fun u : ℂ => (u - w) / (ρ₁ : ℂ)) (Metric.ball w ρ₁) (Metric.ball 0 1) := fun u hu => by
        rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hρ₁_pos.le, div_lt_one hρ₁_pos]
        simpa [mem_ball, dist_eq_norm] using hu
      have hH_diff : DifferentiableOn ℂ H_ext (Metric.ball w ρ₁) :=
        (differentiableOn_const _).add ((differentiableOn_const _).mul
          (hS_inf_diff.comp ((differentiableOn_id.sub (differentiableOn_const w)).div_const _) hH_maps))
      have hH_eq_g_half : Set.EqOn H_ext g (Metric.ball w (1 / 2)) := by
        intro u hu
        have hu_ρ1 : u ∈ Metric.ball w ρ₁ := Metric.ball_subset_ball (by dsimp [ρ₁]; linarith) hu
        have hball_sub : u ∈ Metric.ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff]; have h1 : ‖u - w‖ < 1 / 2 := by simpa [mem_ball, dist_eq_norm] using hu
          have h2 : ‖w‖ = 1 / 2 := by dsimp [w]; rw [norm_div, hAS.1, Complex.norm_ofNat]
          calc ‖u‖ = ‖(u - w) + w‖ := by ring_nf
            _ ≤ ‖u - w‖ + ‖w‖ := norm_add_le _ _
            _ < 1 := by linarith
        have hlim1 : Tendsto (fun m => hn (τs m) u) atTop (𝓝 (g u)) :=
          ((hlim.tendsto_at hball_sub).comp (hbad_strict.comp hτs_mono).tendsto_atTop).congr fun m => (hhn_eq_f (τs m) hu).symm
        have hlim2 : Tendsto (fun m => hn (τs m) u) atTop (𝓝 (H_ext u)) := by
          have h1 := ((hlim.tendsto_at hw_mem).comp (hbad_strict.comp hτs_mono).tendsto_atTop).add
            (((tendsto_const_nhds (x := (ρ₁ : ℂ))).mul (hdf_lim.comp (hbad_strict.comp hτs_mono).tendsto_atTop)).mul
              (hS_inf_lim.tendsto_at (hH_maps hu_ρ1)))
          refine h1.congr fun m => ?_
          dsimp [Sn]
          have hrew : w + (ρ₁ : ℂ) * ((u - w) / (ρ₁ : ℂ)) = u := by
            rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hρ₁_pos.ne'), add_sub_cancel]
          rw [hrew, mul_div_cancel₀ _ (mul_ne_zero (Complex.ofReal_ne_zero.mpr hρ₁_pos.ne') (hdf_ne (τs m))), add_sub_cancel]
        exact tendsto_nhds_unique hlim2 hlim1
      have hAε_sub : Metric.ball A ε ⊆ Metric.ball w ρ₁ := fun u hu => by
        rw [mem_ball, dist_eq_norm] at hu ⊢
        have hAw : ‖A - w‖ = 1 / 2 := by
          have : A - w = A / 2 := by dsimp [w]; ring
          rw [this, norm_div, hAS.1, Complex.norm_ofNat]
        calc ‖u - w‖ = ‖(u - A) + (A - w)‖ := by ring_nf
          _ ≤ ‖u - A‖ + ‖A - w‖ := norm_add_le _ _
          _ < ρ₁ := by dsimp [ρ₁]; linarith
      have hH_eq_g_inter : Set.EqOn H_ext g (Metric.ball (0 : ℂ) 1 ∩ Metric.ball A ε) := by
        have hsub_inter : Metric.ball (0 : ℂ) 1 ∩ Metric.ball A ε ⊆ Metric.ball (0 : ℂ) 1 ∩ Metric.ball w ρ₁ :=
          Set.inter_subset_inter_right _ hAε_sub
        have hconv : IsPreconnected (Metric.ball (0 : ℂ) 1 ∩ Metric.ball w ρ₁) :=
          ((convex_ball (0 : ℂ) 1).inter (convex_ball w ρ₁)).isPreconnected
        have hopen : IsOpen (Metric.ball (0 : ℂ) 1 ∩ Metric.ball w ρ₁) := isOpen_ball.inter isOpen_ball
        have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) :=
          hlim.differentiableOn (Eventually.of_forall fun k => (hinv k).2.1) isOpen_ball
        have heq_big := (hH_diff.mono Set.inter_subset_right).analyticOnNhd hopen |>.eqOn_of_preconnected_of_eventuallyEq
          ((hg_diff.mono Set.inter_subset_left).analyticOnNhd hopen) hconv
          ⟨hw_mem, mem_ball_self hρ₁_pos⟩
          (Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))) hH_eq_g_half)
        exact heq_big.mono hsub_inter
      let G_glue : ℂ → ℂ := fun u => if u ∈ Metric.ball (0 : ℂ) 1 then g u else H_ext u
      have hG_diff : DifferentiableOn ℂ G_glue (Metric.ball 0 1 ∪ Metric.ball A ε) := by
        have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) :=
          hlim.differentiableOn (Eventually.of_forall fun k => (hinv k).2.1) isOpen_ball
        intro u hu
        rcases hu with hu1 | hu2
        · have hev : G_glue =ᶠ[𝓝 u] g := Filter.eventually_of_mem (isOpen_ball.mem_nhds hu1) (fun x hx => if_pos hx)
          exact ((hg_diff.differentiableAt (isOpen_ball.mem_nhds hu1)).congr_of_eventuallyEq hev).differentiableWithinAt
        · have hev : G_glue =ᶠ[𝓝 u] H_ext := Filter.eventually_of_mem (isOpen_ball.mem_nhds hu2) fun x hx => by
            dsimp [G_glue]; split_ifs with hx1
            · exact (hH_eq_g_inter ⟨hx1, hx⟩).symm
            · rfl
          exact (((hH_diff.mono hAε_sub).differentiableAt (isOpen_ball.mem_nhds hu2)).congr_of_eventuallyEq hev).differentiableWithinAt
      exact hAS.2 ε G_glue hε hG_diff (fun z hz => if_pos hz)
    have hv_lim : Tendsto v_k atTop (𝓝 A) := by
      have hv_ge1 : ∀ k, 1 ≤ ‖v_k k‖ := by
        intro k
        by_contra hlt; push_neg at hlt
        let D_k : Set ℂ := Metric.ball (0 : ℂ) 1 ∩ Metric.ball w (r_k k)
        have hDk_open : IsOpen D_k := isOpen_ball.inter isOpen_ball
        have hDk_conv : IsPreconnected D_k := ((convex_ball (0 : ℂ) 1).inter (convex_ball w (r_k k))).isPreconnected
        let ψ_k : ℂ → ℂ := fun u => φ_k k ((u - w) / (r_k k : ℂ))
        have hψ_maps : MapsTo (fun u : ℂ => (u - w) / (r_k k : ℂ)) D_k (Metric.ball 0 1) := fun u hu => by
          rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith [hr_ge k]),
            div_lt_one (by linarith [hr_ge k])]; simpa [mem_ball, dist_eq_norm] using hu.2
        have hψ_diff : DifferentiableOn ℂ ψ_k D_k :=
          (hφd k).comp ((differentiableOn_id.sub (differentiableOn_const w)).div_const _) hψ_maps
        have hP'b_ne : (P k).derivative.eval (f k w) ≠ 0 := by
          have hf_at := ((hinv k).2.1.differentiableAt (isOpen_ball.mem_nhds hw_mem)).hasDerivAt
          have hcomp := ((P k).hasDerivAt (f k w)).comp w hf_at
          have hid : HasDerivAt (fun u => (P k).eval (f k u)) 1 w :=
            (hasDerivAt_id w).congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_ball.mem_nhds hw_mem) (hinv k).2.2.2.1)
          exact left_ne_zero_of_mul_eq_one (hcomp.unique hid)
        obtain ⟨δ₀, hδ₀, hball_inv⟩ := Metric.eventually_nhds_iff_ball.mp (((P k).hasStrictDerivAt (f k w)).eventually_left_inverse hP'b_ne)
        have hψw : ψ_k w = f k w := by dsimp [ψ_k]; simp [hφ0 k]
        have hev1 := (hψ_diff.continuousOn.continuousAt (hDk_open.mem_nhds ⟨hw_mem, mem_ball_self (by linarith [hr_ge k])⟩)).tendsto.eventually
          (by rw [hψw]; exact Metric.ball_mem_nhds _ hδ₀)
        have hev2 := ((hinv k).2.1.continuousOn.continuousAt (isOpen_ball.mem_nhds hw_mem)).tendsto.eventually
          (Metric.ball_mem_nhds _ hδ₀)
        have hev_eq : ψ_k =ᶠ[𝓝 w] f k := by
          filter_upwards [hDk_open.mem_nhds ⟨hw_mem, mem_ball_self (by linarith [hr_ge k])⟩, hev1, hev2] with u hu h1 h2
          have e1 := hball_inv (ψ_k u) h1; have e2 := hball_inv (f k u) h2
          have hPψ : (P k).eval (ψ_k u) = u := by
            dsimp [ψ_k]; rw [hφinv k _ (hψ_maps hu), mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (by linarith [hr_ge k])), add_sub_cancel]
          rw [← e1, ← e2, hPψ, (hinv k).2.2.2.1 u hu.1]
        have heq_D : Set.EqOn ψ_k (f k) D_k :=
          (hψ_diff.analyticOnNhd hDk_open).eqOn_of_preconnected_of_eventuallyEq
            (((hinv k).2.1.mono Set.inter_subset_left).analyticOnNhd hDk_open) hDk_conv
            ⟨hw_mem, mem_ball_self (by linarith [hr_ge k])⟩ hev_eq
        have hlim_f : Tendsto (fun s : ℝ => φ_k k ((s : ℂ) * ((v_k k - w) / (r_k k : ℂ)))) (𝓝[<] 1) (𝓝 (f k (v_k k))) := by
          have hu_lim : Tendsto (fun s : ℝ => w + (s : ℂ) * (v_k k - w)) (𝓝[<] 1) (𝓝 (v_k k)) := by
            have hc : Continuous (fun s : ℝ => w + (s : ℂ) * (v_k k - w)) := by fun_prop
            simpa using (hc.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
          have h1 := ((hinv k).2.1.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hlt))).tendsto.comp hu_lim
          refine h1.congr' ?_
          filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs
          have hu_Dk : w + (s : ℂ) * (v_k k - w) ∈ D_k := by
            refine ⟨?_, ?_⟩
            · have hconv := convex_ball (0 : ℂ) 1 hw_mem (mem_ball_zero_iff.mpr hlt) (by linarith [hs.2] : 0 ≤ 1 - s) hs.1.le (by ring)
              have hrew : (1 - s) • w + s • v_k k = w + (s : ℂ) * (v_k k - w) := by
                simp only [Complex.real_smul]; push_cast; ring
              rwa [← hrew]
            · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg hs.1.le, hv_norm k]; nlinarith [hr_ge k, hs.2]
          have heq := (heq_D hu_Dk).symm
          dsimp [ψ_k] at heq; rw [add_sub_cancel_left] at heq
          simpa [mul_div_assoc] using heq
        have hc_eq : c_k k = f k (v_k k) := tendsto_nhds_unique (hφend k) hlim_f
        have hP'c_ne : (P k).derivative.eval (f k (v_k k)) ≠ 0 := by
          have hf_at := ((hinv k).2.1.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hlt))).hasDerivAt
          have hcomp := ((P k).hasDerivAt (f k (v_k k))).comp (v_k k) hf_at
          have hid : HasDerivAt (fun u => (P k).eval (f k u)) 1 (v_k k) :=
            (hasDerivAt_id _).congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hlt)) (hinv k).2.2.2.1)
          exact left_ne_zero_of_mul_eq_one (hcomp.unique hid)
        exact hP'c_ne (hc_eq ▸ (hc_crit k))
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hsq_lim : Tendsto (fun k => 2 * (r_k k) ^ 2 - 1 / 2) atTop (𝓝 0) := by
        have h1 := ((hr_lim.pow 2).const_mul 2).sub (tendsto_const_nhds (x := (1 / 2 : ℝ)))
        norm_num at h1; exact h1
      have hsq_zero : Tendsto (fun k => ‖v_k k - A‖ ^ 2) atTop (𝓝 0) := by
        refine squeeze_zero (fun _ => sq_nonneg _) (fun k => ?_) hsq_lim
        have hpar : ‖v_k k - A‖ ^ 2 + ‖v_k k‖ ^ 2 = 2 * ‖v_k k - w‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
          have h1 : v_k k - A = (v_k k - w) - w := by dsimp [w]; ring
          have h2 : v_k k = (v_k k - w) + w := by ring
          rw [h1, h2]
          simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
            Complex.sub_re, Complex.sub_im]; ring
        have hw_sq : ‖w‖ ^ 2 = 1 / 4 := by dsimp [w]; rw [norm_div, hAS.1, Complex.norm_ofNat]; norm_num
        rw [hv_norm k, hw_sq] at hpar
        have hv1 : 1 ≤ ‖v_k k‖ ^ 2 := by nlinarith [hv_ge1 k]
        linarith
      have hrt := (Real.continuous_sqrt.tendsto 0).comp hsq_zero
      rw [Real.sqrt_zero] at hrt
      exact hrt.congr (fun k => Real.sqrt_sq (norm_nonneg _))
    exact ⟨r_k, v_k, c_k, φ_k, hr_lim, hv_lim, hr_ge, hv_norm, fun k => ⟨hc_crit k, hc_val k⟩,
      fun k => ⟨hφ0 k, hφd k, hφi k, hφinv k, hφend k⟩⟩
  obtain ⟨r0_k, v0_k, c0_k, φ0_k, hr0_lim, hv0_lim, hr0_ge, hv0_norm, hc0, hφ0⟩ := hrecenter A₀ hA₀_S
  obtain ⟨r1_k, v1_k, c1_k, φ1_k, hr1_lim, hv1_lim, hr1_ge, hv1_norm, hc1, hφ1⟩ := hrecenter A₁ hA₁_S
  have hlim_d := tendstoLocallyUniformlyOn_deriv isOpen_ball (fun k => (hinv k).2.1) hlim
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) :=
    hlim.differentiableOn (Eventually.of_forall fun k => (hinv k).2.1) isOpen_ball
  have hg_inj : InjOn g (Metric.ball 0 1) := by
    have hf_inj : ∀ k, InjOn (f k) (Metric.ball 0 1) := fun k u₁ hu₁ u₂ hu₂ heq => by
      rw [← (hinv k).2.2.2.1 u₁ hu₁, ← (hinv k).2.2.2.1 u₂ hu₂, heq]
    have hf'0 : ∀ k, deriv (f k) 0 = 1 := fun k => by
      have h1 := ((P k).hasDerivAt (f k 0)).comp 0 (((hinv k).2.1.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasDerivAt)
      have hid : HasDerivAt (fun u => (P k).eval (f k u)) 1 0 :=
        (hasDerivAt_id (0 : ℂ)).congr_of_eventuallyEq (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 zero_lt_one) (hinv k).2.2.2.1)
      simpa [(hinv k).2.2.1, (hnorm k).2.2] using h1.unique hid
    obtain ⟨φs, g', hφs_mono, _, hg'i, _, _, hlim', _⟩ :=
      schlicht_compactness f (fun k => (hinv k).2.1) hf_inj (fun k => (hinv k).2.2.1) hf'0
    exact hg'i.congr (fun z hz => tendsto_nhds_unique (hlim'.tendsto_at hz) ((hlim.tendsto_at hz).comp hφs_mono.tendsto_atTop))
  have hw0B : A₀ / 2 ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, norm_div, hA₀_S.1, Complex.norm_ofNat]; norm_num
  have hw1B : A₁ / 2 ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, norm_div, hA₁_S.1, Complex.norm_ofNat]; norm_num
  have hdg0_ne : deriv g (A₀ / 2) ≠ 0 := deriv_ne_zero_of_injOn isOpen_ball hg_diff hg_inj _ hw0B
  have hdg1_ne : deriv g (A₁ / 2) ≠ 0 := deriv_ne_zero_of_injOn isOpen_ball hg_diff hg_inj _ hw1B
  let B : ℝ := max 1 (max ‖g (A₀ / 2)‖ ‖g (A₁ / 2)‖ + 1)
  let Q_lo : ℝ := min (‖deriv g (A₀ / 2)‖⁻¹) (‖deriv g (A₁ / 2)‖⁻¹) / 2
  let Q_hi : ℝ := max (‖deriv g (A₀ / 2)‖⁻¹) (‖deriv g (A₁ / 2)‖⁻¹) * 2
  have hQlo_pos : 0 < Q_lo := by dsimp [Q_lo]; positivity
  have hQlo_le_hi : Q_lo ≤ Q_hi := by
    dsimp [Q_lo, Q_hi]
    have h1 := min_le_left (‖deriv g (A₀ / 2)‖⁻¹) (‖deriv g (A₁ / 2)‖⁻¹)
    have h2 := le_max_left (‖deriv g (A₀ / 2)‖⁻¹) (‖deriv g (A₁ / 2)‖⁻¹)
    linarith [show 0 < ‖deriv g (A₀ / 2)‖⁻¹ by positivity]
  obtain ⟨C, d₀, hC_pos, _, hprop43⟩ :=
    prop_4_3_coalescence_short_endpoint (B := B) hJ (by norm_num : (0 : ℝ) < 1 / 2) hδ_pos (le_trans zero_le_one (le_max_left _ _))
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) hQlo_pos hQlo_le_hi
  have hev_lin := (tendsto_natCast_atTop_iff.mp hd_inf).eventually
    (eventually_coalescence_bound_lt_linear (a := 1 / 2) (J := J) (by norm_num) (by linarith) hC_pos.le)
  have hev_d0 : ∀ᶠ k in atTop, d₀ ≤ d k := (tendsto_natCast_atTop_iff.mp hd_inf).eventually_ge_atTop d₀
  have hev_r0 : ∀ᶠ k in atTop, r0_k k ≤ 1 := hr0_lim.eventually (ge_mem_nhds (by norm_num))
  have hev_r1 : ∀ᶠ k in atTop, r1_k k ≤ 1 := hr1_lim.eventually (ge_mem_nhds (by norm_num))
  have hev_v0 : ∀ᶠ k in atTop, 1 / 2 ≤ ‖v0_k k‖ :=
    ((continuous_norm.tendsto A₀).comp hv0_lim).eventually (by rw [hA₀_S.1]; exact le_mem_nhds (by norm_num))
  have hev_v1 : ∀ᶠ k in atTop, 1 / 2 ≤ ‖v1_k k‖ :=
    ((continuous_norm.tendsto A₁).comp hv1_lim).eventually (by rw [hA₁_S.1]; exact le_mem_nhds (by norm_num))
  have hev_v01 : ∀ᶠ k in atTop, δ ≤ ‖v0_k k - v1_k k‖ :=
    ((continuous_norm.tendsto (A₀ - A₁)).comp (hv0_lim.sub hv1_lim)).eventually
      (le_mem_nhds (by rw [norm_sub_rev]; dsimp [δ]; linarith [norm_pos_iff.mpr (sub_ne_zero.mpr hne)]))
  have hev_b0 : ∀ᶠ k in atTop, ‖f k (A₀ / 2)‖ ≤ B :=
    ((continuous_norm.tendsto (g (A₀ / 2))).comp (hlim.tendsto_at hw0B)).eventually
      (ge_mem_nhds (lt_of_le_of_lt (le_max_left ‖g (A₀ / 2)‖ ‖g (A₁ / 2)‖)
        (lt_of_lt_of_le (lt_add_one _) (le_max_right 1 _))))
  have hev_b1 : ∀ᶠ k in atTop, ‖f k (A₁ / 2)‖ ≤ B :=
    ((continuous_norm.tendsto (g (A₁ / 2))).comp (hlim.tendsto_at hw1B)).eventually
      (ge_mem_nhds (lt_of_le_of_lt (le_max_right ‖g (A₀ / 2)‖ ‖g (A₁ / 2)‖)
        (lt_of_lt_of_le (lt_add_one _) (le_max_right 1 _))))
  have hQ_lim : ∀ (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) 1), deriv g w ≠ 0 →
      Tendsto (fun k => ‖(P k).derivative.eval (f k w)‖) atTop (𝓝 ‖deriv g w‖⁻¹) := by
    intro w hw hdgw
    have h1 : Tendsto (fun k => ‖deriv (f k) w‖⁻¹) atTop (𝓝 ‖deriv g w‖⁻¹) :=
      ((continuousAt_inv₀ (norm_pos_iff.mpr hdgw).ne').tendsto.comp ((continuous_norm.tendsto _).comp (hlim_d.tendsto_at hw)))
    refine h1.congr fun k => ?_
    have hf_at := ((hinv k).2.1.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
    have hcomp := ((P k).hasDerivAt (f k w)).comp w hf_at
    have hid : HasDerivAt (fun u => (P k).eval (f k u)) 1 w :=
      (hasDerivAt_id w).congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_ball.mem_nhds hw) (hinv k).2.2.2.1)
    have hprod : ‖(P k).derivative.eval (f k w)‖ * ‖deriv (f k) w‖ = 1 := by
      have := congrArg norm (hcomp.unique hid); simpa [norm_mul] using this
    exact (eq_inv_of_mul_eq_one_left hprod).symm
  have hev_Q0 : ∀ᶠ k in atTop, Q_lo ≤ ‖(P k).derivative.eval (f k (A₀ / 2))‖ ∧
      ‖(P k).derivative.eval (f k (A₀ / 2))‖ ≤ Q_hi :=
    (hQ_lim _ hw0B hdg0_ne).eventually (Icc_mem_nhds
      (by dsimp [Q_lo]; linarith [min_le_left (‖deriv g (A₀ / 2)‖⁻¹) (‖deriv g (A₁ / 2)‖⁻¹), show 0 < ‖deriv g (A₀ / 2)‖⁻¹ by positivity])
      (by dsimp [Q_hi]; linarith [le_max_left (‖deriv g (A₀ / 2)‖⁻¹) (‖deriv g (A₁ / 2)‖⁻¹), show 0 < ‖deriv g (A₀ / 2)‖⁻¹ by positivity]))
  have hev_Q1 : ∀ᶠ k in atTop, Q_lo ≤ ‖(P k).derivative.eval (f k (A₁ / 2))‖ ∧
      ‖(P k).derivative.eval (f k (A₁ / 2))‖ ≤ Q_hi :=
    (hQ_lim _ hw1B hdg1_ne).eventually (Icc_mem_nhds
      (by dsimp [Q_lo]; linarith [min_le_right (‖deriv g (A₀ / 2)‖⁻¹) (‖deriv g (A₁ / 2)‖⁻¹), show 0 < ‖deriv g (A₁ / 2)‖⁻¹ by positivity])
      (by dsimp [Q_hi]; linarith [le_max_right (‖deriv g (A₀ / 2)‖⁻¹) (‖deriv g (A₁ / 2)‖⁻¹), show 0 < ‖deriv g (A₁ / 2)‖⁻¹ by positivity]))
  obtain ⟨k, hlin_k, hd0_k, hr0_k, hr1_k, hv0_k, hv1_k, hv01_k, hb0_k, hb1_k, hQ0_k, hQ1_k⟩ :=
    (hev_lin.and (hev_d0.and (hev_r0.and (hev_r1.and (hev_v0.and (hev_v1.and (hev_v01.and (hev_b0.and (hev_b1.and (hev_Q0.and hev_Q1)))))))))).exists
  have hshort := hprop43 (d k) hd0_k (P k) (f k) (hnorm k) (hinv k) (hD_le k)
    (A₀ / 2) (A₁ / 2) (v0_k k) (v1_k k)
    ((v0_k k - A₀ / 2) / (r0_k k : ℂ)) ((v1_k k - A₁ / 2) / (r1_k k : ℂ))
    (c0_k k) (c1_k k) (r0_k k) (r1_k k) (φ0_k k) (φ1_k k)
    (hr0_ge k) hr0_k (hr1_ge k) hr1_k
    (by rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith [hr0_ge k]), hv0_norm k, div_self (by linarith [hr0_ge k])])
    (by rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith [hr1_ge k]), hv1_norm k, div_self (by linarith [hr1_ge k])])
    (by rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (by linarith [hr0_ge k])), add_sub_cancel])
    (by rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (by linarith [hr1_ge k])), add_sub_cancel])
    hv0_k hv1_k hv01_k
    (by rw [norm_div, hA₀_S.1, Complex.norm_ofNat]; linarith [show (1 : ℝ) ≤ B from le_max_left _ _])
    (by rw [norm_div, hA₁_S.1, Complex.norm_ofNat]; linarith [show (1 : ℝ) ≤ B from le_max_left _ _])
    (by rw [(hφ0 k).1]; exact hb0_k) (by rw [(hφ1 k).1]; exact hb1_k)
    (by rw [(hφ0 k).1]; exact hQ0_k.1) (by rw [(hφ0 k).1]; exact hQ0_k.2)
    (by rw [(hφ1 k).1]; exact hQ1_k.1) (by rw [(hφ1 k).1]; exact hQ1_k.2)
    (hφ0 k).2.1 (hφ0 k).2.2.1 (hφ0 k).2.2.2.1 (hφ0 k).2.2.2.2
    (hφ1 k).2.1 (hφ1 k).2.2.1 (hφ1 k).2.2.2.1 (hφ1 k).2.2.2.2
  have hc_ge : ∀ c : ℂ, (P k).derivative.eval c = 0 → 1 / 2 ≤ ‖(P k).eval c‖ →
      (1 / 2 : ℝ) * (d k : ℝ) / J ≤ ‖c‖ := by
    intro c hcQ hPc
    have hD_ge := (dualSmaleD_attained (d k) (hd2 k) (P k) (hnorm k).1 0 (by rw [(hnorm k).2.2]; exact one_ne_zero)).2.2.2.2 c hcQ
    have hsec : ‖(P k).eval c‖ / ‖c‖ ≤ dualSmaleD0 (P k) := by
      simpa [secantRatio, (hnorm k).2.1, (hnorm k).2.2, dualSmaleD0] using hD_ge
    have hc_pos : 0 < ‖c‖ := lt_of_lt_of_le (by norm_num) (first_inverse_crit_ge_quarter (hnorm k) (hinv k) hcQ)
    have h1 : ‖(P k).eval c‖ ≤ dualSmaleD0 (P k) * ‖c‖ := (div_le_iff₀ hc_pos).mp hsec
    have h2 : (d k : ℝ) * (1 / 2) ≤ J * ‖c‖ := by nlinarith [hD_le k]
    rw [div_le_iff₀ (by linarith)]; linarith
  have hmin_ge : (1 / 2 : ℝ) * (d k : ℝ) / J ≤ min ‖c0_k k‖ ‖c1_k k‖ :=
    le_min (hc_ge _ (hc0 k).1 (by rw [(hc0 k).2]; exact hv0_k))
           (hc_ge _ (hc1 k).1 (by rw [(hc1 k).2]; exact hv1_k))
  linarith

/-! ### Part 3: Proposition 4.4 (`prop:tract`) — Twice-Punctured Covering & Universal Logarithmic Tract -/

set_option maxHeartbeats 800000 in
/-- **Proposition 4.4 (`prop:tract`, Twice-Punctured Covering & Universal Logarithmic Tract):**
    Along any normalized first-inverse-unit sequence `P_k` (`d_k → ∞`, `d_k D(P_k) ≤ J`,
    `f_k → g` locally uniformly on `𝔻`), let `A ∈ 𝕋` be the unique boundary singularity of `g`
    (Proposition 4.3), `Ω := convDomain P`, and `F := convLimit P`. Then:
    1. `HasNoHoles Ω`, `0 ∈ Ω`, `g '' ball 0 1 ⊆ Ω`, `F` is holomorphic on `Ω` with `F 0 = 0`, `deriv F 0 = 1`;
    2. `HasTwicePuncturedDiscLifting Ω F A`;
    3. There exists a holomorphic map `Ψ` on `{Re s > 0} ∪ ball 0 (1/2)` mapping `ℍ = {Re s > 0}`
       **injectively** into `Ω` with `F (Ψ s) = A (1 - exp (-s))`, `Ψ x = g ((1 - exp (-x)) A)`
       for `x > 0`, `Ψ 0 = 0`, and `‖deriv Ψ 0‖ = 1`! -/
theorem prop_4_4_covering_and_tract
    (d : ℕ → ℕ) (P : ℕ → ℂ[X]) (f : ℕ → ℂ → ℂ) (g : ℂ → ℂ) (J : ℝ)
    (hJ : 1 ≤ J) (hd2 : ∀ k, 2 ≤ d k) (hd_inf : Tendsto (fun k => (d k : ℝ)) atTop atTop)
    (hnorm : ∀ k, IsNormalized (d k) (P k))
    (hinv : ∀ k, IsFirstInverseBranch (P k) (f k) 1)
    (hD_le : ∀ k, (d k : ℝ) * dualSmaleD0 (P k) ≤ J)
    (hlim : TendstoLocallyUniformlyOn f g atTop (Metric.ball 0 1)) :
    ∃ A : ℂ, IsBoundarySingularity g A ∧
      HasNoHoles (convDomain P) ∧
      (0 : ℂ) ∈ convDomain P ∧
      MapsTo g (Metric.ball 0 1) (convDomain P) ∧
      DifferentiableOn ℂ (convLimit P) (convDomain P) ∧
      convLimit P 0 = 0 ∧ deriv (convLimit P) 0 = 1 ∧
      HasTwicePuncturedDiscLifting (convDomain P) (convLimit P) A ∧
      ∃ Ψ : ℂ → ℂ,
        DifferentiableOn ℂ Ψ ({s : ℂ | 0 < s.re} ∪ Metric.ball (0 : ℂ) (1 / 2)) ∧
        MapsTo Ψ {s : ℂ | 0 < s.re} (convDomain P) ∧
        InjOn Ψ {s : ℂ | 0 < s.re} ∧
        (∀ s : ℂ, 0 < s.re → convLimit P (Ψ s) = A * (1 - Complex.exp (-s))) ∧
        (∀ x : ℝ, 0 < x → Ψ (x : ℂ) = g (((1 - Real.exp (-x) : ℝ) : ℂ) * A)) ∧
        Ψ 0 = 0 ∧ ‖deriv Ψ 0‖ = 1 := by
  obtain ⟨A, hA_S, hA_uniq⟩ := prop_4_3_unique_boundary_singularity d P f g J hJ hd2 hd_inf hnorm hinv hD_le hlim
  have h42 := prop_4_2_nontangential_escape d P f g J (by linarith) hd2 hd_inf hnorm hinv hD_le hlim
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) :=
    hlim.differentiableOn (Eventually.of_forall fun k => (hinv k).2.1) isOpen_ball
  have hf_inj : ∀ k, InjOn (f k) (Metric.ball 0 1) := fun k u₁ hu₁ u₂ hu₂ heq => by
    rw [← (hinv k).2.2.2.1 u₁ hu₁, ← (hinv k).2.2.2.1 u₂ hu₂, heq]
  have hf'0 : ∀ k, deriv (f k) 0 = 1 := fun k => by
    have h1 := ((P k).hasDerivAt (f k 0)).comp 0 (((hinv k).2.1.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasDerivAt)
    have hid : HasDerivAt (fun u => (P k).eval (f k u)) 1 0 :=
      (hasDerivAt_id (0 : ℂ)).congr_of_eventuallyEq (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 zero_lt_one) (hinv k).2.2.2.1)
    simpa [(hinv k).2.2.1, (hnorm k).2.2] using h1.unique hid
  have hg_inj : InjOn g (Metric.ball 0 1) := by
    obtain ⟨φs, g', hφs_mono, _, hg'i, _, _, hlim', _⟩ :=
      schlicht_compactness f (fun k => (hinv k).2.1) hf_inj (fun k => (hinv k).2.2.1) hf'0
    exact hg'i.congr (fun z hz => tendsto_nhds_unique (hlim'.tendsto_at hz) ((hlim.tendsto_at hz).comp hφs_mono.tendsto_atTop))
  have hg0 : g 0 = 0 := tendsto_nhds_unique (hlim.tendsto_at (mem_ball_self zero_lt_one))
    (by simp_rw [(hinv _).2.2.1]; exact tendsto_const_nhds)
  have hdg0 : deriv g 0 = 1 := tendsto_nhds_unique
    ((tendstoLocallyUniformlyOn_deriv isOpen_ball (fun k => (hinv k).2.1) hlim).tendsto_at (mem_ball_self zero_lt_one))
    (by simp_rw [hf'0]; exact tendsto_const_nhds)
  obtain ⟨hg_maps, h0_open, hF_inv_g, hF0, hdF0⟩ :=
    image_unit_ball_subset_convDomain P f g (fun k => (hinv k).2.1) hf_inj (fun k => (hinv k).2.2.2.1)
      hg_diff hg_inj hg0 hdg0 hlim
  have h0_dom : (0 : ℂ) ∈ convDomain P := hg_maps ⟨0, mem_ball_self zero_lt_one, hg0⟩
  have hnoHoles : HasNoHoles (convDomain P) := hasNoHoles_convDomain h0_open
  have hF_diff : DifferentiableOn ℂ (convLimit P) (convDomain P) :=
    (differentiableOn_convOpen P).mono (connectedComponentIn_subset _ _)
  have hlift : HasTwicePuncturedDiscLifting (convDomain P) (convLimit P) A := by
    intro y hyΩ hFy0 hFyA
    set W : ℂ := convLimit P y
    set R_W : ℝ := min ‖W‖ ‖W - A‖
    have hRW_pos : 0 < R_W := lt_min (norm_pos_iff.mpr hFy0) (norm_pos_iff.mpr (sub_ne_zero.mpr hFyA))
    have hcrit_bd : ∀ k, ∀ c : ℂ, (P k).derivative.eval c = 0 → ‖(P k).eval c‖ ≤ J * ‖c‖ / (d k : ℝ) := by
      intro k c hc
      have hP'ne : (P k).derivative ≠ 0 := fun h0 => by
        have := congrArg (fun q : ℂ[X] => q.eval 0) h0; simp [(hnorm k).2.2] at this
      have hc_ne : c ≠ 0 := fun h0 => by rw [h0, (hnorm k).2.2] at hc; exact one_ne_zero hc
      have hfin : (secantRatios (P k) 0).Finite := by
        have hsub : criticalPoints (P k) ⊆ ((P k).derivative.roots.toFinset : Set ℂ) := fun x hx =>
          Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP'ne).mpr hx))
        exact (((P k).derivative.roots.toFinset).finite_toSet.subset hsub).image _
      have hsec : secantRatio (P k) 0 c ≤ dualSmaleD0 (P k) :=
        le_csSup hfin.bddAbove ⟨c, hc, rfl⟩
      simp only [secantRatio, (hnorm k).2.1, (hnorm k).2.2, sub_zero, mul_one, norm_div] at hsec
      have h1 : ‖(P k).eval c‖ ≤ dualSmaleD0 (P k) * ‖c‖ := (div_le_iff₀ (norm_pos_iff.mpr hc_ne)).mp hsec
      have hd_pos : (0 : ℝ) < (d k : ℝ) := Nat.cast_pos.mpr (by have := hd2 k; omega)
      rw [le_div_iff₀ hd_pos]
      have h2 := mul_le_mul_of_nonneg_right (hD_le k) (norm_nonneg c)
      nlinarith
    have hdFy_ne : deriv (convLimit P) y ≠ 0 := fun h0 =>
      hFy0 (crit_value_zero_on_convDomain P d J h0_open hdF0 hd_inf hcrit_bd hyΩ h0)
    have hF_lim_Ω : TendstoLocallyUniformlyOn (fun k z => (P k).eval z) (convLimit P) atTop (convDomain P) :=
      (tendstoLocallyUniformlyOn_convOpen P).mono (connectedComponentIn_subset _ _)
    have hF'_lim_Ω : TendstoLocallyUniformlyOn (fun k z => (P k).derivative.eval z) (deriv (convLimit P)) atTop (convDomain P) := by
      have h1 := hF_lim_Ω.deriv (Eventually.of_forall fun k => (P k).differentiable.differentiableOn) hnoHoles.1
      have heq_fn : (deriv ∘ fun k x => (P k).eval x) = fun k => (P k).derivative.eval := by
        funext k z; exact ((P k).hasDerivAt z).deriv
      rwa [heq_fn] at h1
    have hev_P'y : ∀ᶠ k in atTop, (P k).derivative.eval y ≠ 0 :=
      (hF'_lim_Ω.tendsto_at hyΩ).eventually_ne hdFy_ne
    have hPy_lim : Tendsto (fun k => (P k).eval y) atTop (𝓝 W) := hF_lim_Ω.tendsto_at hyΩ
    have hex_y : ∀ k, (P k).derivative.eval y ≠ 0 →
        ∃ (r : ℝ) (v c : ℂ) (φ : ℂ → ℂ),
          0 < r ∧ ‖v - (P k).eval y‖ = r ∧ (P k).derivative.eval c = 0 ∧ (P k).eval c = v ∧
          φ 0 = y ∧ DifferentiableOn ℂ φ (Metric.ball 0 1) ∧ InjOn φ (Metric.ball 0 1) ∧
          (∀ ξ ∈ Metric.ball (0 : ℂ) 1, (P k).eval (φ ξ) = (P k).eval y + (r : ℂ) * ξ) ∧
          Tendsto (fun s : ℝ => φ ((s : ℂ) * ((v - (P k).eval y) / (r : ℂ)))) (𝓝[<] 1) (𝓝 c) := by
      intro k hP'y
      have hQnorm := (affine_invariance (d k) (hd2 k) (P k) (hnorm k).1 y hP'y).1
      obtain ⟨h_inv, ρQ, vQ, cQ, hQinv, hQsing, _, _, _⟩ :=
        prop_3_1_lemniscate_scale_given_conformal section2_conformal_height_fact (d k) (hd2 k) _ hQnorm
      set α : ℂ := (P k).derivative.eval y
      set r : ℝ := ρQ * ‖α‖
      have hr_pos : 0 < r := mul_pos hQinv.1 (norm_pos_iff.mpr hP'y)
      set v : ℂ := (P k).eval y + α * vQ
      set c : ℂ := y + cQ
      let φ : ℂ → ℂ := fun ξ => y + h_inv (((r : ℂ) * ξ) / α)
      have hmaps_Q : MapsTo (fun ξ : ℂ => ((r : ℂ) * ξ) / α) (Metric.ball 0 1) (Metric.ball 0 ρQ) := fun ξ hξ => by
        rw [mem_ball_zero_iff, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
        dsimp [r]; rw [mul_right_comm, mul_div_cancel_right₀ _ (norm_pos_iff.mpr hP'y).ne']
        have := mem_ball_zero_iff.mp hξ; nlinarith [hQinv.1]
      have hφ_diff : DifferentiableOn ℂ φ (Metric.ball 0 1) :=
        (differentiableOn_const y).add (hQinv.2.1.comp (((differentiableOn_const (r : ℂ)).mul differentiableOn_id).div_const α) hmaps_Q)
      have hφ_inv : ∀ ξ ∈ Metric.ball (0 : ℂ) 1, (P k).eval (φ ξ) = (P k).eval y + (r : ℂ) * ξ := fun ξ hξ => by
        have h1 := hQinv.2.2.2.1 _ (hmaps_Q hξ)
        dsimp [normalizePoly] at h1
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_comp,
          Polynomial.eval_add, Polynomial.eval_X] at h1
        have h2 := congrArg (α * ·) h1
        rw [← mul_assoc, mul_inv_cancel₀ hP'y, one_mul, mul_div_cancel₀ _ hP'y] at h2
        dsimp [φ]; rw [add_comm y]; linear_combination h2
      have hφ_inj : InjOn φ (Metric.ball 0 1) := fun ξ₁ hξ₁ ξ₂ hξ₂ heq => by
        have h1 := congrArg (P k).eval heq
        rw [hφ_inv ξ₁ hξ₁, hφ_inv ξ₂ hξ₂] at h1
        exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr_pos.ne') (add_left_cancel h1)
      refine ⟨r, v, c, φ, hr_pos, by dsimp [v, r]; rw [add_sub_cancel_left, norm_mul, hQsing.1, mul_comm], ?_, ?_,
        by simp [φ, hQinv.2.2.1], hφ_diff, hφ_inj, hφ_inv, ?_⟩
      · have hdQ := hQsing.2.1; dsimp [normalizePoly] at hdQ
        have hderiv_eq : (C α⁻¹ * ((P k).comp (X + C y) - C ((P k).eval y))).derivative.eval cQ =
            α⁻¹ * (P k).derivative.eval (y + cQ) := by
          simp [Polynomial.derivative_mul, Polynomial.derivative_comp, Polynomial.eval_add, add_comm]
        rw [hderiv_eq] at hdQ
        exact (mul_eq_zero.mp hdQ).resolve_left (inv_ne_zero hP'y)
      · have hvQ := hQsing.2.2.1; dsimp [normalizePoly] at hvQ
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_comp,
          Polynomial.eval_add, Polynomial.eval_X] at hvQ
        have h2 := congrArg (α * ·) hvQ
        rw [← mul_assoc, mul_inv_cancel₀ hP'y, one_mul] at h2
        dsimp [v, c]; rw [add_comm y cQ]; linear_combination h2
      · refine (tendsto_const_nhds.add hQsing.2.2.2).congr fun s => ?_
        dsimp [φ, v]
        have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
        congr 2; rw [add_sub_cancel_left]; field_simp [hr_ne, hP'y]
    have hex_orig : ∀ k, ∃ v c₁ : ℂ, IsFirstSingularTarget (P k) (f k) 1 v c₁ := by
      intro k
      obtain ⟨f', ρ', v', c₁', hinv', hsing', _, _, _⟩ :=
        prop_3_1_lemniscate_scale_given_conformal section2_conformal_height_fact (d k) (hd2 k) (P k) (hnorm k)
      have hρ1 : ρ' = 1 := by
        by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hinv'.2.2.2.2 1 (f k) hlt (hinv k).2.1 (hinv k).2.2.1 (hinv k).2.2.2.1
        · exact (hinv k).2.2.2.2 ρ' f' hgt hinv'.2.1 hinv'.2.2.1 hinv'.2.2.2.1
      subst hρ1
      have hfeq : Set.EqOn f' (f k) (Metric.ball 0 1) := by
        have hsd0 : HasStrictDerivAt (fun u => (P k).eval u) 1 0 := by
          have h := (P k).hasStrictDerivAt 0; rwa [(hnorm k).2.2] at h
        obtain ⟨ε, hε, hball_inv⟩ := Metric.eventually_nhds_iff_ball.mp (hsd0.eventually_left_inverse one_ne_zero)
        have hev1 := ((hinv'.2.1.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).tendsto).eventually
          (by rw [hinv'.2.2.1]; exact Metric.ball_mem_nhds 0 hε)
        have hev2 := (((hinv k).2.1.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).tendsto).eventually
          (by rw [(hinv k).2.2.1]; exact Metric.ball_mem_nhds 0 hε)
        have hev_eq : f' =ᶠ[𝓝 (0 : ℂ)] f k := by
          filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one), hev1, hev2] with u hu h1 h2
          have e1 := hball_inv (f' u) h1; have e2 := hball_inv (f k u) h2
          rw [← e1, ← e2, hinv'.2.2.2.1 u hu, (hinv k).2.2.2.1 u hu]
        exact (hinv'.2.1.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
          ((hinv k).2.1.analyticOnNhd isOpen_ball) (convex_ball 0 1).isPreconnected (mem_ball_self zero_lt_one) hev_eq
      refine ⟨v', c₁', hsing'.1, hsing'.2.1, hsing'.2.2.1, hsing'.2.2.2.congr' ?_⟩
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs
      exact hfeq (by rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1.le, hsing'.1, mul_one]; exact hs.2)
    choose v0_k c0_k hsing0 using hex_orig
    have hv0_lim : Tendsto v0_k atTop (𝓝 A) := by
      rw [Metric.tendsto_atTop]; intro ε hε; by_contra hnot; push_neg at hnot
      let bad : ℕ → ℕ := Nat.rec (hnot 0).choose (fun _ prev => (hnot (prev + 1)).choose)
      have hbad_strict : StrictMono bad := strictMono_nat_of_lt_succ fun n => by
        change bad n < (hnot (bad n + 1)).choose; have := (hnot (bad n + 1)).choose_spec.1; omega
      obtain ⟨A', _, τ, hτ_mono, hA'lim⟩ := (isCompact_sphere (0 : ℂ) 1).tendsto_subseq
        (fun n => by simpa [mem_sphere_zero_iff_norm] using (hsing0 (bad n)).1)
      have hlim_sub : TendstoLocallyUniformlyOn (f ∘ bad ∘ τ) g atTop (Metric.ball 0 1) := by
        intro u hu x hx
        obtain ⟨t, ht, htu⟩ := hlim u hu x hx
        exact ⟨t, ht, (hbad_strict.comp hτ_mono).tendsto_atTop.eventually htu⟩
      have h42s := prop_4_2_nontangential_escape (d ∘ bad ∘ τ) (P ∘ bad ∘ τ) (f ∘ bad ∘ τ) g J (by linarith)
        (fun m => hd2 _) (hd_inf.comp (hbad_strict.comp hτ_mono).tendsto_atTop) (fun m => hnorm _)
        (fun m => hinv _) (fun m => hD_le _) hlim_sub
      have hA'S := h42s.2.2 (v0_k ∘ bad ∘ τ) (c0_k ∘ bad ∘ τ) A' (fun m => hsing0 _) hA'lim
      have hA'eq : A' = A := hA_uniq A' hA'S
      rw [hA'eq] at hA'lim
      obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hA'lim ε hε
      have hbad_ge : ε ≤ dist (v0_k (bad (τ M))) A := by
        cases h : τ M with
        | zero => exact (hnot 0).choose_spec.2
        | succ m => exact (hnot (bad m + 1)).choose_spec.2
      exact not_lt_of_ge hbad_ge (hM M le_rfl)
    have hr_lo_const : ∃ r_min > 0, ∀ᶠ k in atTop, ∀ (r : ℝ) (v c : ℂ) (φ : ℂ → ℂ),
        (P k).derivative.eval y ≠ 0 →
        0 < r → ‖v - (P k).eval y‖ = r → (P k).derivative.eval c = 0 → (P k).eval c = v →
        φ 0 = y → DifferentiableOn ℂ φ (Metric.ball 0 1) → InjOn φ (Metric.ball 0 1) →
        (∀ ξ ∈ Metric.ball (0 : ℂ) 1, (P k).eval (φ ξ) = (P k).eval y + (r : ℂ) * ξ) →
        Tendsto (fun s : ℝ => φ ((s : ℂ) * ((v - (P k).eval y) / (r : ℂ)))) (𝓝[<] 1) (𝓝 c) →
        r_min ≤ r := by
      have hsd := (hF_diff.analyticAt (hnoHoles.1.mem_nhds hyΩ)).hasStrictDerivAt
      let hsf := hsd.hasStrictFDerivAt_equiv hdFy_ne
      let loc := hsf.toOpenPartialHomeomorph (convLimit P)
      obtain ⟨δy, hδy_pos, hcb_sub⟩ : ∃ δy > 0, Metric.closedBall y δy ⊆ convDomain P ∩ loc.source := by
        have hopen : IsOpen (convDomain P ∩ loc.source) := hnoHoles.1.inter loc.open_source
        obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen y ⟨hyΩ, hsf.mem_toOpenPartialHomeomorph_source⟩
        exact ⟨r / 2, half_pos hr, (closedBall_subset_ball (half_lt_self hr)).trans hball⟩
      obtain ⟨z_m, hzm_sph, hzm_min⟩ := (isCompact_sphere y δy).exists_isMinOn
        (NormedSpace.sphere_nonempty.mpr hδy_pos.le)
        (continuous_norm.comp_continuousOn ((hF_diff.continuousOn.mono ((sphere_subset_closedBall.trans hcb_sub).trans Set.inter_subset_left)).sub continuousOn_const))
      set m_sph : ℝ := ‖convLimit P z_m - W‖
      have hm_sph_pos : 0 < m_sph := norm_pos_iff.mpr (sub_ne_zero.mpr fun hEq => by
        have h1 : loc z_m = loc y := hEq
        have h2 := loc.injOn (hcb_sub (sphere_subset_closedBall hzm_sph)).2 (hcb_sub (mem_closedBall_self hδy_pos.le)).2 h1
        have : ‖z_m - y‖ = δy := by simpa [mem_sphere, dist_eq_norm] using hzm_sph
        rw [h2, sub_self, norm_zero] at this; linarith)
      obtain ⟨z_d, hzd_cb, hzd_min⟩ := (isCompact_closedBall y δy).exists_isMinOn
        (nonempty_closedBall.mpr hδy_pos.le)
        (continuous_norm.comp_continuousOn ((hF_diff.analyticOnNhd hnoHoles.1).deriv.continuousOn.mono (hcb_sub.trans Set.inter_subset_left)))
      have hm_d_pos : 0 < ‖deriv (convLimit P) z_d‖ := norm_pos_iff.mpr (fun h0 => by
        have h_inj : InjOn (convLimit P) (convDomain P ∩ loc.source) := loc.injOn.mono Set.inter_subset_right
        exact deriv_ne_zero_of_injOn (hnoHoles.1.inter loc.open_source)
          (hF_diff.mono Set.inter_subset_left) h_inj z_d (hcb_sub hzd_cb) h0)
      have hev_F := (Metric.tendstoUniformlyOn_iff.mp ((tendstoLocallyUniformlyOn_iff_forall_isCompact hnoHoles.1).mp hF_lim_Ω
        (Metric.closedBall y δy) (hcb_sub.trans Set.inter_subset_left) (isCompact_closedBall y δy)) (m_sph / 4) (by positivity))
      have hev_F' := (Metric.tendstoUniformlyOn_iff.mp ((tendstoLocallyUniformlyOn_iff_forall_isCompact hnoHoles.1).mp hF'_lim_Ω
        (Metric.closedBall y δy) (hcb_sub.trans Set.inter_subset_left) (isCompact_closedBall y δy)) (‖deriv (convLimit P) z_d‖ / 2) (by positivity))
      refine ⟨m_sph / 4, by positivity, ?_⟩
      filter_upwards [hev_F, hev_F'] with k hkF hkF' r v c φ _ hr0 hv_r hcQ hcv hφ0 hφd hφi hφinv hφend
      by_contra hlt; push_neg at hlt
      have hstay : ∀ s ∈ Set.Ico (0 : ℝ) 1, φ ((s : ℂ) * ((v - (P k).eval y) / (r : ℂ))) ∈ Metric.ball y δy := by
        intro s hs
        by_contra hout
        let γ : ℝ → ℂ := fun t => φ ((t : ℂ) * ((v - (P k).eval y) / (r : ℂ)))
        have hγ_cont : ContinuousOn γ (Set.Icc 0 s) := by
          refine hφd.continuousOn.comp (by fun_prop) fun t ht => ?_
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1, norm_div,
            Complex.norm_real, Real.norm_of_nonneg hr0.le, hv_r, div_self hr0.ne', mul_one]
          exact lt_of_le_of_lt ht.2 hs.2
        have h0_in : dist (γ 0) y < δy := by simp [γ, hφ0, hδy_pos]
        have hs_out : δy ≤ dist (γ s) y := not_lt.mp (by simpa [mem_ball] using hout)
        obtain ⟨t₀, ht₀, ht₀_eq⟩ := intermediate_value_Icc hs.1 ((continuous_id.dist continuous_const).continuousOn.comp hγ_cont (mapsTo_univ _ _))
          ⟨h0_in.le, hs_out⟩
        have ht₀_sph : γ t₀ ∈ Metric.sphere y δy := mem_sphere.mpr ht₀_eq
        have hFt0 : m_sph ≤ ‖convLimit P (γ t₀) - W‖ := hzm_min ht₀_sph
        have hdiff_F : ‖convLimit P (γ t₀) - (P k).eval (γ t₀)‖ < m_sph / 4 := by
          simpa [dist_eq_norm] using hkF (γ t₀) (sphere_subset_closedBall ht₀_sph)
        have hPt0 : ‖(P k).eval (γ t₀) - W‖ < m_sph / 2 := by
          have ht₀_B : (t₀ : ℂ) * ((v - (P k).eval y) / (r : ℂ)) ∈ Metric.ball (0 : ℂ) 1 := by
            rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht₀.1, norm_div,
              Complex.norm_real, Real.norm_of_nonneg hr0.le, hv_r, div_self hr0.ne', mul_one]
            exact lt_of_le_of_lt ht₀.2 hs.2
          have heq : (P k).eval (γ t₀) - (P k).eval y = (t₀ : ℂ) * (v - (P k).eval y) := by
            dsimp [γ]; rw [hφinv _ ht₀_B, add_sub_cancel_left]; field_simp [Complex.ofReal_ne_zero.mpr hr0.ne']
          have h1 : ‖(P k).eval (γ t₀) - (P k).eval y‖ < m_sph / 4 := by
            rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht₀.1, hv_r]
            have : t₀ < 1 := lt_of_le_of_lt ht₀.2 hs.2; nlinarith
          have h2 : ‖(P k).eval y - W‖ < m_sph / 4 := by
            simpa [W, dist_eq_norm, norm_sub_rev] using hkF y (mem_closedBall_self hδy_pos.le)
          calc ‖(P k).eval (γ t₀) - W‖ = ‖((P k).eval (γ t₀) - (P k).eval y) + ((P k).eval y - W)‖ := by ring_nf
            _ ≤ ‖(P k).eval (γ t₀) - (P k).eval y‖ + ‖(P k).eval y - W‖ := norm_add_le _ _
            _ < m_sph / 2 := by linarith
        have htri : ‖convLimit P (γ t₀) - W‖ ≤ ‖convLimit P (γ t₀) - (P k).eval (γ t₀)‖ + ‖(P k).eval (γ t₀) - W‖ := by
          calc _ = ‖(convLimit P (γ t₀) - (P k).eval (γ t₀)) + ((P k).eval (γ t₀) - W)‖ := by ring_nf
            _ ≤ _ := norm_add_le _ _
        linarith
      have hc_cb : c ∈ Metric.closedBall y δy :=
        isClosed_closedBall.mem_of_tendsto hφend (Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one)
          fun s hs => ball_subset_closedBall (hstay s ⟨hs.1.le, hs.2⟩))
      have h1 : ‖deriv (convLimit P) c‖ ≥ ‖deriv (convLimit P) z_d‖ := hzd_min hc_cb
      have h2 : ‖deriv (convLimit P) c - (P k).derivative.eval c‖ < ‖deriv (convLimit P) z_d‖ / 2 := by
        simpa [dist_eq_norm] using hkF' c hc_cb
      rw [hcQ, sub_zero] at h2; linarith
    obtain ⟨r_min, hr_min_pos, hev_rmin⟩ := hr_lo_const
    have hliminf_r : ∀ ρ' : ℝ, 0 < ρ' → ρ' < R_W →
        ∀ᶠ k in atTop, ∃ (ψ : ℂ → ℂ),
          DifferentiableOn ℂ ψ (Metric.ball W ρ') ∧ InjOn ψ (Metric.ball W ρ') ∧
          ψ ((P k).eval y) = y ∧ ∀ u ∈ Metric.ball W ρ', (P k).eval (ψ u) = u := by
      intro ρ' hρ'0 hρ'RW
      set gap : ℝ := (R_W - ρ') / 3
      have hgap_pos : 0 < gap := by dsimp [gap]; linarith
      set ρ'' : ℝ := ρ' + gap
      have hρ''_lt : ρ'' < R_W := by dsimp [ρ'', gap]; linarith
      have hev_gt : ∀ᶠ k in atTop, ∀ (r : ℝ) (v c : ℂ) (φ : ℂ → ℂ),
          (P k).derivative.eval y ≠ 0 →
          0 < r → ‖v - (P k).eval y‖ = r → (P k).derivative.eval c = 0 → (P k).eval c = v →
          φ 0 = y → DifferentiableOn ℂ φ (Metric.ball 0 1) → InjOn φ (Metric.ball 0 1) →
          (∀ ξ ∈ Metric.ball (0 : ℂ) 1, (P k).eval (φ ξ) = (P k).eval y + (r : ℂ) * ξ) →
          Tendsto (fun s : ℝ => φ ((s : ℂ) * ((v - (P k).eval y) / (r : ℂ)))) (𝓝[<] 1) (𝓝 c) →
          ρ'' < r := by
        by_contra hnot
        rw [Filter.not_eventually] at hnot
        have hex_sub : ∀ n : ℕ, ∃ k ≥ n, ∃ (r : ℝ) (v c : ℂ) (φ : ℂ → ℂ),
            (P k).derivative.eval y ≠ 0 ∧ 0 < r ∧ ‖v - (P k).eval y‖ = r ∧
            (P k).derivative.eval c = 0 ∧ (P k).eval c = v ∧ φ 0 = y ∧
            DifferentiableOn ℂ φ (Metric.ball 0 1) ∧ InjOn φ (Metric.ball 0 1) ∧
            (∀ ξ ∈ Metric.ball (0 : ℂ) 1, (P k).eval (φ ξ) = (P k).eval y + (r : ℂ) * ξ) ∧
            Tendsto (fun s : ℝ => φ ((s : ℂ) * ((v - (P k).eval y) / (r : ℂ)))) (𝓝[<] 1) (𝓝 c) ∧
            r ≤ ρ'' := by
          intro n
          obtain ⟨k, hkn, hk⟩ := Filter.frequently_atTop.mp hnot n
          push_neg at hk
          rcases hk with ⟨r, v, c, φ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
          exact ⟨k, hkn, r, v, c, φ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
        let bad : ℕ → ℕ := Nat.rec (hex_sub 0).choose (fun _ prev => (hex_sub (prev + 1)).choose)
        have hbad_strict : StrictMono bad := strictMono_nat_of_lt_succ fun n => by
          change bad n < (hex_sub (bad n + 1)).choose; have := (hex_sub (bad n + 1)).choose_spec.1; omega
        have hbad_data : ∀ n, ∃ (r : ℝ) (v c : ℂ) (φ : ℂ → ℂ),
            (P (bad n)).derivative.eval y ≠ 0 ∧ 0 < r ∧ ‖v - (P (bad n)).eval y‖ = r ∧
            (P (bad n)).derivative.eval c = 0 ∧ (P (bad n)).eval c = v ∧ φ 0 = y ∧
            DifferentiableOn ℂ φ (Metric.ball 0 1) ∧ InjOn φ (Metric.ball 0 1) ∧
            (∀ ξ ∈ Metric.ball (0 : ℂ) 1, (P (bad n)).eval (φ ξ) = (P (bad n)).eval y + (r : ℂ) * ξ) ∧
            Tendsto (fun s : ℝ => φ ((s : ℂ) * ((v - (P (bad n)).eval y) / (r : ℂ)))) (𝓝[<] 1) (𝓝 c) ∧
            r ≤ ρ'' := fun n => by
          cases n with
          | zero => exact (hex_sub 0).choose_spec.2
          | succ m => exact (hex_sub (bad m + 1)).choose_spec.2
        choose r_b v_b c_b φ_b hP'y_b hr0_b hv_r_b hcQ_b hcv_b hφ0_b hφd_b hφi_b hφinv_b hφend_b hr_le_b using hbad_data
        let a_b : ℝ := min (1 / 2) (gap / 2)
        let δ_b : ℝ := gap / 2
        let B_b : ℝ := max (‖W‖ + gap + 1) (‖y‖ + 1)
        let t_lo_b : ℝ := min 1 r_min
        let t_hi_b : ℝ := max 1 ρ''
        let Q_lo_b : ℝ := min 1 (‖deriv (convLimit P) y‖ / 2)
        let Q_hi_b : ℝ := max 1 (2 * ‖deriv (convLimit P) y‖)
        have ha_b_pos : 0 < a_b := lt_min (by norm_num) (half_pos hgap_pos)
        have hδ_b_pos : 0 < δ_b := half_pos hgap_pos
        have hB_b_nn : 0 ≤ B_b := le_trans (by positivity) (le_max_left _ _)
        have ht_lo_pos : 0 < t_lo_b := lt_min zero_lt_one hr_min_pos
        have ht_lo_le : t_lo_b ≤ t_hi_b := (min_le_left (1 : ℝ) r_min).trans (le_max_left (1 : ℝ) ρ'')
        have hQ_lo_pos : 0 < Q_lo_b := lt_min zero_lt_one (half_pos (norm_pos_iff.mpr hdFy_ne))
        have hQ_lo_le : Q_lo_b ≤ Q_hi_b := (min_le_left (1 : ℝ) (‖deriv (convLimit P) y‖ / 2)).trans (le_max_left (1 : ℝ) (2 * ‖deriv (convLimit P) y‖))
        obtain ⟨C, d₀, hC_pos, _, hprop43⟩ := prop_4_3_coalescence_short_endpoint hJ
          ha_b_pos hδ_b_pos hB_b_nn ht_lo_pos ht_lo_le hQ_lo_pos hQ_lo_le
        have hev_lin := ((tendsto_natCast_atTop_iff.mp hd_inf).comp hbad_strict.tendsto_atTop).eventually
          (eventually_coalescence_bound_lt_linear (a := a_b) (J := J) ha_b_pos (by linarith) hC_pos.le)
        have hev_d0 : ∀ᶠ n in atTop, d₀ ≤ d (bad n) :=
          ((tendsto_natCast_atTop_iff.mp hd_inf).comp hbad_strict.tendsto_atTop).eventually_ge_atTop d₀
        have hev_Py : ∀ᶠ n in atTop, ‖(P (bad n)).eval y - W‖ < gap / 4 :=
          ((hPy_lim.comp hbad_strict.tendsto_atTop).eventually (Metric.ball_mem_nhds W (show 0 < gap / 4 by positivity))).mono
            fun n hn => by simpa [Function.comp_def, mem_ball, dist_eq_norm] using hn
        have hev_v0 : ∀ᶠ n in atTop, ‖v0_k (bad n) - A‖ < gap / 4 :=
          ((hv0_lim.comp hbad_strict.tendsto_atTop).eventually (Metric.ball_mem_nhds A (show 0 < gap / 4 by positivity))).mono
            fun n hn => by simpa [Function.comp_def, mem_ball, dist_eq_norm] using hn
        have hev_Q : ∀ᶠ n in atTop, Q_lo_b ≤ ‖(P (bad n)).derivative.eval y‖ ∧ ‖(P (bad n)).derivative.eval y‖ ≤ Q_hi_b :=
          ((continuous_norm.tendsto _).comp ((hF'_lim_Ω.tendsto_at hyΩ).comp hbad_strict.tendsto_atTop)).eventually
            (Icc_mem_nhds (by dsimp [Q_lo_b]; linarith [min_le_right 1 (‖deriv (convLimit P) y‖ / 2), norm_pos_iff.mpr hdFy_ne])
              (by dsimp [Q_hi_b]; linarith [le_max_right 1 (2 * ‖deriv (convLimit P) y‖), norm_pos_iff.mpr hdFy_ne]))
        have hev_rm := hbad_strict.tendsto_atTop.eventually hev_rmin
        obtain ⟨n, hlin_n, hd0_n, hPy_n, hv0_n, hQ_n, hrm_n⟩ :=
          (hev_lin.and (hev_d0.and (hev_Py.and (hev_v0.and (hev_Q.and hev_rm))))).exists
        have hr_ge_min : r_min ≤ r_b n :=
          hrm_n (r_b n) (v_b n) (c_b n) (φ_b n) (hP'y_b n) (hr0_b n) (hv_r_b n) (hcQ_b n) (hcv_b n)
            (hφ0_b n) (hφd_b n) (hφi_b n) (hφinv_b n) (hφend_b n)
        have hvb_a : a_b ≤ ‖v_b n‖ := by
          have htri : ‖W‖ ≤ ‖v_b n‖ + ‖v_b n - (P (bad n)).eval y‖ + ‖(P (bad n)).eval y - W‖ := by
            calc ‖W‖ = ‖v_b n - (v_b n - (P (bad n)).eval y) - ((P (bad n)).eval y - W)‖ := by ring_nf
              _ ≤ ‖v_b n - (v_b n - (P (bad n)).eval y)‖ + ‖(P (bad n)).eval y - W‖ := norm_sub_le _ _
              _ ≤ ‖v_b n‖ + ‖v_b n - (P (bad n)).eval y‖ + ‖(P (bad n)).eval y - W‖ := by linarith [norm_sub_le (v_b n) (v_b n - (P (bad n)).eval y)]
          have hW_ge : R_W ≤ ‖W‖ := min_le_left _ _
          rw [hv_r_b n] at htri
          dsimp [a_b, ρ'', gap] at htri hr_le_b hPy_n ⊢
          linarith [hr_le_b n, min_le_right (1 / 2 : ℝ) (gap / 2)]
        have hvb_v0 : δ_b ≤ ‖v_b n - v0_k (bad n)‖ := by
          have htri : ‖W - A‖ ≤ ‖v_b n - v0_k (bad n)‖ + ‖v_b n - (P (bad n)).eval y‖ +
              ‖(P (bad n)).eval y - W‖ + ‖v0_k (bad n) - A‖ := by
            calc ‖W - A‖ = ‖(v_b n - v0_k (bad n)) - (v_b n - (P (bad n)).eval y) - ((P (bad n)).eval y - W) + (v0_k (bad n) - A)‖ := by ring_nf
              _ ≤ ‖(v_b n - v0_k (bad n)) - (v_b n - (P (bad n)).eval y) - ((P (bad n)).eval y - W)‖ + ‖v0_k (bad n) - A‖ := norm_add_le _ _
              _ ≤ ‖(v_b n - v0_k (bad n)) - (v_b n - (P (bad n)).eval y)‖ + ‖(P (bad n)).eval y - W‖ + ‖v0_k (bad n) - A‖ := by linarith [norm_sub_le ((v_b n - v0_k (bad n)) - (v_b n - (P (bad n)).eval y)) ((P (bad n)).eval y - W)]
              _ ≤ ‖v_b n - v0_k (bad n)‖ + ‖v_b n - (P (bad n)).eval y‖ + ‖(P (bad n)).eval y - W‖ + ‖v0_k (bad n) - A‖ := by linarith [norm_sub_le (v_b n - v0_k (bad n)) (v_b n - (P (bad n)).eval y)]
          have hWA_ge : R_W ≤ ‖W - A‖ := min_le_right _ _
          rw [hv_r_b n] at htri
          dsimp [δ_b, ρ'', gap] at htri hr_le_b hPy_n hv0_n ⊢
          linarith [hr_le_b n]
        have hshort := hprop43 (d (bad n)) hd0_n (P (bad n)) (f (bad n)) (hnorm (bad n)) (hinv (bad n)) (hD_le (bad n))
          ((P (bad n)).eval y) 0 (v_b n) (v0_k (bad n))
          ((v_b n - (P (bad n)).eval y) / (r_b n : ℂ)) (v0_k (bad n))
          (c_b n) (c0_k (bad n)) (r_b n) 1 (φ_b n) (f (bad n))
          (le_trans (min_le_right _ _) hr_ge_min) (le_trans (hr_le_b n) (le_max_right _ _))
          (min_le_left _ _) (le_max_left _ _)
          (by rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hr0_b n).le, hv_r_b n, div_self (hr0_b n).ne'])
          (hsing0 (bad n)).1
          (by rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hr0_b n).ne'), add_sub_cancel])
          (by simp)
          hvb_a (by rw [(hsing0 (bad n)).1]; dsimp [a_b]; linarith [min_le_left (1 / 2 : ℝ) (gap / 2)]) hvb_v0
          (by dsimp [B_b]; have := norm_sub_norm_le ((P (bad n)).eval y) W; linarith [le_max_left (‖W‖ + gap + 1) (‖y‖ + 1)])
          (by rw [norm_zero]; exact hB_b_nn)
          (by rw [hφ0_b n]; dsimp [B_b]; linarith [le_max_right (‖W‖ + gap + 1) (‖y‖ + 1)])
          (by rw [(hinv (bad n)).2.2.1, norm_zero]; exact hB_b_nn)
          (by rw [hφ0_b n]; exact hQ_n.1) (by rw [hφ0_b n]; exact hQ_n.2)
          (by rw [(hinv (bad n)).2.2.1, (hnorm (bad n)).2.2, norm_one]; exact min_le_left _ _)
          (by rw [(hinv (bad n)).2.2.1, (hnorm (bad n)).2.2, norm_one]; exact le_max_left _ _)
          (hφd_b n) (hφi_b n) (hφinv_b n) (hφend_b n)
          (hinv (bad n)).2.1 (hf_inj (bad n)) (fun ξ hξ => by simpa using (hinv (bad n)).2.2.2.1 ξ hξ)
          (hsing0 (bad n)).2.2.2
        have hc_ge : ∀ c : ℂ, (P (bad n)).derivative.eval c = 0 → a_b ≤ ‖(P (bad n)).eval c‖ →
            a_b * (d (bad n) : ℝ) / J ≤ ‖c‖ := by
          intro c hcQ hPc
          have hD_ge := (dualSmaleD_attained (d (bad n)) (hd2 (bad n)) (P (bad n)) (hnorm (bad n)).1 0
            (by rw [(hnorm (bad n)).2.2]; exact one_ne_zero)).2.2.2.2 c hcQ
          have hsec : ‖(P (bad n)).eval c‖ / ‖c‖ ≤ dualSmaleD0 (P (bad n)) := by
            simpa [secantRatio, (hnorm (bad n)).2.1, (hnorm (bad n)).2.2, dualSmaleD0] using hD_ge
          have hc_pos : 0 < ‖c‖ := lt_of_lt_of_le (by norm_num) (first_inverse_crit_ge_quarter (hnorm (bad n)) (hinv (bad n)) hcQ)
          have h1 : ‖(P (bad n)).eval c‖ ≤ dualSmaleD0 (P (bad n)) * ‖c‖ := (div_le_iff₀ hc_pos).mp hsec
          have h2 : (d (bad n) : ℝ) * a_b ≤ J * ‖c‖ := by nlinarith [hD_le (bad n)]
          rw [div_le_iff₀ (by linarith)]; linarith
        have hmin_ge : a_b * (d (bad n) : ℝ) / J ≤ min ‖c_b n‖ ‖c0_k (bad n)‖ :=
          le_min (hc_ge _ (hcQ_b n) (by rw [hcv_b n]; exact hvb_a))
                 (hc_ge _ (hsing0 (bad n)).2.1 (by rw [(hsing0 (bad n)).2.2.1, (hsing0 (bad n)).1]; dsimp [a_b]; linarith [min_le_left (1 / 2 : ℝ) (gap / 2)]))
        dsimp only [Function.comp_def] at hlin_n
        linarith
      have hev_Py := hPy_lim.eventually (Metric.ball_mem_nhds W hgap_pos)
      filter_upwards [hev_P'y, hev_gt, hev_Py] with k hP'y hgt hPyW
      obtain ⟨r, v, c, φ, hr0, hvr, hcQ, hcv, hφ0, hφd, hφi, hφinv, hφend⟩ := hex_y k hP'y
      have hr_gt : ρ'' < r := hgt r v c φ hP'y hr0 hvr hcQ hcv hφ0 hφd hφi hφinv hφend
      let ψ : ℂ → ℂ := fun u => φ ((u - (P k).eval y) / (r : ℂ))
      have hmaps : MapsTo (fun u : ℂ => (u - (P k).eval y) / (r : ℂ)) (Metric.ball W ρ') (Metric.ball 0 1) := fun u hu => by
        rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hr0.le, div_lt_one hr0]
        have h1 : ‖u - W‖ < ρ' := by simpa [mem_ball, dist_eq_norm] using hu
        have h2 : ‖(P k).eval y - W‖ < gap := by simpa [mem_ball, dist_eq_norm] using hPyW
        calc ‖u - (P k).eval y‖ = ‖(u - W) - ((P k).eval y - W)‖ := by ring_nf
          _ ≤ ‖u - W‖ + ‖(P k).eval y - W‖ := norm_sub_le _ _
          _ < r := by dsimp [ρ''] at hr_gt; linarith
      refine ⟨ψ, hφd.comp ((differentiableOn_id.sub (differentiableOn_const _)).div_const _) hmaps,
        fun u₁ hu₁ u₂ hu₂ heq => by
          have h1 := hφi (hmaps hu₁) (hmaps hu₂) heq
          exact sub_left_inj.mp ((div_left_inj' (Complex.ofReal_ne_zero.mpr hr0.ne')).mp h1),
        by simp [ψ, hφ0],
        fun u hu => by dsimp [ψ]; rw [hφinv _ (hmaps hu), mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr0.ne'), add_sub_cancel]⟩
    have hex_on_rho : ∀ ρ' : ℝ, 0 < ρ' → ρ' < R_W →
        ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (Metric.ball W ρ') ∧
          MapsTo h (Metric.ball W ρ') (convDomain P) ∧
          h W = y ∧ ∀ w ∈ Metric.ball W ρ', convLimit P (h w) = w := by
      intro ρ' hρ'0 hρ'RW
      set ρ'' : ℝ := (ρ' + R_W) / 2
      have hρ''_gt : ρ' < ρ'' := by dsimp [ρ'']; linarith
      have hρ''_lt : ρ'' < R_W := by dsimp [ρ'']; linarith
      obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.mp ((hliminf_r ρ'' (by linarith) hρ''_lt).and
        ((hPy_lim.eventually (Metric.ball_mem_nhds W (show 0 < (ρ'' - ρ') / 2 by linarith))).and hev_P'y))
      choose ψ2 hψ2d hψ2i hψ2y hψ2inv using fun m => (hN2 (N2 + m) (Nat.le_add_right N2 m)).1
      let r_s : ℝ := (ρ' + ρ'') / 2
      have hr_s_pos : 0 < r_s := by dsimp [r_s]; linarith
      have hmaps_s : ∀ m, MapsTo (fun ξ : ℂ => (P (N2 + m)).eval y + (r_s : ℂ) * ξ) (Metric.ball 0 1) (Metric.ball W ρ'') := fun m ξ hξ => by
        rw [mem_ball, dist_eq_norm]
        have h1 : ‖(P (N2 + m)).eval y - W‖ < (ρ'' - ρ') / 2 := by simpa [mem_ball, dist_eq_norm] using (hN2 (N2 + m) (Nat.le_add_right N2 m)).2.1
        have h2 : ‖ξ‖ < 1 := mem_ball_zero_iff.mp hξ
        calc ‖(P (N2 + m)).eval y + (r_s : ℂ) * ξ - W‖ = ‖((P (N2 + m)).eval y - W) + (r_s : ℂ) * ξ‖ := by ring_nf
          _ ≤ ‖(P (N2 + m)).eval y - W‖ + ‖(r_s : ℂ) * ξ‖ := norm_add_le _ _
          _ = ‖(P (N2 + m)).eval y - W‖ + r_s * ‖ξ‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_s_pos.le]
          _ < ρ'' := by dsimp [r_s]; nlinarith
      have hdψ2_y : ∀ m, deriv (ψ2 m) ((P (N2 + m)).eval y) = ((P (N2 + m)).derivative.eval y)⁻¹ := fun m => by
        have hmem := hmaps_s m (mem_ball_self zero_lt_one); simp only [mul_zero, add_zero] at hmem
        have h1 := ((P (N2 + m)).hasDerivAt (ψ2 m ((P (N2 + m)).eval y))).comp _
          (((hψ2d m).differentiableAt (isOpen_ball.mem_nhds hmem)).hasDerivAt)
        have hid : HasDerivAt (fun u => (P (N2 + m)).eval (ψ2 m u)) 1 ((P (N2 + m)).eval y) :=
          (hasDerivAt_id _).congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_ball.mem_nhds hmem) (hψ2inv m))
        have hprod : (P (N2 + m)).derivative.eval y * deriv (ψ2 m) ((P (N2 + m)).eval y) = 1 := by
          simpa [Function.comp_def, hψ2y m] using h1.unique hid
        exact eq_inv_of_mul_eq_one_right hprod
      let S_m : ℕ → ℂ → ℂ := fun m ξ =>
        (ψ2 m ((P (N2 + m)).eval y + (r_s : ℂ) * ξ) - y) * ((P (N2 + m)).derivative.eval y / (r_s : ℂ))
      have hSm_diff : ∀ m, DifferentiableOn ℂ (S_m m) (Metric.ball 0 1) := fun m =>
        (((hψ2d m).comp ((differentiableOn_const _).add ((differentiableOn_const (r_s : ℂ)).mul differentiableOn_id)) (hmaps_s m)).sub
          (differentiableOn_const y)).mul (differentiableOn_const _)
      have hSm_inj : ∀ m, InjOn (S_m m) (Metric.ball 0 1) := fun m ξ₁ hξ₁ ξ₂ hξ₂ heq => by
        have hne : (P (N2 + m)).derivative.eval y / (r_s : ℂ) ≠ 0 :=
          div_ne_zero (hN2 (N2 + m) (Nat.le_add_right N2 m)).2.2 (Complex.ofReal_ne_zero.mpr hr_s_pos.ne')
        have h1 := sub_left_inj.mp (mul_right_cancel₀ hne heq)
        have h2 := hψ2i m (hmaps_s m hξ₁) (hmaps_s m hξ₂) h1
        exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr_s_pos.ne') (add_left_cancel h2)
      have hSm0 : ∀ m, S_m m 0 = 0 := fun m => by dsimp [S_m]; simp [hψ2y m]
      have hdSm0 : ∀ m, deriv (S_m m) 0 = 1 := fun m => by
        have hmem := hmaps_s m (mem_ball_self zero_lt_one); simp only [mul_zero, add_zero] at hmem
        have hlin : HasDerivAt (fun ξ : ℂ => (P (N2 + m)).eval y + (r_s : ℂ) * ξ) (r_s : ℂ) 0 := by
          have h0 : HasDerivAt (fun ξ : ℂ => (r_s : ℂ) * ξ) ((r_s : ℂ) * 1) 0 :=
            (hasDerivAt_id (0 : ℂ)).const_mul (r_s : ℂ)
          rw [mul_one] at h0
          exact h0.const_add ((P (N2 + m)).eval y)
        have hψd : HasDerivAt (ψ2 m) (deriv (ψ2 m) ((P (N2 + m)).eval y + (r_s : ℂ) * 0)) ((P (N2 + m)).eval y + (r_s : ℂ) * 0) := by
          simpa using ((hψ2d m).differentiableAt (isOpen_ball.mem_nhds hmem)).hasDerivAt
        have hcomp := hψd.comp (0 : ℂ) hlin
        have h1 := ((hcomp.sub_const y).mul_const ((P (N2 + m)).derivative.eval y / (r_s : ℂ))).deriv
        change deriv (fun x => ((ψ2 m ∘ fun ξ => (P (N2 + m)).eval y + (r_s : ℂ) * ξ) x - y) * ((P (N2 + m)).derivative.eval y / (r_s : ℂ))) 0 = 1
        simp only [mul_zero, add_zero] at h1
        rw [h1, hdψ2_y m]
        have hP'ne := (hN2 (N2 + m) (Nat.le_add_right N2 m)).2.2
        have hrs_ne : (r_s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_s_pos.ne'
        field_simp [hP'ne, hrs_ne]
      obtain ⟨τs, S_inf, hτs_mono, hS_inf_diff, hS_inf_inj, hS_inf0, hdS_inf0, hS_inf_lim, _⟩ :=
        schlicht_compactness S_m hSm_diff hSm_inj hSm0 hdSm0
      let h : ℂ → ℂ := fun w => y + ((r_s : ℂ) / deriv (convLimit P) y) * S_inf ((w - W) / (r_s : ℂ))
      have hmaps_W : MapsTo (fun w : ℂ => (w - W) / (r_s : ℂ)) (Metric.ball W ρ') (Metric.ball 0 1) := fun w hw => by
        rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hr_s_pos.le, div_lt_one hr_s_pos]
        have : ‖w - W‖ < ρ' := by simpa [mem_ball, dist_eq_norm] using hw
        dsimp [r_s]; linarith
      have hh_diff : DifferentiableOn ℂ h (Metric.ball W ρ') :=
        (differentiableOn_const y).add ((differentiableOn_const _).mul
          (hS_inf_diff.comp ((differentiableOn_id.sub (differentiableOn_const W)).div_const _) hmaps_W))
      have hh_inj : InjOn h (Metric.ball W ρ') := fun w₁ hw₁ w₂ hw₂ heq => by
        have h1 := mul_left_cancel₀ (div_ne_zero (Complex.ofReal_ne_zero.mpr hr_s_pos.ne') hdFy_ne) (add_left_cancel heq)
        exact sub_left_inj.mp ((div_left_inj' (Complex.ofReal_ne_zero.mpr hr_s_pos.ne')).mp (hS_inf_inj (hmaps_W hw₁) (hmaps_W hw₂) h1))
      have hhW : h W = y := by simp [h, hS_inf0]
      have hψ2_full_lim : TendstoLocallyUniformlyOn ψ2 h atTop (Metric.ball W ρ') := by
        have hS_lim_full : TendstoLocallyUniformlyOn S_m S_inf atTop (Metric.ball 0 1) := by
          rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
          intro K hKB hKcomp
          rw [Metric.tendstoUniformlyOn_iff]
          intro ε hε; by_contra hnot; rw [Filter.not_eventually] at hnot
          have hbad : ∀ n : ℕ, ∃ m ≥ n, ∃ ξ ∈ K, ε ≤ dist (S_inf ξ) (S_m m ξ) := by
            intro n; obtain ⟨m, hmn, hm⟩ := Filter.frequently_atTop.mp hnot n; push_neg at hm; exact ⟨m, hmn, hm⟩
          let sub : ℕ → ℕ := Nat.rec (hbad 0).choose (fun _ prev => (hbad (prev + 1)).choose)
          have hsub_s : StrictMono sub := strictMono_nat_of_lt_succ fun n => by
            change sub n < (hbad (sub n + 1)).choose; have := (hbad (sub n + 1)).choose_spec.1; omega
          obtain ⟨τ', S', hτ'_mono, hS'_diff, _, hS'0, _, hS'_lim, _⟩ :=
            schlicht_compactness (S_m ∘ sub) (fun n => hSm_diff _) (fun n => hSm_inj _) (fun n => hSm0 _) (fun n => hdSm0 _)
          have hP_eval_lim : ∀ (sub' : ℕ → ℕ) (S_lim : ℂ → ℂ), StrictMono sub' →
              DifferentiableOn ℂ S_lim (Metric.ball 0 1) → S_lim 0 = 0 →
              TendstoLocallyUniformlyOn (fun k => S_m (sub' k)) S_lim atTop (Metric.ball 0 1) →
              ∀ᶠ ξ in 𝓝 (0 : ℂ), convLimit P (y + ((r_s : ℂ) / deriv (convLimit P) y) * S_lim ξ) = W + (r_s : ℂ) * ξ := by
            intro sub' S_lim hsub' hSld hSl0 hSl_lim
            have hcont0 : ContinuousAt (fun ξ => y + ((r_s : ℂ) / deriv (convLimit P) y) * S_lim ξ) 0 :=
              continuousAt_const.add (continuousAt_const.mul (hSld.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))))
            obtain ⟨δ0, hδ0, hball_Ω⟩ := Metric.isOpen_iff.mp hnoHoles.1 y hyΩ
            have hmaps_δ0 : ∀ᶠ ξ in 𝓝 (0 : ℂ), y + ((r_s : ℂ) / deriv (convLimit P) y) * S_lim ξ ∈ Metric.ball y (δ0 / 2) :=
              hcont0.tendsto.eventually (by simp only [hSl0, mul_zero, add_zero]; exact Metric.ball_mem_nhds y (half_pos hδ0))
            filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one), hmaps_δ0] with ξ hξB hξy
            set z_ξ := y + ((r_s : ℂ) / deriv (convLimit P) y) * S_lim ξ
            have hshift_top : Tendsto (fun k => N2 + sub' k) atTop atTop :=
              ((tendsto_add_atTop_nat N2).comp hsub'.tendsto_atTop).congr (fun k => add_comm _ _)
            have hz_lim : Tendsto (fun k => ψ2 (sub' k) ((P (N2 + sub' k)).eval y + (r_s : ℂ) * ξ)) atTop (𝓝 z_ξ) := by
              have hP'lim : Tendsto (fun k => ((P (N2 + sub' k)).derivative.eval y)⁻¹) atTop (𝓝 (deriv (convLimit P) y)⁻¹) :=
                (continuousAt_inv₀ hdFy_ne).tendsto.comp ((hF'_lim_Ω.tendsto_at hyΩ).comp hshift_top)
              have h1 := (tendsto_const_nhds (x := y)).add (((tendsto_const_nhds (x := (r_s : ℂ))).mul hP'lim).mul (hSl_lim.tendsto_at hξB))
              have h2 : y + ((r_s : ℂ) * (deriv (convLimit P) y)⁻¹) * S_lim ξ = z_ξ := by dsimp [z_ξ]; ring
              rw [h2] at h1
              refine h1.congr fun k => ?_
              dsimp [S_m]
              have hP'ne := (hN2 (N2 + sub' k) (Nat.le_add_right N2 _)).2.2
              have hrs_ne : (r_s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_s_pos.ne'
              field_simp [hP'ne, hrs_ne]; ring
            have hcb_Ω : Metric.closedBall y (δ0 / 2) ⊆ convDomain P := (closedBall_subset_ball (half_lt_self hδ0)).trans hball_Ω
            have hunif := (tendstoLocallyUniformlyOn_iff_forall_isCompact hnoHoles.1).mp hF_lim_Ω
              (Metric.closedBall y (δ0 / 2)) hcb_Ω (isCompact_closedBall y (δ0 / 2))
            have hFz_lim : Tendsto (fun k => (P (N2 + sub' k)).eval (ψ2 (sub' k) ((P (N2 + sub' k)).eval y + (r_s : ℂ) * ξ)))
                atTop (𝓝 (convLimit P z_ξ)) := by
              rw [Metric.tendsto_atTop]
              intro η hη
              have hFc := (hF_diff.continuousOn.continuousAt (hnoHoles.1.mem_nhds (hcb_Ω (ball_subset_closedBall hξy)))).tendsto
              obtain ⟨M1, hM1⟩ := Filter.eventually_atTop.mp
                ((hz_lim.eventually (isOpen_ball.mem_nhds hξy)).and
                  ((hFc.comp hz_lim).eventually (Metric.ball_mem_nhds (convLimit P z_ξ) (half_pos hη))))
              obtain ⟨M2, hM2⟩ := Filter.eventually_atTop.mp
                (hshift_top.eventually (Metric.tendstoUniformlyOn_iff.mp hunif (η / 2) (half_pos hη)))
              refine ⟨max M1 M2, fun k hk => ?_⟩
              have hk_ball := (hM1 k (le_trans (le_max_left M1 M2) hk)).1
              have hk_F := (hM1 k (le_trans (le_max_left M1 M2) hk)).2
              have hk_u := hM2 k (le_trans (le_max_right M1 M2) hk) _ (ball_subset_closedBall hk_ball)
              rw [dist_eq_norm] at hk_F hk_u ⊢
              calc ‖(P (N2 + sub' k)).eval (ψ2 (sub' k) ((P (N2 + sub' k)).eval y + (r_s : ℂ) * ξ)) - convLimit P z_ξ‖
                  ≤ ‖(P (N2 + sub' k)).eval (ψ2 (sub' k) ((P (N2 + sub' k)).eval y + (r_s : ℂ) * ξ)) -
                      convLimit P (ψ2 (sub' k) ((P (N2 + sub' k)).eval y + (r_s : ℂ) * ξ))‖ +
                    ‖convLimit P (ψ2 (sub' k) ((P (N2 + sub' k)).eval y + (r_s : ℂ) * ξ)) - convLimit P z_ξ‖ := by
                    calc _ = ‖((P (N2 + sub' k)).eval _ - convLimit P _) + (convLimit P _ - convLimit P z_ξ)‖ := by ring_nf
                      _ ≤ _ := norm_add_le _ _
                _ < η / 2 + η / 2 := add_lt_add (by rwa [norm_sub_rev]) hk_F
                _ = η := add_halves η
            have hval_lim : Tendsto (fun k => (P (N2 + sub' k)).eval (ψ2 (sub' k) ((P (N2 + sub' k)).eval y + (r_s : ℂ) * ξ)))
                atTop (𝓝 (W + (r_s : ℂ) * ξ)) := by
              have h1 := (hPy_lim.comp hshift_top).add (tendsto_const_nhds (x := (r_s : ℂ) * ξ))
              exact h1.congr fun k => (hψ2inv (sub' k) _ (hmaps_s (sub' k) hξB)).symm
            exact tendsto_nhds_unique hFz_lim hval_lim
          have hev1 := hP_eval_lim τs S_inf hτs_mono hS_inf_diff hS_inf0 hS_inf_lim
          have hev2 := hP_eval_lim (sub ∘ τ') S' (hsub_s.comp hτ'_mono) hS'_diff hS'0 hS'_lim
          have hleft := ((hF_diff.analyticAt (hnoHoles.1.mem_nhds hyΩ)).hasStrictDerivAt).eventually_left_inverse hdFy_ne
          obtain ⟨δ1, hδ1, hball_inv⟩ := Metric.eventually_nhds_iff_ball.mp hleft
          have hc1 : ContinuousAt (fun ξ => y + ((r_s : ℂ) / deriv (convLimit P) y) * S_inf ξ) 0 :=
            continuousAt_const.add (continuousAt_const.mul (hS_inf_diff.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))))
          have hc2 : ContinuousAt (fun ξ => y + ((r_s : ℂ) / deriv (convLimit P) y) * S' ξ) 0 :=
            continuousAt_const.add (continuousAt_const.mul (hS'_diff.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))))
          have hev_eq : S' =ᶠ[𝓝 (0 : ℂ)] S_inf := by
            filter_upwards [hev1, hev2,
              hc1.tendsto.eventually (by simp only [hS_inf0, mul_zero, add_zero]; exact Metric.ball_mem_nhds y hδ1),
              hc2.tendsto.eventually (by simp only [hS'0, mul_zero, add_zero]; exact Metric.ball_mem_nhds y hδ1)] with ξ h1 h2 hb1 hb2
            have e1 := hball_inv _ hb1; have e2 := hball_inv _ hb2
            rw [h1] at e1; rw [h2] at e2
            exact mul_left_cancel₀ (div_ne_zero (Complex.ofReal_ne_zero.mpr hr_s_pos.ne') hdFy_ne) (add_left_cancel (e2.symm.trans e1))
          have hSeq : Set.EqOn S' S_inf (Metric.ball 0 1) :=
            (hS'_diff.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
              (hS_inf_diff.analyticOnNhd isOpen_ball) (convex_ball 0 1).isPreconnected (mem_ball_self zero_lt_one) hev_eq
          have hunif' := Metric.tendstoUniformlyOn_iff.mp
            ((tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hS'_lim K hKB hKcomp) ε hε
          obtain ⟨M, hM⟩ := hunif'.exists
          have hbadM : ∃ ξ ∈ K, ε ≤ dist (S_inf ξ) (S_m (sub (τ' M)) ξ) := by
            cases h : τ' M with
            | zero => exact (hbad 0).choose_spec.2
            | succ k => exact (hbad (sub k + 1)).choose_spec.2
          obtain ⟨ξ, hξK, hge⟩ := hbadM
          have hlt := hM ξ hξK
          rw [hSeq (hKB hξK)] at hlt
          exact not_lt_of_ge hge hlt
        rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
        intro K hKB hKcomp
        obtain ⟨rK, hrK_lt, hK_sub⟩ : ∃ rK < ρ', K ⊆ Metric.closedBall W rK := by
          by_cases hKne : K.Nonempty
          · obtain ⟨wM, hwM_K, hwM⟩ := hKcomp.exists_isMaxOn hKne (continuous_id.dist continuous_const).continuousOn
            refine ⟨dist wM W, by simpa [mem_ball] using hKB hwM_K, fun w hw => by simpa [mem_closedBall] using hwM hw⟩
          · rw [Set.not_nonempty_iff_eq_empty] at hKne; exact ⟨0, hρ'0, by simp [hKne]⟩
        set sK : ℝ := (rK + r_s) / (2 * r_s)
        have hsK_lt1 : sK < 1 := by dsimp [sK, r_s]; rw [div_lt_one (by positivity)]; linarith
        have huc_S_inf := (isCompact_closedBall (0 : ℂ) sK).uniformContinuousOn_of_continuous
          (hS_inf_diff.continuousOn.mono (closedBall_subset_ball hsK_lt1))
        obtain ⟨MS, hMS⟩ := ((isCompact_closedBall (0 : ℂ) sK).image_of_continuousOn
          (hS_inf_diff.continuousOn.mono (closedBall_subset_ball hsK_lt1))).isBounded.subset_closedBall (0 : ℂ)
        let M' : ℝ := max MS 1
        have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
        rw [Metric.tendstoUniformlyOn_iff]
        intro ε hε
        set C_sc : ℝ := r_s / ‖deriv (convLimit P) y‖ + 1
        obtain ⟨δu, hδu, huc_bd⟩ := Metric.uniformContinuousOn_iff.mp huc_S_inf (ε / (3 * C_sc)) (by positivity)
        have hev_S := Metric.tendstoUniformlyOn_iff.mp
          ((tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hS_lim_full
            (Metric.closedBall 0 sK) (closedBall_subset_ball hsK_lt1) (isCompact_closedBall 0 sK))
          (ε / (3 * C_sc)) (by positivity)
        have hshift_N2 : Tendsto (fun m => N2 + m) atTop atTop :=
          (tendsto_add_atTop_nat N2).congr (fun m => add_comm _ _)
        have hev_W := (hPy_lim.comp hshift_N2).eventually
          (Metric.ball_mem_nhds W (lt_min (show 0 < (r_s - rK) / 2 by dsimp [r_s]; linarith) (mul_pos hδu hr_s_pos)))
        have hev_Qinv := ((continuousAt_inv₀ hdFy_ne).tendsto.comp
          ((hF'_lim_Ω.tendsto_at hyΩ).comp hshift_N2)).eventually
          (Metric.ball_mem_nhds (deriv (convLimit P) y)⁻¹
            (show 0 < min (1 / r_s) (ε / (3 * r_s * M')) from lt_min (by positivity) (by positivity)))
        filter_upwards [hev_S, hev_W, hev_Qinv] with m hmS hmW hmQ w hwK
        have hw_rK : ‖w - W‖ ≤ rK := by simpa [mem_closedBall, dist_eq_norm] using hK_sub hwK
        have hmW_lt1 : ‖(P (N2 + m)).eval y - W‖ < (r_s - rK) / 2 :=
          lt_of_lt_of_le (by simpa [mem_ball, dist_eq_norm] using hmW) (min_le_left _ _)
        have hmW_lt2 : ‖(P (N2 + m)).eval y - W‖ < δu * r_s :=
          lt_of_lt_of_le (by simpa [mem_ball, dist_eq_norm] using hmW) (min_le_right _ _)
        set ξ₁ : ℂ := (w - W) / (r_s : ℂ)
        set ξ₂ : ℂ := (w - (P (N2 + m)).eval y) / (r_s : ℂ)
        have hξ1_cb : ξ₁ ∈ Metric.closedBall (0 : ℂ) sK := by
          rw [mem_closedBall_zero_iff]; dsimp [ξ₁, sK]
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr_s_pos.le, div_le_div_iff₀ hr_s_pos (by positivity)]
          dsimp [r_s] at *; nlinarith
        have hξ2_cb : ξ₂ ∈ Metric.closedBall (0 : ℂ) sK := by
          rw [mem_closedBall_zero_iff]; dsimp [ξ₂, sK]
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr_s_pos.le, div_le_div_iff₀ hr_s_pos (by positivity)]
          have htri : ‖w - (P (N2 + m)).eval y‖ ≤ ‖w - W‖ + ‖(P (N2 + m)).eval y - W‖ := by
            calc _ = ‖(w - W) - ((P (N2 + m)).eval y - W)‖ := by ring_nf
              _ ≤ _ := norm_sub_le _ _
          nlinarith
        have hξ_dist : dist ξ₁ ξ₂ < δu := by
          rw [dist_eq_norm]; dsimp [ξ₁, ξ₂]
          rw [← sub_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hr_s_pos.le, div_lt_iff₀ hr_s_pos]
          have : w - W - (w - (P (N2 + m)).eval y) = (P (N2 + m)).eval y - W := by ring
          rw [this]; exact hmW_lt2
        have h1 : ‖S_inf ξ₁ - S_inf ξ₂‖ < ε / (3 * C_sc) := by simpa [dist_eq_norm] using huc_bd ξ₁ hξ1_cb ξ₂ hξ2_cb hξ_dist
        have h2 : ‖S_inf ξ₂ - S_m m ξ₂‖ < ε / (3 * C_sc) := by simpa [dist_eq_norm] using hmS ξ₂ hξ2_cb
        have hψ_eq : ψ2 m w = y + ((r_s : ℂ) * ((P (N2 + m)).derivative.eval y)⁻¹) * S_m m ξ₂ := by
          dsimp [S_m, ξ₂]
          have hP'ne := (hN2 (N2 + m) (Nat.le_add_right N2 m)).2.2
          have hrs_ne : (r_s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_s_pos.ne'
          have hrew : (P (N2 + m)).eval y + (r_s : ℂ) * ((w - (P (N2 + m)).eval y) / (r_s : ℂ)) = w := by
            rw [mul_div_cancel₀ _ hrs_ne, add_sub_cancel]
          rw [hrew]; field_simp [hP'ne, hrs_ne]; ring
        rw [dist_eq_norm, hψ_eq]
        set c₀ : ℂ := (r_s : ℂ) / deriv (convLimit P) y
        set cm : ℂ := (r_s : ℂ) * ((P (N2 + m)).derivative.eval y)⁻¹
        have hcm_norm : ‖cm‖ ≤ C_sc := by
          have hq1 : ‖((P (N2 + m)).derivative.eval y)⁻¹ - (deriv (convLimit P) y)⁻¹‖ < 1 / r_s :=
            lt_of_lt_of_le (by simpa [mem_ball, dist_eq_norm] using hmQ) (min_le_left _ _)
          have htri : ‖((P (N2 + m)).derivative.eval y)⁻¹‖ ≤ ‖(deriv (convLimit P) y)⁻¹‖ + 1 / r_s := by
            calc _ = ‖(((P (N2 + m)).derivative.eval y)⁻¹ - (deriv (convLimit P) y)⁻¹) + (deriv (convLimit P) y)⁻¹‖ := by ring_nf
              _ ≤ _ := norm_add_le _ _
              _ ≤ _ := by linarith
          dsimp [cm, C_sc]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_s_pos.le]
          have := mul_le_mul_of_nonneg_left htri hr_s_pos.le
          rw [mul_add, mul_div_cancel₀ _ hr_s_pos.ne'] at this
          calc r_s * ‖((P (N2 + m)).derivative.eval y)⁻¹‖
              ≤ r_s * ‖(deriv (convLimit P) y)⁻¹‖ + 1 := this
            _ = r_s / ‖deriv (convLimit P) y‖ + 1 := by rw [norm_inv, div_eq_mul_inv]
        have hc0_cm : ‖c₀ - cm‖ * ‖S_inf ξ₁‖ < ε / 3 := by
          have hq2 : ‖((P (N2 + m)).derivative.eval y)⁻¹ - (deriv (convLimit P) y)⁻¹‖ < ε / (3 * r_s * M') :=
            lt_of_lt_of_le (by simpa [mem_ball, dist_eq_norm] using hmQ) (min_le_right _ _)
          have hdiff : c₀ - cm = (r_s : ℂ) * ((deriv (convLimit P) y)⁻¹ - ((P (N2 + m)).derivative.eval y)⁻¹) := by
            dsimp [c₀, cm]; ring
          rw [hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_s_pos.le, norm_sub_rev]
          have hS1_le : ‖S_inf ξ₁‖ ≤ M' := (mem_closedBall_zero_iff.mp (hMS ⟨ξ₁, hξ1_cb, rfl⟩)).trans (le_max_left _ _)
          have hmul : r_s * ‖((P (N2 + m)).derivative.eval y)⁻¹ - (deriv (convLimit P) y)⁻¹‖ * M' < ε / 3 := by
            have := (lt_div_iff₀ (by positivity : 0 < 3 * r_s * M')).mp hq2; nlinarith
          exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hS1_le (by positivity)) hmul
        have hdiff_all : h w - (y + cm * S_m m ξ₂) =
            (c₀ - cm) * S_inf ξ₁ + cm * (S_inf ξ₁ - S_inf ξ₂) + cm * (S_inf ξ₂ - S_m m ξ₂) := by
          dsimp [h, c₀, ξ₁]; ring
        rw [hdiff_all]
        have ht2 : ‖cm * (S_inf ξ₁ - S_inf ξ₂)‖ < ε / 3 := by
          rw [norm_mul]
          have h3 := (lt_div_iff₀ (by positivity : 0 < 3 * C_sc)).mp h1
          have h4 := mul_le_mul_of_nonneg_right hcm_norm (norm_nonneg (S_inf ξ₁ - S_inf ξ₂))
          linarith
        have ht3 : ‖cm * (S_inf ξ₂ - S_m m ξ₂)‖ < ε / 3 := by
          rw [norm_mul]
          have h3 := (lt_div_iff₀ (by positivity : 0 < 3 * C_sc)).mp h2
          have h4 := mul_le_mul_of_nonneg_right hcm_norm (norm_nonneg (S_inf ξ₂ - S_m m ξ₂))
          linarith
        calc ‖(c₀ - cm) * S_inf ξ₁ + cm * (S_inf ξ₁ - S_inf ξ₂) + cm * (S_inf ξ₂ - S_m m ξ₂)‖
            ≤ ‖(c₀ - cm) * S_inf ξ₁ + cm * (S_inf ξ₁ - S_inf ξ₂)‖ + ‖cm * (S_inf ξ₂ - S_m m ξ₂)‖ := norm_add_le _ _
          _ ≤ ‖(c₀ - cm) * S_inf ξ₁‖ + ‖cm * (S_inf ξ₁ - S_inf ξ₂)‖ + ‖cm * (S_inf ξ₂ - S_m m ξ₂)‖ := by linarith [norm_add_le ((c₀ - cm) * S_inf ξ₁) (cm * (S_inf ξ₁ - S_inf ξ₂))]
          _ = ‖c₀ - cm‖ * ‖S_inf ξ₁‖ + ‖cm * (S_inf ξ₁ - S_inf ξ₂)‖ + ‖cm * (S_inf ξ₂ - S_m m ξ₂)‖ := by rw [norm_mul]
          _ < ε := by linarith
      have hconvOpen_shift : convOpen (fun m => P (N2 + m)) = convOpen P := by
        ext z; simp only [convOpen, mem_setOf_eq]
        constructor
        · rintro ⟨r, hr, g_lim, hlim_s⟩
          refine ⟨r, hr, g_lim, ?_⟩
          rw [Metric.tendstoUniformlyOn_iff] at hlim_s ⊢
          intro ε hε
          obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (hlim_s ε hε)
          refine Filter.eventually_atTop.mpr ⟨N2 + M, fun k hk w hw => ?_⟩
          have h1 := hM (k - N2) (by omega) w hw
          rwa [show N2 + (k - N2) = k by omega] at h1
        · rintro ⟨r, hr, g_lim, hlim_p⟩
          refine ⟨r, hr, g_lim, ?_⟩
          rw [Metric.tendstoUniformlyOn_iff] at hlim_p ⊢
          intro ε hε
          obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (hlim_p ε hε)
          refine Filter.eventually_atTop.mpr ⟨M, fun m hm w hw => hM (N2 + m) (by omega) w hw⟩
      set s_sc : ℂ := (ρ' : ℂ) / deriv (convLimit P) y
      have hs_sc_ne : s_sc ≠ 0 := div_ne_zero (Complex.ofReal_ne_zero.mpr hρ'0.ne') hdFy_ne
      let Q_m : ℕ → ℂ[X] := fun m => C ((ρ' : ℂ)⁻¹) * ((P (N2 + m)).comp (C s_sc * X + C y) - C W)
      let f_m : ℕ → ℂ → ℂ := fun m u => (ψ2 m (W + (ρ' : ℂ) * u) - y) / s_sc
      let g_m : ℂ → ℂ := fun u => (h (W + (ρ' : ℂ) * u) - y) / s_sc
      have hmaps_u : MapsTo (fun u : ℂ => W + (ρ' : ℂ) * u) (Metric.ball 0 1) (Metric.ball W ρ') := fun u hu => by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ'0.le]
        have := mem_ball_zero_iff.mp hu; nlinarith
      have hfm_diff : ∀ m, DifferentiableOn ℂ (f_m m) (Metric.ball 0 1) := fun m =>
        (((hψ2d m).mono (Metric.ball_subset_ball hρ''_gt.le) |>.comp
          ((differentiableOn_const W).add ((differentiableOn_const (ρ' : ℂ)).mul differentiableOn_id)) hmaps_u).sub
          (differentiableOn_const y)).div_const s_sc
      have hfm_inv : ∀ m, ∀ u ∈ Metric.ball (0 : ℂ) 1, (Q_m m).eval (f_m m u) = u := fun m u hu => by
        dsimp [Q_m, f_m]
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_comp,
          Polynomial.eval_add, Polynomial.eval_X, mul_div_cancel₀ _ hs_sc_ne, sub_add_cancel,
          hψ2inv m _ (Metric.ball_subset_ball hρ''_gt.le (hmaps_u hu)), add_sub_cancel_left]
        rw [← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hρ'0.ne'), one_mul]
      have hfm_inj : ∀ m, InjOn (f_m m) (Metric.ball 0 1) := fun m u₁ hu₁ u₂ hu₂ heq => by
        rw [← hfm_inv m u₁ hu₁, ← hfm_inv m u₂ hu₂, heq]
      have hgm_diff : DifferentiableOn ℂ g_m (Metric.ball 0 1) :=
        ((hh_diff.comp ((differentiableOn_const W).add ((differentiableOn_const (ρ' : ℂ)).mul differentiableOn_id)) hmaps_u).sub
          (differentiableOn_const y)).div_const s_sc
      have hgm_inj : InjOn g_m (Metric.ball 0 1) := fun u₁ hu₁ u₂ hu₂ heq =>
        mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hρ'0.ne')
          (add_left_cancel (hh_inj (hmaps_u hu₁) (hmaps_u hu₂) (sub_left_inj.mp ((div_left_inj' hs_sc_ne).mp heq))))
      have hgm0 : g_m 0 = 0 := by simp [g_m, hhW]
      have hdgm0 : deriv g_m 0 = 1 := by
        have hgm_eq : g_m = fun u => ((r_s : ℂ) / (ρ' : ℂ)) * S_inf (((ρ' : ℂ) / (r_s : ℂ)) * u) := by
          ext u; dsimp [g_m, h, s_sc]
          have hρ'_ne : (ρ' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ'0.ne'
          have hrs_ne : (r_s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_s_pos.ne'
          have harg : (W + (ρ' : ℂ) * u - W) / (r_s : ℂ) = ((ρ' : ℂ) / (r_s : ℂ)) * u := by field_simp [hrs_ne]; ring
          rw [add_sub_cancel_left, harg]; field_simp [hρ'_ne, hrs_ne, hdFy_ne]
        rw [hgm_eq]
        have hlin : HasDerivAt (fun u : ℂ => ((ρ' : ℂ) / (r_s : ℂ)) * u) ((ρ' : ℂ) / (r_s : ℂ)) 0 := by
          simpa using (hasDerivAt_id (0 : ℂ)).const_mul ((ρ' : ℂ) / (r_s : ℂ))
        have hSd : HasDerivAt S_inf 1 (((ρ' : ℂ) / (r_s : ℂ)) * 0) := by
          simpa [hdS_inf0] using (hS_inf_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasDerivAt
        have hcomp : HasDerivAt (fun u : ℂ => S_inf (((ρ' : ℂ) / (r_s : ℂ)) * u)) (1 * ((ρ' : ℂ) / (r_s : ℂ))) 0 :=
          hSd.comp (0 : ℂ) hlin
        have hd : deriv (fun u : ℂ => ((r_s : ℂ) / (ρ' : ℂ)) * S_inf (((ρ' : ℂ) / (r_s : ℂ)) * u)) 0 =
            ((r_s : ℂ) / (ρ' : ℂ)) * (1 * ((ρ' : ℂ) / (r_s : ℂ))) :=
          (hcomp.const_mul ((r_s : ℂ) / (ρ' : ℂ))).deriv
        rw [hd]; field_simp [Complex.ofReal_ne_zero.mpr hρ'0.ne', Complex.ofReal_ne_zero.mpr hr_s_pos.ne']
      have hfm_lim : TendstoLocallyUniformlyOn f_m g_m atTop (Metric.ball 0 1) := by
        rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
        intro K hKB hKcomp
        have hcomp_img : IsCompact ((fun u : ℂ => W + (ρ' : ℂ) * u) '' K) :=
          hKcomp.image (continuous_const.add (continuous_const.mul continuous_id))
        have hsub_img : (fun u : ℂ => W + (ρ' : ℂ) * u) '' K ⊆ Metric.ball W ρ' :=
          (image_mono hKB).trans hmaps_u.image_subset
        have hu := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hψ2_full_lim _ hsub_img hcomp_img
        rw [Metric.tendstoUniformlyOn_iff] at hu ⊢
        intro ε hε
        filter_upwards [hu (ε * ‖s_sc‖) (mul_pos hε (norm_pos_iff.mpr hs_sc_ne))] with m hm u huK
        have h1 := hm _ ⟨u, huK, rfl⟩
        rw [dist_eq_norm] at h1 ⊢
        dsimp [f_m, g_m]
        rw [← sub_div, sub_sub_sub_cancel_right, norm_div, div_lt_iff₀ (norm_pos_iff.mpr hs_sc_ne)]
        exact h1
      obtain ⟨hgm_maps, _, hQ_inv_gm, _, _⟩ :=
        image_unit_ball_subset_convDomain Q_m f_m g_m hfm_diff hfm_inj hfm_inv hgm_diff hgm_inj hgm0 hdgm0 hfm_lim
      have hconv_trans : ∀ z ∈ convDomain Q_m, y + s_sc * z ∈ convOpen P ∧
          convLimit P (y + s_sc * z) = W + (ρ' : ℂ) * convLimit Q_m z := by
        intro z hz
        have hzO : z ∈ convOpen Q_m := connectedComponentIn_subset _ _ hz
        rcases hzO with ⟨r, hr, gQ, hlimQ⟩
        have hgQ_eq : ∀ u ∈ Metric.closedBall z r, gQ u = convLimit Q_m u := fun u hu =>
          (hlimQ.tendsto_at hu).limUnder_eq.symm
        have hlimP : TendstoUniformlyOn (fun m x => (P (N2 + m)).eval x)
            (fun x => W + (ρ' : ℂ) * gQ ((x - y) / s_sc)) atTop (Metric.closedBall (y + s_sc * z) (r * ‖s_sc‖)) := by
          rw [Metric.tendstoUniformlyOn_iff] at hlimQ ⊢
          intro ε hε
          filter_upwards [hlimQ (ε / ρ') (div_pos hε hρ'0)] with m hm x hx
          have hxy : (x - y) / s_sc ∈ Metric.closedBall z r := by
            rw [mem_closedBall, dist_eq_norm] at hx ⊢
            have hsub : (x - y) / s_sc - z = (x - (y + s_sc * z)) / s_sc := by field_simp [hs_sc_ne]; ring
            rw [hsub, norm_div, div_le_iff₀ (norm_pos_iff.mpr hs_sc_ne)]; exact hx
          have h1 : ‖gQ ((x - y) / s_sc) - (Q_m m).eval ((x - y) / s_sc)‖ < ε / ρ' := by
            simpa [dist_eq_norm] using hm _ hxy
          have hQeq : (Q_m m).eval ((x - y) / s_sc) = ((ρ' : ℂ)⁻¹) * ((P (N2 + m)).eval x - W) := by
            dsimp [Q_m]; simp [mul_div_cancel₀ _ hs_sc_ne, sub_add_cancel]
          rw [dist_eq_norm]
          have hdiff : W + (ρ' : ℂ) * gQ ((x - y) / s_sc) - (P (N2 + m)).eval x =
              (ρ' : ℂ) * (gQ ((x - y) / s_sc) - (Q_m m).eval ((x - y) / s_sc)) := by
            rw [hQeq]; field_simp [Complex.ofReal_ne_zero.mpr hρ'0.ne']; ring
          rw [hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ'0.le]
          exact (lt_div_iff₀' hρ'0).mp h1 |> fun h => by linarith
        have hyz_open : y + s_sc * z ∈ convOpen P := by
          rw [← hconvOpen_shift]
          exact ⟨r * ‖s_sc‖, mul_pos hr (norm_pos_iff.mpr hs_sc_ne), _, hlimP⟩
        have hyz_val : convLimit P (y + s_sc * z) = W + (ρ' : ℂ) * convLimit Q_m z := by
          have hconv_k : Tendsto (fun k => (P k).eval (y + s_sc * z)) atTop (𝓝 (W + (ρ' : ℂ) * gQ z)) := by
            rw [Metric.tendsto_atTop]; intro η hη
            obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp (hlimP.tendsto_at (mem_closedBall_self (by positivity))) η hη
            refine ⟨N2 + M, fun k hk => ?_⟩
            have := hM (k - N2) (by omega)
            rwa [show N2 + (k - N2) = k by omega, add_sub_cancel_left, mul_div_cancel_left₀ _ hs_sc_ne] at this
          rw [← hgQ_eq z (mem_closedBall_self hr.le)]
          exact hconv_k.limUnder_eq
        exact ⟨hyz_open, hyz_val⟩
      have hh_maps_open : MapsTo h (Metric.ball W ρ') (convOpen P) := fun w hw => by
        have hu : (w - W) / (ρ' : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hρ'0.le, div_lt_one hρ'0]
          simpa [mem_ball, dist_eq_norm] using hw
        have h1 := (hconv_trans _ (hgm_maps ⟨_, hu, rfl⟩)).1
        have hrew : y + s_sc * g_m ((w - W) / (ρ' : ℂ)) = h w := by
          dsimp [g_m]; rw [mul_div_cancel₀ _ hs_sc_ne, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hρ'0.ne'),
            add_sub_cancel, add_sub_cancel]
        rwa [hrew] at h1
      have hh_maps_dom : MapsTo h (Metric.ball W ρ') (convDomain P) := by
        have hconn : IsPreconnected (h '' Metric.ball W ρ') :=
          (convex_ball W ρ').isPreconnected.image h hh_diff.continuousOn
        have hsub_dom : h '' Metric.ball W ρ' ⊆ convDomain P := by
          have heq_cc : convDomain P = connectedComponentIn (convOpen P) y := by
            dsimp [convDomain]; exact connectedComponentIn_eq hyΩ
          rw [heq_cc]
          exact hconn.subset_connectedComponentIn ⟨W, mem_ball_self hρ'0, hhW⟩ hh_maps_open.image_subset
        exact fun w hw => hsub_dom ⟨w, hw, rfl⟩
      have hh_inv : ∀ w ∈ Metric.ball W ρ', convLimit P (h w) = w := fun w hw => by
        have hu : (w - W) / (ρ' : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hρ'0.le, div_lt_one hρ'0]
          simpa [mem_ball, dist_eq_norm] using hw
        have h1 := (hconv_trans _ (hgm_maps ⟨_, hu, rfl⟩)).2
        have hrew : y + s_sc * g_m ((w - W) / (ρ' : ℂ)) = h w := by
          dsimp [g_m]; rw [mul_div_cancel₀ _ hs_sc_ne, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hρ'0.ne'),
            add_sub_cancel, add_sub_cancel]
        rw [hrew, hQ_inv_gm _ hu, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hρ'0.ne'), add_sub_cancel] at h1
        exact h1
      exact ⟨h, hh_diff, hh_maps_dom, hhW, hh_inv⟩
    let ρn : ℕ → ℝ := fun n => R_W * (1 - 1 / ((n : ℝ) + 2))
    have hρn_pos : ∀ n, 0 < ρn n := fun n => by
      dsimp [ρn]
      have : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      nlinarith
    have hρn_lt : ∀ n, ρn n < R_W := fun n => by
      dsimp [ρn]
      have : 0 < 1 / ((n : ℝ) + 2) := by positivity
      nlinarith
    choose hn hhn_diff hhn_maps hhn_W hhn_inv using fun n => hex_on_rho (ρn n) (hρn_pos n) (hρn_lt n)
    have hhn_agree : ∀ n₁ n₂ w, w ∈ Metric.ball W (ρn n₁) → w ∈ Metric.ball W (ρn n₂) → hn n₁ w = hn n₂ w := by
      intro n₁ n₂ w hw1 hw2
      let r := min (ρn n₁) (ρn n₂)
      have hr0 : 0 < r := lt_min (hρn_pos n₁) (hρn_pos n₂)
      have hleft := ((hF_diff.analyticAt (hnoHoles.1.mem_nhds hyΩ)).hasStrictDerivAt).eventually_left_inverse hdFy_ne
      obtain ⟨δ1, hδ1, hball_inv⟩ := Metric.eventually_nhds_iff_ball.mp hleft
      have hev1 := ((hhn_diff n₁).continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self (hρn_pos n₁)))).tendsto.eventually
        (by rw [hhn_W n₁]; exact Metric.ball_mem_nhds y hδ1)
      have hev2 := ((hhn_diff n₂).continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self (hρn_pos n₂)))).tendsto.eventually
        (by rw [hhn_W n₂]; exact Metric.ball_mem_nhds y hδ1)
      have hev_eq : hn n₁ =ᶠ[𝓝 W] hn n₂ := by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr0), hev1, hev2] with u hu h1 h2
        have e1 := hball_inv (hn n₁ u) h1; have e2 := hball_inv (hn n₂ u) h2
        rw [← e1, ← e2, hhn_inv n₁ u (Metric.ball_subset_ball (min_le_left _ _) hu),
          hhn_inv n₂ u (Metric.ball_subset_ball (min_le_right _ _) hu)]
      have heq_ball := ((hhn_diff n₁).mono (Metric.ball_subset_ball (min_le_left _ _))).analyticOnNhd isOpen_ball |>.eqOn_of_preconnected_of_eventuallyEq
        (((hhn_diff n₂).mono (Metric.ball_subset_ball (min_le_right _ _))).analyticOnNhd isOpen_ball)
        (convex_ball W r).isPreconnected (mem_ball_self hr0) hev_eq
      exact heq_ball (by rw [mem_ball] at hw1 hw2 ⊢; exact lt_min hw1 hw2)
    have hex_n : ∀ w ∈ Metric.ball W R_W, ∃ n : ℕ, w ∈ Metric.ball W (ρn n) := fun w hw => by
      have hlt : dist w W < R_W := mem_ball.mp hw
      obtain ⟨n, hn⟩ := exists_nat_gt (R_W / (R_W - dist w W))
      refine ⟨n, mem_ball.mpr ?_⟩
      dsimp [ρn]
      have h1 : R_W < (n : ℝ) * (R_W - dist w W) := (div_lt_iff₀ (sub_pos.mpr hlt)).mp hn
      have h2 : R_W / ((n : ℝ) + 2) < R_W - dist w W := by rw [div_lt_iff₀ (by positivity)]; nlinarith
      have hrew : R_W * (1 - 1 / ((n : ℝ) + 2)) = R_W - R_W / ((n : ℝ) + 2) := by ring
      linarith
    let h_full : ℂ → ℂ := fun w => if hw : w ∈ Metric.ball W R_W then hn (hex_n w hw).choose w else y
    have hh_full_eq : ∀ n, ∀ w ∈ Metric.ball W (ρn n), h_full w = hn n w := fun n w hw => by
      have hwB : w ∈ Metric.ball W R_W := Metric.ball_subset_ball (hρn_lt n).le hw
      dsimp [h_full]; rw [dif_pos hwB]
      exact hhn_agree _ n w (hex_n w hwB).choose_spec hw
    refine ⟨h_full, ?_, ?_, ?_, ?_⟩
    · intro w hw
      obtain ⟨n, hwn⟩ := hex_n w hw
      have hev : h_full =ᶠ[𝓝 w] hn n := Filter.eventually_of_mem (isOpen_ball.mem_nhds hwn) (hh_full_eq n)
      exact (((hhn_diff n).differentiableAt (isOpen_ball.mem_nhds hwn)).congr_of_eventuallyEq hev).differentiableWithinAt
    · intro w hw
      obtain ⟨n, hwn⟩ := hex_n w hw
      rw [hh_full_eq n w hwn]; exact hhn_maps n hwn
    · rw [hh_full_eq 0 W (mem_ball_self (hρn_pos 0))]; exact hhn_W 0
    · intro w hw
      obtain ⟨n, hwn⟩ := hex_n w hw
      rw [hh_full_eq n w hwn]; exact hhn_inv n w hwn
  have hescape : Tendsto (fun t : ℝ => ‖g ((t : ℂ) * A)‖) (𝓝[<] 1) atTop := by
    have hstolz := h42.2.1 A hA_S 1 le_rfl
    have hmap : Tendsto (fun t : ℝ => (t : ℂ) * A) (𝓝[<] 1)
        (𝓝[{z ∈ Metric.ball (0 : ℂ) 1 | ‖z - A‖ ≤ 1 * (1 - ‖z‖)}] A) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : Continuous (fun t : ℝ => (t : ℂ) * A) := Complex.continuous_ofReal.mul continuous_const
        simpa using (hc.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
        have hnorm : ‖(t : ℂ) * A‖ = t := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le, hA_S.1, mul_one]
        refine ⟨by rw [mem_ball_zero_iff, hnorm]; exact ht.2, ?_⟩
        rw [hnorm, one_mul]
        have hsub : (t : ℂ) * A - A = -(((1 - t : ℝ) : ℂ) * A) := by push_cast; ring
        rw [hsub, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.2]), hA_S.1, mul_one]
    exact hstolz.comp hmap
  obtain ⟨Ψ, hΨ_diff, hΨ_maps, hΨ_inj, hΨ_F, hΨ_real, hΨ0, hdΨ0⟩ :=
    logarithmic_tract_of_disc_lifting hnoHoles h0_dom hF_diff hF0 hdF0 hA_S.1
      hg_diff hg_inj hg0 hdg0 (mapsTo_iff_image_subset.mpr hg_maps) hF_inv_g hescape hlift
  exact ⟨A, hA_S, hnoHoles, h0_dom, mapsTo_iff_image_subset.mpr hg_maps, hF_diff, hF0, hdF0, hlift,
    Ψ, hΨ_diff, hΨ_maps, hΨ_inj, hΨ_F, hΨ_real, hΨ0, hdΨ0⟩

end DualSmale.Proofs
end
end