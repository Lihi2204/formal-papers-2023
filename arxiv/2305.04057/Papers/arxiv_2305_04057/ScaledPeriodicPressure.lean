module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cai fangzhou, "Feldman-Katok pseudo-orbits
   and topological pressure", arXiv:2305.04057, https://arxiv.org/abs/2305.04057. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04057.ScaledPseudoOrbitPressure

/-!
# Periodic Pseudo-Orbit Scaled Pressure Equality

Formalization of the second part of Theorem 2.10 in Section 2.3 of Fangzhou Cai,
*Feldman-Katok pseudo-orbits and topological pressure* (`arXiv:2305.04057`): equality of
classical scaled topological pressure and periodic pseudo-orbit scaled topological pressure
$Sdim(X, T, f, S) = PPSdim(X, T, f, S)$ whenever the potential $f \ge 0$ is non-negative and the
scale function $S$ is non-increasing.

## Main declarations

- `Papers.arxiv_2305_04057.sdim_eq_ppsdim`: Theorem 2.10(2), proving
  $Sdim(X, T, f, S) = PPSdim(X, T, f, S)$ for $f \ge 0$ and non-increasing $S$.

## Source correspondence

Corresponds to Theorem 2.10 (second assertion, lines 505 and 573–575) of
`main.tex` (`arXiv:2305.04057`).

## Formalization Notes

None.
-/

@[expose] public section

open ENNReal EReal ExpGrowth Filter Finset Function Set Topology
open scoped Topology NNReal

namespace Papers.arxiv_2305_04057

section Theorem2_10_Part2

private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] (s₁ s₂ : Finset α)
    {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) :
    ∑ a ∈ s₁ ∪ s₂, f a ≤ (∑ a ∈ s₁, f a) + ∑ a ∈ s₂, f a := by
  have h1 := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := f)
  have h2 : 0 ≤ ∑ a ∈ s₁ ∩ s₂, f a := Finset.sum_nonneg fun a _ ↦ hf a
  linarith

private lemma sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α) {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) :
    ∑ a ∈ s.biUnion t, f a ≤ ∑ i ∈ s, ∑ a ∈ t i, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    exact (sum_union_le_of_nonneg _ _ hf).trans (add_le_add le_rfl ih)

private def IsGraphPath {M : ℕ} (adj : Fin M → Fin M → Prop) (L : ℕ)
    (γ : Fin (L + 1) → Fin M) : Prop :=
  ∀ j : Fin L, adj (γ j.castSucc) (γ j.succ)

private def GraphReachPos {M : ℕ} (adj : Fin M → Fin M → Prop) (a b : Fin M) : Prop :=
  ∃ (L : ℕ) (γ : Fin (L + 1) → Fin M),
    1 ≤ L ∧ γ 0 = a ∧ γ (Fin.last L) = b ∧ IsGraphPath adj L γ

private lemma graphReachPos_of_adj {M : ℕ} {adj : Fin M → Fin M → Prop} {a b : Fin M}
    (h : adj a b) : GraphReachPos adj a b :=
  ⟨1, fun j ↦ if j.1 = 0 then a else b, le_rfl, rfl, rfl, fun j ↦ by
    have hj0 : j = 0 := Subsingleton.elim j 0; subst hj0; simpa using h⟩

private lemma graphReachPos_trans {M : ℕ} {adj : Fin M → Fin M → Prop} {a b c : Fin M}
    (h1 : GraphReachPos adj a b) (h2 : GraphReachPos adj b c) : GraphReachPos adj a c := by
  obtain ⟨L₁, γ₁, hL₁, hγ₁0, hγ₁last, hγ₁p⟩ := h1
  obtain ⟨L₂, γ₂, hL₂, hγ₂0, hγ₂last, hγ₂p⟩ := h2
  let γ : Fin (L₁ + L₂ + 1) → Fin M := fun k ↦
    if h : k.1 ≤ L₁ then γ₁ ⟨k.1, Nat.lt_succ_of_le h⟩ else γ₂ ⟨k.1 - L₁, by omega⟩
  refine ⟨L₁ + L₂, γ, by omega, ?_, ?_, fun j ↦ ?_⟩
  · simp [γ, hγ₁0]
  · dsimp only [γ, Fin.last]; split_ifs with h
    · omega
    · simpa [Fin.last, show L₁ + L₂ - L₁ = L₂ by omega] using hγ₂last
  · simp only [γ, Fin.val_castSucc, Fin.val_succ]; split_ifs with h1' h2' h3'
    · exact hγ₁p ⟨j.1, by omega⟩
    · have hcast : (⟨j.1, Nat.lt_succ_of_le h1'⟩ : Fin (L₁ + 1)) = Fin.last L₁ :=
        Fin.ext (by simp [Fin.last]; omega)
      rw [hcast, hγ₁last, ← hγ₂0]
      have hsucc0 : (⟨j.1 + 1 - L₁, by omega⟩ : Fin (L₂ + 1)) =
          (⟨0, by omega⟩ : Fin L₂).succ := by ext; simp; omega
      rw [hsucc0]
      exact hγ₂p ⟨0, by omega⟩
    · omega
    · have hcast2 : (⟨j.1 - L₁, by omega⟩ : Fin (L₂ + 1)) =
          (⟨j.1 - L₁, by omega⟩ : Fin L₂).castSucc := by ext; simp
      have hsucc2 : (⟨j.1 + 1 - L₁, by omega⟩ : Fin (L₂ + 1)) =
          (⟨j.1 - L₁, by omega⟩ : Fin L₂).succ := by ext; simp; omega
      rw [hcast2, hsucc2]
      exact hγ₂p ⟨j.1 - L₁, by omega⟩

private lemma exists_short_graphPathPos {M : ℕ} {adj : Fin M → Fin M → Prop} {a b : Fin M}
    (hreach : GraphReachPos adj a b) :
    ∃ (L : ℕ) (γ : Fin (L + 1) → Fin M),
      1 ≤ L ∧ L ≤ M ∧ γ 0 = a ∧ γ (Fin.last L) = b ∧ IsGraphPath adj L γ := by
  classical
  let P : ℕ → Prop := fun L ↦ ∃ γ : Fin (L + 1) → Fin M,
    1 ≤ L ∧ γ 0 = a ∧ γ (Fin.last L) = b ∧ IsGraphPath adj L γ
  have hex : ∃ L, P L := hreach
  let L₀ : ℕ := Nat.find hex
  obtain ⟨γ, hL₀_pos, hγ0, hγlast, hγp⟩ := Nat.find_spec hex
  refine ⟨L₀, γ, hL₀_pos, ?_, hγ0, hγlast, hγp⟩
  by_contra hgt; push Not at hgt
  let γ_init : Fin L₀ → Fin M := fun k ↦ γ ⟨k.1, by omega⟩
  obtain ⟨i, j, hij_ne, hij_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt γ_init (by
    simp; dsimp [L₀] at hgt; omega)
  have hmain : ∀ (i j : Fin L₀), i.1 < j.1 → γ_init i = γ_init j → False :=
    fun i j hij_lt hij_eq ↦ by
    have hij_eq' : γ ⟨i.1, by omega⟩ = γ ⟨j.1, by omega⟩ := hij_eq
    let d : ℕ := j.1 - i.1
    let L' : ℕ := L₀ - d
    let γ' : Fin (L' + 1) → Fin M := fun k ↦
      if h : k.1 ≤ i.1 then γ ⟨k.1, by omega⟩ else γ ⟨k.1 + d, by omega⟩
    have hP' : P L' := by
      refine ⟨γ', by dsimp [L', d]; omega, ?_, ?_, fun k ↦ ?_⟩
      · simp [γ', hγ0]
      · dsimp only [γ', Fin.last]; split_ifs with h
        · dsimp [L', d] at h; omega
        · have hlast_eq : (⟨L' + d, by omega⟩ : Fin (L₀ + 1)) = Fin.last L₀ := by
            ext; dsimp [Fin.last, L', d]; omega
          rw [hlast_eq, hγlast]
      · simp only [γ', Fin.val_castSucc, Fin.val_succ]; split_ifs with h1 h2 h3
        · exact hγp ⟨k.1, by omega⟩
        · have hi_eq : (⟨k.1, by omega⟩ : Fin (L₀ + 1)) = ⟨i.1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have hj_succ : (⟨k.1 + 1 + d, by omega⟩ : Fin (L₀ + 1)) =
              (⟨j.1, by omega⟩ : Fin L₀).succ := by ext; simp [d]; omega
          rw [hi_eq, hij_eq', hj_succ]; exact hγp ⟨j.1, by omega⟩
        · omega
        · have hsucc_eq : (⟨k.1 + 1 + d, by omega⟩ : Fin (L₀ + 1)) =
              (⟨k.1 + d, by omega⟩ : Fin L₀).succ := by ext; simp; omega
          rw [hsucc_eq]; exact hγp ⟨k.1 + d, by omega⟩
    exact Nat.find_min hex (by dsimp [L', d]; omega : L' < L₀) hP'
  rcases lt_trichotomy i.1 j.1 with hij_lt | heq_val | hji_lt
  · exact hmain i j hij_lt hij_eq
  · exact absurd (Fin.ext heq_val) hij_ne
  · exact hmain j i hji_lt hij_eq.symm

private lemma exists_periodic_pseudoOrbit_decomp {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    {T : Y → Y} (hT : Continuous T) {α : ℝ} (hα : 0 < α) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ (x : Y) (m : ℕ),
      ∃ (k : ℕ) (a L p : Fin k → ℕ) (y : Fin k → (ℕ → Y)) (rem : Finset ℕ),
        k ≤ M ∧ rem.card ≤ M ∧ (∑ r : Fin k, L r ≤ m) ∧
        (Finset.range m ⊆
          rem ∪ Finset.univ.biUnion (fun r : Fin k ↦ Finset.Ico (a r) (a r + L r))) ∧
        (∀ r : Fin k, 1 ≤ L r ∧ L r ≤ p r ∧ p r ≤ L r + M ∧ a r + L r ≤ m) ∧
        (∀ r : Fin k, y r ∈ periodicPseudoOrbitSet T (p r) α) ∧
        (∀ (r : Fin k) (i : ℕ), i < L r → y r i = T^[a r + i] x) := by
  classical
  obtain ⟨δT, hδT_pos, hδT_uc⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hT) (α / 6) (by positivity)
  let r₀ : ℝ := min (α / 6) (δT / 3)
  have hr₀_pos : 0 < r₀ := lt_min (by positivity) (by positivity)
  have hr₀_α : r₀ ≤ α / 6 := min_le_left _ _
  have hr₀_δT : 2 * r₀ < δT := by
    have h1 : r₀ ≤ δT / 3 := min_le_right _ _; linarith
  by_cases hY : Nonempty Y
  · obtain ⟨M, hM_pos, cell, rep, hcell⟩ := exists_finite_ball_partition (X := Y) hr₀_pos
    let adj : Fin M → Fin M → Prop := fun u v ↦ dist (T (rep u)) (rep v) < α / 2
    have hadj_step : ∀ u : Y, adj (cell u) (cell (T u)) := fun u ↦ by
      have h1 : dist (rep (cell u)) u < δT := by
        rw [dist_comm]; exact lt_trans (hcell u) (by linarith)
      calc dist (T (rep (cell u))) (rep (cell (T u)))
          ≤ dist (T (rep (cell u))) (T u) + dist (T u) (rep (cell (T u))) := dist_triangle _ _ _
        _ < α / 6 + α / 6 := add_lt_add (hδT_uc h1) ((hcell (T u)).trans_le hr₀_α)
        _ < α / 2 := by linarith
    have hclose : ∀ (x₀ : Y) (m₀ : ℕ), 1 ≤ m₀ →
        GraphReachPos adj (cell (T^[m₀ - 1] x₀)) (cell x₀) →
        ∃ (p : ℕ) (y : ℕ → Y),
          m₀ ≤ p ∧ p ≤ m₀ + M ∧ y ∈ periodicPseudoOrbitSet T p α ∧
          ∀ i < m₀, y i = T^[i] x₀ := by
      intro x₀ m₀ hm₀ hreach
      obtain ⟨L, γ, hL_pos, hLM, hγ0, hγlast, hγp⟩ := exists_short_graphPathPos hreach
      let p : ℕ := m₀ + (L - 1)
      let base : ℕ → Y := fun s ↦
        if h : s < m₀ then T^[s] x₀
        else rep (γ ⟨min (s - m₀ + 1) L, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩)
      let y : ℕ → Y := fun t ↦ base (t % p)
      have hp_pos : 0 < p := by dsimp [p]; omega
      have hy_per : ∀ t : ℕ, y (p + t) = y t := fun t ↦ by dsimp only [y]; rw [Nat.add_mod_left]
      have hy_step : ∀ s < p, dist (T (y s)) (y (s + 1)) ≤ α := fun s hs ↦ by
        have hys : y s = base s := by dsimp only [y]; rw [Nat.mod_eq_of_lt hs]
        rw [hys]
        by_cases hs1 : s + 1 < m₀
        · have hys1 : y (s + 1) = base (s + 1) := by
            dsimp only [y]; rw [Nat.mod_eq_of_lt (by dsimp [p] at hs ⊢; omega)]
          rw [hys1]; dsimp only [base]
          rw [dite_eq_left (by omega : s < m₀), dite_eq_left hs1]
          rw [← Function.iterate_succ_apply' T s x₀, dist_self]
          exact hα.le
        · by_cases hsm : s + 1 = m₀
          · dsimp only [base]; rw [dite_eq_left (by omega : s < m₀)]
            have hs_eq : s = m₀ - 1 := by omega
            have hd1 : dist (T^[m₀ - 1] x₀) (rep (γ 0)) < δT := by
              rw [hγ0]; exact lt_trans (hcell _) (by linarith [hr₀_δT])
            have hd3 : dist (T (rep (γ 0))) (rep (γ ⟨1, by omega⟩)) < α / 2 := by
              have hstep := hγp ⟨0, by omega⟩
              simpa [Fin.castSucc, Fin.succ] using hstep
            by_cases hL1 : L = 1
            · have hsp_eq : s + 1 = p := by dsimp [p]; omega
              have hys1 : y (s + 1) = x₀ := by
                dsimp only [y]; rw [hsp_eq, Nat.mod_self]
                simp only [base, dite_eq_left (by omega : 0 < m₀), Function.iterate_zero, id_eq]
              have hlast1 : (⟨1, by omega⟩ : Fin (L + 1)) = Fin.last L := by
                ext; simp [Fin.last]; omega
              have hcell_x0 := hcell x₀
              rw [dist_comm] at hcell_x0
              rw [hys1, hs_eq]
              rw [hlast1, hγlast] at hd3
              refine le_of_lt ?_
              calc dist (T (T^[m₀ - 1] x₀)) x₀
                  ≤ dist (T (T^[m₀ - 1] x₀)) (T (rep (γ 0))) +
                      (dist (T (rep (γ 0))) (rep (cell x₀)) + dist (rep (cell x₀)) x₀) := by
                    linarith [dist_triangle (T (T^[m₀ - 1] x₀)) (T (rep (γ 0))) x₀,
                      dist_triangle (T (rep (γ 0))) (rep (cell x₀)) x₀]
                _ < α / 6 + (α / 2 + r₀) := add_lt_add (hδT_uc hd1) (add_lt_add hd3 hcell_x0)
                _ ≤ α := by linarith [hα, hr₀_α]
            · have hys1 : y (s + 1) = rep (γ ⟨1, by omega⟩) := by
                dsimp only [y]; rw [Nat.mod_eq_of_lt (by dsimp [p]; omega)]
                dsimp only [base]; rw [dite_eq_right (by omega : ¬ s + 1 < m₀)]
                congr 2; ext; dsimp; omega
              rw [hys1, hs_eq]
              refine le_of_lt ?_
              calc dist (T (T^[m₀ - 1] x₀)) (rep (γ ⟨1, by omega⟩))
                  ≤ dist (T (T^[m₀ - 1] x₀)) (T (rep (γ 0))) +
                      dist (T (rep (γ 0))) (rep (γ ⟨1, by omega⟩)) := dist_triangle _ _ _
                _ < α / 6 + α / 2 := add_lt_add (hδT_uc hd1) hd3
                _ ≤ α := by linarith [hα]
          · by_cases hsp : s + 1 < p
            · have hys1 : y (s + 1) = base (s + 1) := by
                dsimp only [y]; rw [Nat.mod_eq_of_lt hsp]
              rw [hys1]; dsimp only [base]
              rw [dite_eq_right (by omega : ¬ s < m₀), dite_eq_right hs1]
              have hstep := hγp ⟨s - m₀ + 1, by dsimp [p] at hsp; omega⟩
              have hcast_eq : (⟨s - m₀ + 1, by dsimp [p] at hsp; omega⟩ : Fin L).castSucc =
                  ⟨min (s - m₀ + 1) L, by omega⟩ := by
                ext; simp only [Fin.val_castSucc]; dsimp [p] at hsp; omega
              have hsucc_eq : (⟨s - m₀ + 1, by dsimp [p] at hsp; omega⟩ : Fin L).succ =
                  ⟨min (s + 1 - m₀ + 1) L, by omega⟩ := by
                ext; simp only [Fin.val_succ]; dsimp [p] at hsp; omega
              rw [hcast_eq, hsucc_eq] at hstep
              exact hstep.le.trans (by linarith [hα])
            · have hsp_eq : s + 1 = p := by omega
              have hys1 : y (s + 1) = x₀ := by
                dsimp only [y]; rw [hsp_eq, Nat.mod_self]
                simp only [base, dite_eq_left (by omega : 0 < m₀), Function.iterate_zero, id_eq]
              rw [hys1]; dsimp only [base]; rw [dite_eq_right (by omega : ¬ s < m₀)]
              have hstep := hγp ⟨s - m₀ + 1, by dsimp [p] at hsm hsp_eq; omega⟩
              have hcast_eq : (⟨s - m₀ + 1, by dsimp [p] at hsm hsp_eq; omega⟩ : Fin L).castSucc =
                  ⟨min (s - m₀ + 1) L, by omega⟩ := by
                ext; simp only [Fin.val_castSucc]; dsimp [p] at hsm hsp_eq; omega
              have hsucc_eq : (⟨s - m₀ + 1, by dsimp [p] at hsm hsp_eq; omega⟩ : Fin L).succ =
                  Fin.last L := by
                ext; simp only [Fin.val_succ, Fin.val_last]; dsimp [p] at hsm hsp_eq; omega
              rw [hcast_eq, hsucc_eq, hγlast] at hstep
              have hcell_x0 := hcell x₀
              rw [dist_comm] at hcell_x0
              refine le_of_lt ?_
              calc dist (T (rep (γ ⟨min (s - m₀ + 1) L, _⟩))) x₀
                  ≤ dist (T (rep (γ ⟨min (s - m₀ + 1) L, _⟩))) (rep (cell x₀)) +
                      dist (rep (cell x₀)) x₀ := dist_triangle _ _ _
                _ < α / 2 + r₀ := add_lt_add hstep hcell_x0
                _ ≤ α := by linarith [hα, hr₀_α]
      refine ⟨p, y, by dsimp [p]; omega, by dsimp [p]; omega, ⟨fun t ↦ ?_, hy_per⟩, fun i hi ↦ ?_⟩
      · have ht_per : ∀ q r : ℕ, y (p * q + r) = y r := fun q r ↦ by
          induction q with
          | zero => simp
          | succ q ih => rw [show p * (q + 1) + r = p + (p * q + r) by ring, hy_per, ih]
        have ht_decomp : p * (t / p) + t % p = t := Nat.div_add_mod t p
        have ht1_eq : t + 1 = p * (t / p) + (t % p + 1) := by omega
        rw [← ht_decomp, ht_per (t / p) (t % p), ht_decomp, ht1_eq, ht_per (t / p) (t % p + 1)]
        exact hy_step (t % p) (Nat.mod_lt t hp_pos)
      · dsimp only [y]; rw [Nat.mod_eq_of_lt (by dsimp [p]; omega)]; simp [base, hi]
    let R : Y → ℕ → Finset (Fin M) := fun x t ↦
      Finset.univ.filter (GraphReachPos adj (cell (T^[t] x)))
    have hsucc_mem : ∀ (x : Y) (t : ℕ), cell (T^[t + 1] x) ∈ R x t := fun x t ↦ by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [Function.iterate_succ_apply']
      exact graphReachPos_of_adj (hadj_step (T^[t] x))
    have hR_anti : ∀ (x : Y) (t₁ t₂ : ℕ), t₁ ≤ t₂ → R x t₂ ⊆ R x t₁ := fun x t₁ t₂ hle c hc ↦ by
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
      clear hle
      induction d with
      | zero => simpa using hc
      | succ d ih =>
        have hstep1 : GraphReachPos adj (cell (T^[t₁ + d] x)) (cell (T^[t₁ + (d + 1)] x)) := by
          rw [← add_assoc, Function.iterate_succ_apply']
          exact graphReachPos_of_adj (hadj_step (T^[t₁ + d] x))
        exact ih (graphReachPos_trans hstep1 hc)
    have hR_card_pos : ∀ (x : Y) (t : ℕ), 1 ≤ (R x t).card := fun x t ↦
      Finset.card_pos.mpr ⟨cell (T^[t + 1] x), hsucc_mem x t⟩
    have hR_card_le : ∀ (x : Y) (t : ℕ), (R x t).card ≤ M := fun x t ↦
      (Finset.card_le_univ (R x t)).trans_eq (Fintype.card_fin M)
    have hdecomp_ind : ∀ (cardBound : ℕ) (x : Y) (m : ℕ),
        (R x 0).card ≤ cardBound →
        ∃ (k : ℕ) (a L p : Fin k → ℕ) (y : Fin k → (ℕ → Y)) (rem : Finset ℕ),
          k ≤ cardBound ∧ rem.card ≤ cardBound ∧ (∑ r : Fin k, L r ≤ m) ∧
          (Finset.range m ⊆
            rem ∪ Finset.univ.biUnion (fun r : Fin k ↦ Finset.Ico (a r) (a r + L r))) ∧
          (∀ r : Fin k, 1 ≤ L r ∧ L r ≤ p r ∧ p r ≤ L r + M ∧ a r + L r ≤ m) ∧
          (∀ r : Fin k, y r ∈ periodicPseudoOrbitSet T (p r) α) ∧
          (∀ (r : Fin k) (i : ℕ), i < L r → y r i = T^[a r + i] x) := by
      intro cardBound; induction cardBound with
      | zero => intro x _ hcard; have hpos := hR_card_pos x 0; linarith
      | succ c ih =>
        intro x m hcard
        by_cases hm2 : m < 2
        · refine ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, Finset.range m,
            Nat.zero_le _, by simp; omega, by simp, fun i hi ↦ Finset.mem_union_left _ hi,
            fun r ↦ Fin.elim0 r, fun r ↦ Fin.elim0 r, fun r ↦ Fin.elim0 r⟩
        · by_cases hsame : R x (m - 1) = R x 0
          · have hreach0 : GraphReachPos adj (cell (T^[(m - 1) - 1] (T x))) (cell (T x)) := by
              have hmem : cell (T x) ∈ R x (m - 1) := by
                rw [hsame]; simpa using hsucc_mem x 0
              have hr : GraphReachPos adj (cell (T^[m - 1] x)) (cell (T x)) :=
                (Finset.mem_filter.mp hmem).2
              rwa [show m - 1 = (m - 1 - 1) + 1 by omega, Function.iterate_succ_apply] at hr
            obtain ⟨p₀, y₀, hmp, hpM, hy_mem, hy_eq⟩ := hclose (T x) (m - 1) (by omega) hreach0
            refine ⟨1, fun _ ↦ 1, fun _ ↦ m - 1, fun _ ↦ p₀, fun _ ↦ y₀, {0},
              by omega, by simp, by simp, fun i hi ↦ ?_,
              fun _ ↦ ⟨by dsimp only; omega, hmp, hpM, by dsimp only; omega⟩,
              fun _ ↦ hy_mem, fun _ i hi ↦ ?_⟩
            · rw [Finset.mem_range] at hi
              rcases Nat.eq_zero_or_pos i with rfl | hipos
              · exact Finset.mem_union_left _ (Finset.mem_singleton_self 0)
              · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, ?_⟩)
                simp only [Finset.mem_Ico]; omega
            · dsimp only at hi ⊢
              rw [hy_eq i hi, show 1 + i = i + 1 by omega, Function.iterate_succ_apply]
          · have hex_jump : ∃ t : ℕ, R x (t + 1) ≠ R x 0 :=
              ⟨m - 2, by rw [show m - 2 + 1 = m - 1 by omega]; exact hsame⟩
            let t₀ : ℕ := Nat.find hex_jump
            have ht₀_spec : R x (t₀ + 1) ≠ R x 0 := Nat.find_spec hex_jump
            have ht₀_le : t₀ ≤ m - 2 := Nat.find_min' hex_jump (by
              rw [show m - 2 + 1 = m - 1 by omega]; exact hsame)
            have ht₀_eq : R x t₀ = R x 0 := by
              cases ht₀ : t₀ with
              | zero => rfl
              | succ t' =>
                by_contra hne'
                exact Nat.find_min hex_jump (by omega : t' < t₀) hne'
            let x' : Y := T^[t₀ + 1] x
            have hR_shift : R x' 0 = R x (t₀ + 1) := by
              dsimp only [R, x']; rw [Function.iterate_zero_apply]
            have hcard' : (R x' 0).card ≤ c := by
              rw [hR_shift]
              have hlt : (R x (t₀ + 1)).card < (R x 0).card :=
                Finset.card_lt_card
                  (Finset.ssubset_iff_subset_ne.mpr ⟨hR_anti x 0 (t₀ + 1) (by omega), ht₀_spec⟩)
              omega
            obtain ⟨k', a', L', p', y', rem', hk'c, hrem'c, hLsum',
              hcov', hp'spec, hy'mem, hy'eq⟩ :=
              ih x' (m - (t₀ + 1)) hcard'
            by_cases ht₀0 : t₀ = 0
            · refine ⟨k', fun r ↦ 1 + a' r, L', p', y', insert 0 (rem'.image (· + 1)),
                by omega, (Finset.card_insert_le _ _).trans (by
                  have := Finset.card_image_le (s := rem') (f := (· + 1)); omega),
                by omega, fun i hi ↦ ?_,
                fun r ↦ ⟨(hp'spec r).1, (hp'spec r).2.1, (hp'spec r).2.2.1,
                  by dsimp only; have := ht₀_le; have := (hp'spec r).2.2.2; omega⟩,
                hy'mem, fun r i hi ↦ ?_⟩
              · rw [Finset.mem_range] at hi
                rcases Nat.eq_zero_or_pos i with rfl | hipos
                · exact Finset.mem_union_left _ (Finset.mem_insert_self 0 _)
                · have hi' : i - 1 < m - (t₀ + 1) := by have := ht₀0; omega
                  rcases Finset.mem_union.mp (hcov' (Finset.mem_range.mpr hi')) with
                    hrem | hseg
                  · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem
                      (Finset.mem_image.mpr ⟨i - 1, hrem, by omega⟩))
                  · obtain ⟨r, _, hrIco⟩ := Finset.mem_biUnion.mp hseg
                    rw [Finset.mem_Ico] at hrIco
                    refine Finset.mem_union_right _
                      (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, ?_⟩)
                    rw [Finset.mem_Ico]; dsimp only; omega
              · rw [hy'eq r i hi, ← Function.iterate_add_apply]
                dsimp only [x']; rw [ht₀0]; congr 1; omega
            · have hreach₀ : GraphReachPos adj (cell (T^[t₀ - 1] (T x))) (cell (T x)) := by
                have hmem : cell (T x) ∈ R x t₀ := by rw [ht₀_eq]; simpa using hsucc_mem x 0
                have hr : GraphReachPos adj (cell (T^[t₀] x)) (cell (T x)) :=
                  (Finset.mem_filter.mp hmem).2
                rwa [show t₀ = (t₀ - 1) + 1 by omega, Function.iterate_succ_apply] at hr
              obtain ⟨p₀, y₀, hLp₀, hp₀M, hy₀_mem, hy₀_eq⟩ := hclose (T x) t₀ (by omega) hreach₀
              let a : Fin (k' + 1) → ℕ := Fin.cases 1 (fun r ↦ (t₀ + 1) + a' r)
              let L : Fin (k' + 1) → ℕ := Fin.cases t₀ L'
              let p : Fin (k' + 1) → ℕ := Fin.cases p₀ p'
              let y : Fin (k' + 1) → (ℕ → Y) := Fin.cases y₀ y'
              refine ⟨k' + 1, a, L, p, y, insert 0 (rem'.image (· + (t₀ + 1))),
                by omega, (Finset.card_insert_le _ _).trans (by
                  have := Finset.card_image_le (s := rem') (f := (· + (t₀ + 1))); omega),
                by dsimp [L]; rw [Fin.sum_univ_succ]; simp; omega,
                fun i hi ↦ ?_,
                Fin.cases ⟨by simp only [L, Fin.cases_zero]; omega, hLp₀, hp₀M, by
                    simp only [a, L, Fin.cases_zero]
                    have : Nat.find hex_jump ≤ m - 2 := ht₀_le; omega⟩
                  (fun r ↦ ⟨(hp'spec r).1, (hp'spec r).2.1, (hp'spec r).2.2.1, by
                    simp only [a, L, Fin.cases_succ]
                    have : Nat.find hex_jump ≤ m - 2 := ht₀_le
                    have := (hp'spec r).2.2.2; omega⟩),
                Fin.cases hy₀_mem hy'mem,
                Fin.cases (fun i hi ↦ ?_) (fun r' i hi ↦ ?_)⟩
              · rw [Finset.mem_range] at hi
                rcases Nat.eq_zero_or_pos i with rfl | hipos
                · exact Finset.mem_union_left _ (Finset.mem_insert_self 0 _)
                · by_cases hit₀ : i < t₀ + 1
                  · refine Finset.mem_union_right _
                      (Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, ?_⟩)
                    simp only [a, L, Fin.cases_zero, Finset.mem_Ico]; omega
                  · have hi' : i - (t₀ + 1) < m - (t₀ + 1) := by omega
                    rcases Finset.mem_union.mp (hcov' (Finset.mem_range.mpr hi')) with
                      hrem | hseg
                    · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem
                        (Finset.mem_image.mpr ⟨i - (t₀ + 1), hrem, by omega⟩))
                    · obtain ⟨r', _, hrIco⟩ := Finset.mem_biUnion.mp hseg
                      rw [Finset.mem_Ico] at hrIco
                      refine Finset.mem_union_right _
                        (Finset.mem_biUnion.mpr ⟨r'.succ, Finset.mem_univ _, ?_⟩)
                      simp only [a, L, Fin.cases_succ, Finset.mem_Ico]; omega
              · simp only [a, L, y, Fin.cases_zero] at hi ⊢
                rw [hy₀_eq i hi, show 1 + i = i + 1 by omega, Function.iterate_succ_apply]
              · simp only [a, L, y, Fin.cases_succ] at hi ⊢
                rw [hy'eq r' i hi, ← Function.iterate_add_apply]
                congr 1; omega
    exact ⟨M, hM_pos, fun x m ↦ hdecomp_ind M x m (hR_card_le x 0)⟩
  · exact ⟨1, le_rfl, fun x _ ↦ False.elim (hY ⟨x⟩)⟩

private lemma ppoScaledSepSum_lt_top {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    (T : Y → Y) (f : C(Y, ℝ)) (S : ℝ → ℝ) (p : ℕ) {r : ℝ} (α : ℝ) (hr : 0 < r) :
    ppoScaledSepSum T f S p r α < ⊤ := by
  obtain ⟨C, _, hC⟩ := Dynamics.exists_abs_le_of_continuous f
  obtain ⟨K, hK⟩ := isSeqBowenSeparated_card_le (periodicPseudoOrbitSet T p α) p hr
  rw [ppoScaledSepSum_def, seqScaledSepSum_def]
  refine lt_of_le_of_lt
    (b := (K : ℝ≥0∞) * ENNReal.ofReal (Real.exp (|S r| * ((p : ℝ) * C))))
    (iSup₂_le fun E hE ↦ ?_)
    (ENNReal.mul_lt_top (ENNReal.natCast_lt_top K) ENNReal.ofReal_lt_top)
  calc ∑ z ∈ E, ENNReal.ofReal (Real.exp (S r * ∑ i ∈ Finset.range p, f (z i)))
      ≤ ∑ _z ∈ E, ENNReal.ofReal (Real.exp (|S r| * ((p : ℝ) * C))) := by
        refine Finset.sum_le_sum fun z _ ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
        exact (le_abs_self _).trans <| by
          rw [_root_.abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_sum_range_le_mul f hC z p) (abs_nonneg _)
    _ = (E.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (|S r| * ((p : ℝ) * C))) := by simp
    _ ≤ (K : ℝ≥0∞) * ENNReal.ofReal (Real.exp (|S r| * ((p : ℝ) * C))) := by
        gcongr; exact hK E hE

/-- **Theorem 2.10(2)**: If in addition $f(x) \ge 0$ for all $x \in X$ and $S$ is non-increasing
on $(0, 1)$, then $Sdim(X, T, f, S) = PPSdim(X, T, f, S)$. -/
theorem sdim_eq_ppsdim {Y : Type*} [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    {T : Y → Y} (hT : Continuous T) (f : C(Y, ℝ)) (hf : ∀ x : Y, 0 ≤ f x)
    {S : ℝ → ℝ} (hS : IsScaleFunction S) (_hS_anti : AntitoneOn S (Set.Ioo (0 : ℝ) 1)) :
    sdim T f S = ppsdim T f S := by
  refine le_antisymm ?_ ?_
  · rw [sdim_eq_sep T f hS, ppsdim_eq_sep T f hS]
    obtain ⟨ω, hω_nonneg, hω0, hω_bd⟩ := Dynamics.exists_uniform_osc_tendsto_zero f
    obtain ⟨C, _, hC⟩ := Dynamics.exists_abs_le_of_continuous f
    obtain ⟨x₀⟩ := ‹Nonempty Y›
    have hr_half : Tendsto (fun ε : ℝ ↦ (1 / 2 : ℝ) * ε) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsGT_mul_const (by positivity)
    have herr_lim : Tendsto (fun ε : ℝ ↦ ω ((1 / 2 : ℝ) * ε) + ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using (hω0.comp hr_half).add (tendsto_id.mono_left nhdsWithin_le_nhds)
    refine limsup_scale_div_le_of_bound hS zero_lt_one (by positivity : 0 < (1 / 2 : ℝ))
      herr_lim C ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε
    simp only [one_mul, show (1 / 2 : ℝ) * ε = ε / 2 by ring]
    have hSε_pos : 0 < S ε := hS.1 ε hε
    have hShalf_pos : 0 < S (ε / 2) := hS.1 (ε / 2) ⟨half_pos hε.1, by linarith [hε.2]⟩
    set e₀ : ℝ := |S ε| * (ω (ε / 2) + ε) + |S ε - S (ε / 2)| * C
    by_contra hnot; push Not at hnot
    obtain ⟨β, hβ_gt, hβ_lt⟩ := EReal.exists_between_coe_real hnot
    have hinf_lt : (⨅ (α : ℝ) (_ : 0 < α),
          expGrowthSup (fun p ↦ ppoScaledSepSum T f S p (ε / 2) α)) <
        ((β - e₀ : ℝ) : EReal) := by
      generalize hx : (⨅ (α : ℝ) (_ : 0 < α),
        expGrowthSup (fun p ↦ ppoScaledSepSum T f S p (ε / 2) α)) = x at hβ_gt ⊢
      induction x with
      | bot => exact EReal.bot_lt_coe _
      | top => rw [EReal.coe_add_top] at hβ_gt; exact absurd hβ_gt not_top_lt
      | coe v =>
        rw [← EReal.coe_add, EReal.coe_lt_coe_iff] at hβ_gt
        exact EReal.coe_lt_coe_iff.mpr (by linarith)
    obtain ⟨α, hα, hppo_lt_γ⟩ : ∃ α > (0 : ℝ),
        expGrowthSup (fun p ↦ ppoScaledSepSum T f S p (ε / 2) α) < ((β - e₀ : ℝ) : EReal) := by
      by_contra! hnot_a; exact not_lt_of_ge (le_iInf₂ fun α hα ↦ hnot_a α hα) hinf_lt
    set γ : ℝ := β - e₀
    obtain ⟨M, hM1, hdecomp⟩ := exists_periodic_pseudoOrbit_decomp hT hα
    have hppo_nonneg : (0 : EReal) ≤ expGrowthSup (fun p ↦ ppoScaledSepSum T f S p (ε / 2) α) := by
      by_contra hlt0; push Not at hlt0
      obtain ⟨δ, hppo_gt_δ, hδ_lt0⟩ := EReal.exists_between_coe_real hlt0
      have hδ_real : δ < 0 := EReal.coe_lt_coe_iff.mp hδ_lt0
      obtain ⟨Nδ, hNδ⟩ := Filter.eventually_atTop.mp (eventually_le_exp hppo_gt_δ)
      obtain ⟨k₀, _, _, p₀, y₀, rem₀, _, hrem₀_card, _, hcov₀, hp₀spec, hy₀mem, _⟩ :=
        hdecomp x₀ (M + 1)
      have hk₀_pos : 0 < k₀ := by
        by_contra hk0
        have hk0' : k₀ = 0 := by omega
        subst hk0'
        have hsub : Finset.range (M + 1) ⊆ rem₀ := by
          intro i hi
          rcases Finset.mem_union.mp (hcov₀ hi) with hrem | hseg
          · exact hrem
          · obtain ⟨r, _, _⟩ := Finset.mem_biUnion.mp hseg; exact Fin.elim0 r
        have hle := (Finset.card_le_card hsub).trans hrem₀_card
        simp at hle
      let r₀ : Fin k₀ := ⟨0, hk₀_pos⟩
      have hp₀_pos : 1 ≤ p₀ r₀ := (hp₀spec r₀).1.trans (hp₀spec r₀).2.1
      let mult : ℕ := max 1 Nδ
      let p : ℕ := mult * p₀ r₀
      have hp_ge_Nδ : Nδ ≤ p := (le_max_right 1 Nδ).trans (Nat.le_mul_of_pos_right _ hp₀_pos)
      have hp_pos : 1 ≤ p := Nat.mul_pos (Nat.lt_of_lt_of_le zero_lt_one (le_max_left 1 Nδ)) hp₀_pos
      have hle_exp := hNδ p hp_ge_Nδ
      rw [← EReal.coe_natCast, ← EReal.coe_mul, EReal.exp_coe] at hle_exp
      have hy₀_mult_per : ∀ t : ℕ, y₀ r₀ (p + t) = y₀ r₀ t := by
        have hind : ∀ q t : ℕ, y₀ r₀ (q * p₀ r₀ + t) = y₀ r₀ t := fun q ↦ by
          induction q with
          | zero => intro t; simp
          | succ q ih =>
            intro t
            rw [show (q + 1) * p₀ r₀ + t = p₀ r₀ + (q * p₀ r₀ + t) by ring,
              (hy₀mem r₀).2, ih]
        exact hind mult
      have horb_mem : y₀ r₀ ∈ periodicPseudoOrbitSet T p α := ⟨(hy₀mem r₀).1, hy₀_mult_per⟩
      have hsep1 : IsSeqBowenSeparated (periodicPseudoOrbitSet T p α) p (ε / 2)
          ({y₀ r₀} : Finset _) :=
        ⟨Finset.coe_singleton _ ▸ Set.singleton_subset_iff.mpr horb_mem, by simp⟩
      have hge1 : (1 : ℝ≥0∞) ≤ ppoScaledSepSum T f S p (ε / 2) α := by
        calc (1 : ℝ≥0∞) = ENNReal.ofReal (Real.exp 0) := by simp
          _ ≤ ENNReal.ofReal (Real.exp (S (ε / 2) * ∑ i ∈ Finset.range p, f (y₀ r₀ i))) :=
              ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
                (mul_nonneg hShalf_pos.le (Finset.sum_nonneg fun i _ ↦ hf _)))
          _ ≤ ppoScaledSepSum T f S p (ε / 2) α := by
              simpa [ppoScaledSepSum_def, seqScaledSepSum_def] using
                le_iSup₂ (f := fun (v : Finset (ℕ → Y))
                    (_ : IsSeqBowenSeparated (periodicPseudoOrbitSet T p α) p (ε / 2) v) ↦
                  ∑ z ∈ v, ENNReal.ofReal (Real.exp (S (ε / 2) * ∑ i ∈ Finset.range p, f (z i))))
                  {y₀ r₀} hsep1
      have hlt1 : ENNReal.ofReal (Real.exp (δ * (p : ℝ))) < 1 :=
        (ENNReal.ofReal_lt_one).mpr (Real.exp_lt_one_iff.mpr
          (mul_neg_of_neg_of_pos hδ_real (Nat.cast_pos.mpr hp_pos)))
      exact not_lt_of_ge (hge1.trans hle_exp) hlt1
    have hγ_pos : 0 < γ := EReal.coe_pos.mp (hppo_nonneg.trans_lt hppo_lt_γ)
    have hβ_pos : 0 < β := by
      have he₀_pos : 0 < e₀ := by
        dsimp [e₀]
        have h1 : 0 < |S ε| * (ω (ε / 2) + ε) :=
          mul_pos (abs_pos.mpr hSε_pos.ne') (by linarith [hε.1, hω_nonneg (ε / 2)])
        have h2 : 0 ≤ |S ε - S (ε / 2)| * C :=
          mul_nonneg (abs_nonneg _) ((abs_nonneg (f x₀)).trans (hC x₀))
        linarith
      dsimp [γ] at hγ_pos; linarith
    obtain ⟨P₀_raw, hP₀_raw⟩ := Filter.eventually_atTop.mp (eventually_le_exp hppo_lt_γ)
    let P₀ : ℕ := max 1 P₀_raw
    have hP0_pos : 0 < P₀ := Nat.lt_of_lt_of_le zero_lt_one (le_max_left 1 P₀_raw)
    have hP₀ : ∀ b : ℕ, P₀ ≤ b → ppoScaledSepSum T f S b (ε / 2) α ≤ ((γ : EReal) * b).exp :=
      fun b hb ↦ hP₀_raw b ((le_max_right 1 P₀_raw).trans hb)
    let C₀ : ℝ := (Finset.range P₀).sup' ⟨0, Finset.mem_range.mpr hP0_pos⟩
      fun p ↦ (ppoScaledSepSum T f S p (ε / 2) α).toReal
    let B : ℝ := max 1 C₀
    have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left 1 C₀)
    have hB_ge_one : 1 ≤ B := le_max_left 1 C₀
    have hppo_all : ∀ p : ℕ,
        ppoScaledSepSum T f S p (ε / 2) α ≤
          ENNReal.ofReal (B * Real.exp (γ * (p : ℝ))) := fun p ↦ by
      by_cases hp : P₀ ≤ p
      · have h1 := hP₀ p hp
        rw [← EReal.coe_natCast, ← EReal.coe_mul, EReal.exp_coe] at h1
        exact h1.trans
          (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left (Real.exp_nonneg _) hB_ge_one))
      · have hle_C0 : (ppoScaledSepSum T f S p (ε / 2) α).toReal ≤ C₀ :=
          Finset.le_sup' (fun q ↦ (ppoScaledSepSum T f S q (ε / 2) α).toReal)
            (Finset.mem_range.mpr (by omega))
        have htop := (ppoScaledSepSum_lt_top T f S p α (half_pos hε.1)).ne
        rw [← ENNReal.ofReal_toReal htop]
        refine ENNReal.ofReal_le_ofReal ?_
        calc (ppoScaledSepSum T f S p (ε / 2) α).toReal
            ≤ B := hle_C0.trans (le_max_right 1 C₀)
          _ ≤ B * Real.exp (γ * (p : ℝ)) :=
              le_mul_of_one_le_right hB_pos.le
                (Real.one_le_exp (mul_nonneg hγ_pos.le (Nat.cast_nonneg p)))
    have hε4 : 0 < ε / 4 := by linarith [hε.1]
    obtain ⟨N_ε, hNε_pos, cell_ε, rep_ε, hcell_ε⟩ :=
      exists_finite_ball_partition (X := Y) hε4
    have hcell_ε_close : ∀ u v : Y, cell_ε u = cell_ε v → dist u v < ε := fun u v hce ↦ by
      calc dist u v ≤ dist u (rep_ε (cell_ε u)) + dist (rep_ε (cell_ε v)) v :=
            hce ▸ dist_triangle u (rep_ε (cell_ε u)) v
        _ < ε / 4 + ε / 4 := add_lt_add (hcell_ε u) (by rw [dist_comm]; exact hcell_ε v)
        _ < ε := by linarith [hε.1]
    let C_poly : ℕ := (M + 1) ^ 2 * (M + 1) ^ M * N_ε ^ M
    let C_rem : ℝ := Real.exp (S ε * ((M : ℝ) * C))
    have hCrem_pos : 0 < C_rem := Real.exp_pos _
    have hsep_bound : ∀ m : ℕ, 1 ≤ m →
        scaledSepSum T f S m ε ≤
          ((C_poly * m ^ (3 * M) : ℕ) : ℝ≥0∞) *
            ENNReal.ofReal (C_rem * B ^ M * Real.exp (β * ((m : ℝ) + (M : ℝ) ^ 2))) := by
      classical
      intro m hm
      rw [scaledSepSum_def, Dynamics.metricBowenSepSum_def]
      refine iSup₂_le fun E hE ↦ ?_
      choose kOf aOf LOf pOf yOf remOf hkM_of hrem_card_of hLsum_le_of hcov_of hp_spec_of
        hy_mem_of hy_eq_of using fun x : Y ↦ hdecomp x m
      let remSet : Y → Finset ℕ := fun x ↦ remOf x ∩ Finset.range m
      have hremSet_card : ∀ x : Y, (remSet x).card ≤ M := fun x ↦
        (Finset.card_le_card Finset.inter_subset_left).trans (hrem_card_of x)
      let SegSig := Σ k : Fin (M + 1),
        (Fin k.1 → Fin m) × (Fin k.1 → Fin m) × (Fin k.1 → Fin (M + 1))
      let RemSig := Σ d : Fin (M + 1), (Fin d.1 → Fin m × Fin N_ε)
      let Sig := SegSig × RemSig
      let segOf : Y → SegSig := fun x ↦
        ⟨⟨kOf x, Nat.lt_succ_of_le (hkM_of x)⟩,
         (fun r ↦ ⟨aOf x ⟨r.1, r.2⟩, by have := hp_spec_of x ⟨r.1, r.2⟩; omega⟩,
          fun r ↦ ⟨LOf x ⟨r.1, r.2⟩ - 1, by have := hp_spec_of x ⟨r.1, r.2⟩; omega⟩,
          fun r ↦ ⟨pOf x ⟨r.1, r.2⟩ - LOf x ⟨r.1, r.2⟩, by
            have := hp_spec_of x ⟨r.1, r.2⟩; omega⟩)⟩
      let remSigOf : Y → RemSig := fun x ↦
        ⟨⟨(remSet x).card, Nat.lt_succ_of_le (hremSet_card x)⟩,
         fun j ↦
           let el := (remSet x).equivFin.symm j
           (⟨el.1, Finset.mem_range.mp (Finset.mem_inter.mp el.2).2⟩, cell_ε (T^[el.1] x))⟩
      let sigOf : Y → Sig := fun x ↦ (segOf x, remSigOf x)
      have hseg_card : Fintype.card SegSig ≤ (M + 1) * m ^ M * m ^ M * (M + 1) ^ M := by
        rw [Fintype.card_sigma]
        calc ∑ k : Fin (M + 1),
              Fintype.card ((Fin k.1 → Fin m) × (Fin k.1 → Fin m) × (Fin k.1 → Fin (M + 1)))
            = ∑ k : Fin (M + 1), m ^ k.1 * (m ^ k.1 * (M + 1) ^ k.1) := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              simp [Fintype.card_prod, Fintype.card_fin]
          _ ≤ ∑ _k : Fin (M + 1), m ^ M * (m ^ M * (M + 1) ^ M) := Finset.sum_le_sum fun k _ ↦
              Nat.mul_le_mul (Nat.pow_le_pow_right hm (by omega))
                (Nat.mul_le_mul (Nat.pow_le_pow_right hm (by omega))
                  (Nat.pow_le_pow_right (by omega) (by omega)))
          _ = (M + 1) * m ^ M * m ^ M * (M + 1) ^ M := by simp [mul_assoc]
      have hrem_card_sig : Fintype.card RemSig ≤ (M + 1) * m ^ M * N_ε ^ M := by
        rw [Fintype.card_sigma]
        calc ∑ d : Fin (M + 1), Fintype.card (Fin d.1 → Fin m × Fin N_ε)
            = ∑ d : Fin (M + 1), (m * N_ε) ^ d.1 := by
              refine Finset.sum_congr rfl fun d _ ↦ ?_
              simp [Fintype.card_prod, Fintype.card_fin]
          _ ≤ ∑ _d : Fin (M + 1), (m * N_ε) ^ M := Finset.sum_le_sum fun d _ ↦
              Nat.pow_le_pow_right (Nat.mul_pos hm hNε_pos) (by omega)
          _ = (M + 1) * m ^ M * N_ε ^ M := by simp [mul_pow, mul_assoc]
      have hsig_card : Fintype.card Sig ≤ C_poly * m ^ (3 * M) := by
        rw [Fintype.card_prod]
        calc Fintype.card SegSig * Fintype.card RemSig
            ≤ ((M + 1) * m ^ M * m ^ M * (M + 1) ^ M) * ((M + 1) * m ^ M * N_ε ^ M) :=
              Nat.mul_le_mul hseg_card hrem_card_sig
          _ = C_poly * m ^ (3 * M) := by
              dsimp [C_poly]
              have hm3 : m ^ (3 * M) = m ^ M * m ^ M * m ^ M := by
                rw [show 3 * M = M + M + M by omega, pow_add, pow_add]
              rw [hm3]; ring
      have hbucket : ∀ s : Sig,
          (∑ x ∈ E.filter (fun x ↦ sigOf x = s),
            ENNReal.ofReal (Real.exp (S ε * birkhoffSum T f m x))) ≤
          ENNReal.ofReal (C_rem * B ^ M * Real.exp (β * ((m : ℝ) + (M : ℝ) ^ 2))) := by
        intro s
        let Es := E.filter (fun x ↦ sigOf x = s)
        rcases Es.eq_empty_or_nonempty with hemp | ⟨x_rep, hx_rep⟩
        · change ∑ x ∈ Es, _ ≤ _; rw [hemp]; simp
        · let k₀ : ℕ := s.1.1.1
          have hk_eq : ∀ x ∈ Es, kOf x = k₀ := fun x hx ↦ by
            have h1 := congrArg (fun z : Sig ↦ z.1.1.1) (Finset.mem_filter.mp hx).2
            dsimp [sigOf, segOf, k₀] at h1; exact h1
          let a₀ : Fin k₀ → ℕ := fun r ↦ (s.1.2.1 r).1
          let L₀ : Fin k₀ → ℕ := fun r ↦ (s.1.2.2.1 r).1 + 1
          let p₀ : Fin k₀ → ℕ := fun r ↦ L₀ r + (s.1.2.2.2 r).1
          have ha_eq : ∀ (x : Y) (hx : x ∈ Es) (r : Fin k₀),
              aOf x ⟨r.1, by rw [hk_eq x hx]; exact r.2⟩ = a₀ r := fun x hx r ↦ by
            have hseg : segOf x = s.1 := congrArg Prod.fst (Finset.mem_filter.mp hx).2
            have hval : ∀ (u v : SegSig) (huv : u = v) (r : Fin v.1.1),
                (u.2.1 ⟨r.1, by rw [huv]; exact r.2⟩).1 = (v.2.1 r).1 := by
              rintro u _ rfl r; rfl
            exact hval (segOf x) s.1 hseg r
          have hL_eq : ∀ (x : Y) (hx : x ∈ Es) (r : Fin k₀),
              LOf x ⟨r.1, by rw [hk_eq x hx]; exact r.2⟩ = L₀ r := fun x hx r ↦ by
            have hseg : segOf x = s.1 := congrArg Prod.fst (Finset.mem_filter.mp hx).2
            have hval : ∀ (u v : SegSig) (huv : u = v) (r : Fin v.1.1),
                (u.2.2.1 ⟨r.1, by rw [huv]; exact r.2⟩).1 = (v.2.2.1 r).1 := by
              rintro u _ rfl r; rfl
            have h2' := hval (segOf x) s.1 hseg r
            simp only [segOf] at h2'
            have := (hp_spec_of x ⟨r.1, by rw [hk_eq x hx]; exact r.2⟩).1
            dsimp only [L₀]; omega
          have hp_eq : ∀ (x : Y) (hx : x ∈ Es) (r : Fin k₀),
              pOf x ⟨r.1, by rw [hk_eq x hx]; exact r.2⟩ = p₀ r := fun x hx r ↦ by
            have hseg : segOf x = s.1 := congrArg Prod.fst (Finset.mem_filter.mp hx).2
            have hval : ∀ (u v : SegSig) (huv : u = v) (r : Fin v.1.1),
                (u.2.2.2 ⟨r.1, by rw [huv]; exact r.2⟩).1 = (v.2.2.2 r).1 := by
              rintro u _ rfl r; rfl
            have h2' := hval (segOf x) s.1 hseg r
            simp only [segOf] at h2'
            have := hL_eq x hx r; have := hp_spec_of x ⟨r.1, by rw [hk_eq x hx]; exact r.2⟩
            dsimp only [p₀]; omega
          let rem₀ : Finset ℕ := remSet x_rep
          have hrem_sub : ∀ (u v : Y), remSigOf u = remSigOf v →
              ∀ i ∈ remSet u, i ∈ remSet v ∧ cell_ε (T^[i] u) = cell_ε (T^[i] v) :=
            fun u v hruv i hi ↦ by
              have hd : (remSet u).card = (remSet v).card :=
                congrArg (fun z : RemSig ↦ z.1.1) hruv
              let ju : Fin (remSigOf u).1.1 := (remSet u).equivFin ⟨i, hi⟩
              let jv : Fin (remSigOf v).1.1 := ⟨ju.1, by dsimp only [remSigOf] at ju ⊢; omega⟩
              have hval : ∀ (r₁ r₂ : RemSig) (hr : r₁ = r₂) (j : Fin r₁.1.1),
                  r₁.2 j = r₂.2 ⟨j.1, by rw [← hr]; exact j.2⟩ := by
                rintro r₁ _ rfl j; rfl
              have h2 : (remSigOf u).2 ju = (remSigOf v).2 jv := hval _ _ hruv ju
              have hju_symm : ((remSet u).equivFin.symm ju).1 = i :=
                congrArg Subtype.val ((remSet u).equivFin.symm_apply_apply ⟨i, hi⟩)
              have hidx : i = ((remSet v).equivFin.symm jv).1 := by
                have h2' := congrArg (fun p : Fin m × Fin N_ε ↦ p.1.1) h2
                dsimp only [remSigOf] at h2'; rw [hju_symm] at h2'; exact h2'
              have hcell_eq : cell_ε (T^[i] u) = cell_ε (T^[i] v) := by
                have h2' := congrArg Prod.snd h2
                dsimp only [remSigOf] at h2'; rw [hju_symm, ← hidx] at h2'; exact h2'
              exact ⟨hidx ▸ ((remSet v).equivFin.symm jv).2, hcell_eq⟩
          have hrem_eq : ∀ x ∈ Es,
              remSet x = rem₀ ∧ ∀ i ∈ rem₀, cell_ε (T^[i] x) = cell_ε (T^[i] x_rep) := fun x hx ↦ by
            have hruv : remSigOf x = remSigOf x_rep :=
              (congrArg Prod.snd (Finset.mem_filter.mp hx).2).trans
                (congrArg Prod.snd (Finset.mem_filter.mp hx_rep).2).symm
            exact ⟨Finset.Subset.antisymm
              (fun i hi ↦ (hrem_sub x x_rep hruv i hi).1)
              (fun i hi ↦ (hrem_sub x_rep x hruv.symm i hi).1),
              fun i hi ↦ (hrem_sub x_rep x hruv.symm i hi).2.symm⟩
          let yEs : {x // x ∈ Es} → Fin k₀ → (ℕ → Y) := fun x r ↦
            yOf x.1 ⟨r.1, by rw [hk_eq x.1 x.2]; exact r.2⟩
          have hyEs_mem : ∀ (x : {x // x ∈ Es}) (r : Fin k₀),
              yEs x r ∈ periodicPseudoOrbitSet T (p₀ r) α := fun x r ↦ by
            have hmem := hy_mem_of x.1 ⟨r.1, by rw [hk_eq x.1 x.2]; exact r.2⟩
            rwa [hp_eq x.1 x.2 r] at hmem
          have hyEs_eq : ∀ (x : {x // x ∈ Es}) (r : Fin k₀) (i : ℕ), i < L₀ r →
              yEs x r i = T^[a₀ r + i] x.1 := fun x r i hi ↦ by
            have heq := hy_eq_of x.1 ⟨r.1, by rw [hk_eq x.1 x.2]; exact r.2⟩ i
              (by rwa [hL_eq x.1 x.2 r])
            rwa [ha_eq x.1 x.2 r] at heq
          have hyEs_sep_pair : ∀ (x₁ x₂ : {x // x ∈ Es}), x₁ ≠ x₂ →
              ∃ r : Fin k₀, ∃ j < p₀ r, ε < dist (yEs x₁ r j) (yEs x₂ r j) := by
            intro x₁ x₂ hne
            have hbw := hE.2 (Finset.mem_filter.mp x₁.2).1 (Finset.mem_filter.mp x₂.2).1
              (fun h ↦ hne (Subtype.ext h))
            dsimp only at hbw
            cases m with
            | zero => omega
            | succ m' =>
              rw [Dynamics.bowenDist_succ, Finset.lt_sup'_iff] at hbw
              obtain ⟨i, _, hi⟩ := hbw
              have hi_mem : i.1 ∈ Finset.range (m' + 1) := Finset.mem_range.mpr i.2
              have hi_not_rem : i.1 ∉ rem₀ := by
                intro hirem
                have hc1 := (hrem_eq x₁.1 x₁.2).2 i.1 hirem
                have hc2 := (hrem_eq x₂.1 x₂.2).2 i.1 hirem
                exact not_lt_of_ge (hcell_ε_close _ _ (hc1.trans hc2.symm)).le hi
              rcases Finset.mem_union.mp (hcov_of x₁.1 hi_mem) with hrem1 | hseg1
              · have hmem_rem0 : i.1 ∈ rem₀ := by
                  rw [← (hrem_eq x₁.1 x₁.2).1]
                  exact Finset.mem_inter.mpr ⟨hrem1, hi_mem⟩
                exact absurd hmem_rem0 hi_not_rem
              · obtain ⟨r1, _, hrIco⟩ := Finset.mem_biUnion.mp hseg1
                rw [Finset.mem_Ico] at hrIco
                let r : Fin k₀ := ⟨r1.1, by rw [← hk_eq x₁.1 x₁.2]; exact r1.2⟩
                have ha1 : aOf x₁.1 r1 = a₀ r := ha_eq x₁.1 x₁.2 r
                have hL1 : LOf x₁.1 r1 = L₀ r := hL_eq x₁.1 x₁.2 r
                let j : ℕ := i.1 - a₀ r
                have hj_lt_L : j < L₀ r := by dsimp [j]; omega
                refine ⟨r, j, hj_lt_L.trans_le (by dsimp [p₀]; omega), ?_⟩
                rw [hyEs_eq x₁ r j hj_lt_L, hyEs_eq x₂ r j hj_lt_L,
                  show a₀ r + j = i.1 by dsimp [j]; omega]
                exact hi
          have hEr_span : ∀ r : Fin k₀,
              ∃ Fr : Finset (ℕ → Y),
                (∀ z ∈ periodicPseudoOrbitSet T (p₀ r) α,
                  ∃ w ∈ Fr, ∀ i < p₀ r, dist (z i) (w i) ≤ ε / 2) ∧
                (∑ w ∈ Fr, ENNReal.ofReal (Real.exp (S ε * ∑ j ∈ Finset.range (p₀ r), f (w j)))) ≤
                  ENNReal.ofReal
                    (Real.exp ((|S ε - S (ε / 2)| * C + S ε * ε) * (p₀ r : ℝ))) *
                    ppoScaledSepSum T f S (p₀ r) (ε / 2) α := by
            intro r
            obtain ⟨Fr, hFr_sep, hFr_cov⟩ :=
              exists_maximal_isSeqBowenSeparated (periodicPseudoOrbitSet T (p₀ r) α) (p₀ r)
                (half_pos hε.1)
            refine ⟨Fr, hFr_cov, ?_⟩
            let Kr : ℝ≥0∞ :=
              ENNReal.ofReal (Real.exp ((|S ε - S (ε / 2)| * C + S ε * ε) * (p₀ r : ℝ)))
            calc ∑ w ∈ Fr, ENNReal.ofReal (Real.exp (S ε * ∑ j ∈ Finset.range (p₀ r), f (w j)))
                ≤ ∑ w ∈ Fr, Kr *
                    ENNReal.ofReal (Real.exp (S (ε / 2) * ∑ j ∈ Finset.range (p₀ r), f (w j))) := by
                  refine Finset.sum_le_sum fun w _ ↦ ?_
                  dsimp only [Kr]; rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
                  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
                  have h1 : (S ε - S (ε / 2)) * ∑ j ∈ Finset.range (p₀ r), f (w j) ≤
                      |S ε - S (ε / 2)| * ((p₀ r : ℝ) * C) :=
                    (le_abs_self _).trans <| by
                      rw [_root_.abs_mul]
                      exact mul_le_mul_of_nonneg_left
                        (abs_sum_range_le_mul f hC w (p₀ r)) (abs_nonneg _)
                  have h2 : 0 ≤ S ε * ε * (p₀ r : ℝ) :=
                    mul_nonneg (mul_nonneg hSε_pos.le hε.1.le) (Nat.cast_nonneg _)
                  linarith
              _ = Kr * ∑ w ∈ Fr,
                    ENNReal.ofReal (Real.exp (S (ε / 2) * ∑ j ∈ Finset.range (p₀ r), f (w j))) := by
                  rw [Finset.mul_sum]
              _ ≤ Kr * ppoScaledSepSum T f S (p₀ r) (ε / 2) α := by
                  gcongr
                  rw [ppoScaledSepSum_def, seqScaledSepSum_def]
                  exact le_iSup₂ (f := fun (v : Finset (ℕ → Y))
                      (_ : IsSeqBowenSeparated
                        (periodicPseudoOrbitSet T (p₀ r) α) (p₀ r) (ε / 2) v) ↦
                    ∑ w ∈ v, ENNReal.ofReal
                      (Real.exp (S (ε / 2) * ∑ j ∈ Finset.range (p₀ r), f (w j))))
                    Fr hFr_sep
          choose Fr hFr_span hFr_sum using hEr_span
          choose wOf hw_mem hw_dist using fun (x : {x // x ∈ Es}) (r : Fin k₀) ↦
            hFr_span r (yEs x r) (hyEs_mem x r)
          let tupleOf : {x // x ∈ Es} → (Π r : Fin k₀, {w // w ∈ Fr r}) :=
            fun x r ↦ ⟨wOf x r, hw_mem x r⟩
          have htuple_inj : Function.Injective tupleOf := fun x₁ x₂ heq ↦ by
            by_contra hne
            obtain ⟨r, j, hj, hsep⟩ := hyEs_sep_pair x₁ x₂ hne
            have hw_eq : wOf x₁ r = wOf x₂ r := congrArg Subtype.val (congrFun heq r)
            have htri := dist_triangle (yEs x₁ r j) (wOf x₁ r j) (yEs x₂ r j)
            rw [dist_comm (wOf x₁ r j) (yEs x₂ r j)] at htri
            linarith [hw_dist x₁ r j hj, show dist (yEs x₂ r j) (wOf x₁ r j) ≤ ε / 2 from
              hw_eq ▸ hw_dist x₂ r j hj]
          have hbirk_split : ∀ x : {x // x ∈ Es},
              birkhoffSum T f m x.1 ≤
                (M : ℝ) * C + ∑ r : Fin k₀, ∑ j ∈ Finset.range (L₀ r), f (yEs x r j) := by
            intro x
            have hcov_x : Finset.range m ⊆
                rem₀ ∪ Finset.univ.biUnion (fun r : Fin k₀ ↦ Finset.Ico (a₀ r) (a₀ r + L₀ r)) := by
              intro i hi
              rcases Finset.mem_union.mp (hcov_of x.1 hi) with hrem | hseg
              · exact Finset.mem_union_left _
                  ((hrem_eq x.1 x.2).1 ▸ Finset.mem_inter.mpr ⟨hrem, hi⟩)
              · obtain ⟨r1, _, hrIco⟩ := Finset.mem_biUnion.mp hseg
                let r : Fin k₀ := ⟨r1.1, by rw [← hk_eq x.1 x.2]; exact r1.2⟩
                refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, ?_⟩)
                rwa [← ha_eq x.1 x.2 r, ← hL_eq x.1 x.2 r]
            have hsum_sub : birkhoffSum T f m x.1 ≤
                (∑ i ∈ rem₀, f (T^[i] x.1)) +
                  ∑ r : Fin k₀, ∑ i ∈ Finset.Ico (a₀ r) (a₀ r + L₀ r), f (T^[i] x.1) := by
              calc birkhoffSum T f m x.1
                  = ∑ i ∈ Finset.range m, f (T^[i] x.1) := rfl
                _ ≤ ∑ i ∈ rem₀ ∪
                      Finset.univ.biUnion (fun r : Fin k₀ ↦ Finset.Ico (a₀ r) (a₀ r + L₀ r)),
                      f (T^[i] x.1) :=
                    Finset.sum_le_sum_of_subset_of_nonneg hcov_x (fun _ _ _ ↦ hf _)
                _ ≤ (∑ i ∈ rem₀, f (T^[i] x.1)) +
                      ∑ i ∈ Finset.univ.biUnion (fun r : Fin k₀ ↦ Finset.Ico (a₀ r) (a₀ r + L₀ r)),
                        f (T^[i] x.1) :=
                    sum_union_le_of_nonneg _ _ (fun _ ↦ hf _)
                _ ≤ (∑ i ∈ rem₀, f (T^[i] x.1)) +
                      ∑ r : Fin k₀, ∑ i ∈ Finset.Ico (a₀ r) (a₀ r + L₀ r), f (T^[i] x.1) :=
                    add_le_add_right (sum_biUnion_le_of_nonneg _ _ (fun _ ↦ hf _)) _
            have hrem_bd : ∑ i ∈ rem₀, f (T^[i] x.1) ≤ (M : ℝ) * C := by
              calc ∑ i ∈ rem₀, f (T^[i] x.1)
                  ≤ ∑ _i ∈ rem₀, C :=
                    Finset.sum_le_sum fun i _ ↦ (le_abs_self _).trans (hC _)
                _ = (rem₀.card : ℝ) * C := by simp
                _ ≤ (M : ℝ) * C :=
                    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hremSet_card x_rep))
                      ((abs_nonneg (f x₀)).trans (hC x₀))
            have hseg_eq : ∀ r : Fin k₀,
                (∑ i ∈ Finset.Ico (a₀ r) (a₀ r + L₀ r), f (T^[i] x.1)) =
                  ∑ j ∈ Finset.range (L₀ r), f (yEs x r j) := fun r ↦ by
              rw [Finset.sum_Ico_eq_sum_range, add_tsub_cancel_left]
              exact Finset.sum_congr rfl fun j hj ↦ by
                rw [hyEs_eq x r j (Finset.mem_range.mp hj)]
            simp_rw [hseg_eq] at hsum_sub
            linarith
          have hbirk_p : ∀ x : {x // x ∈ Es},
              (∑ r : Fin k₀, ∑ j ∈ Finset.range (L₀ r), f (yEs x r j)) ≤
                ∑ r : Fin k₀, (∑ j ∈ Finset.range (p₀ r), f (wOf x r j) +
                  (p₀ r : ℝ) * ω (ε / 2)) := fun x ↦ Finset.sum_le_sum fun r _ ↦ by
            calc ∑ j ∈ Finset.range (L₀ r), f (yEs x r j)
                ≤ ∑ j ∈ Finset.range (p₀ r), f (yEs x r j) :=
                  Finset.sum_le_sum_of_subset_of_nonneg
                    (Finset.range_mono (by dsimp [p₀]; omega)) (fun _ _ _ ↦ hf _)
              _ ≤ ∑ j ∈ Finset.range (p₀ r), (f (wOf x r j) + ω (ε / 2)) := by
                  refine Finset.sum_le_sum fun j hj ↦ ?_
                  linarith [le_abs_self (f (yEs x r j) - f (wOf x r j)),
                    hω_bd (hw_dist x r j (Finset.mem_range.mp hj))]
              _ = ∑ j ∈ Finset.range (p₀ r), f (wOf x r j) + (p₀ r : ℝ) * ω (ε / 2) := by
                  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
                    _root_.nsmul_eq_mul]
          have hk0_le_M : k₀ ≤ M := Nat.lt_succ_iff.mp s.1.1.2
          have hp0_sum_le : (∑ r : Fin k₀, (p₀ r : ℝ)) ≤ (m : ℝ) + (M : ℝ) ^ 2 := by
            have hL_le_m : ∑ r : Fin k₀, L₀ r ≤ m := by
              have hk_rep := hk_eq x_rep hx_rep
              refine (le_of_eq ?_).trans (hLsum_le_of x_rep)
              exact Finset.sum_bij (fun r _ ↦ (⟨r.1, by rw [hk_rep]; exact r.2⟩ : Fin (kOf x_rep)))
                (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
                (fun r _ ↦ ⟨⟨r.1, by rw [← hk_rep]; exact r.2⟩, Finset.mem_univ _, rfl⟩)
                (fun r _ ↦ (hL_eq x_rep hx_rep r).symm)
            have hnat : ∑ r : Fin k₀, p₀ r ≤ m + M * M := by
              calc ∑ r : Fin k₀, p₀ r
                  ≤ ∑ r : Fin k₀, (L₀ r + M) := Finset.sum_le_sum fun r _ ↦ by
                    have := hp_spec_of x_rep ⟨r.1, by rw [hk_eq x_rep hx_rep]; exact r.2⟩
                    have := hL_eq x_rep hx_rep r; have := hp_eq x_rep hx_rep r; omega
                _ = (∑ r : Fin k₀, L₀ r) + k₀ * M := by
                    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul]
                _ ≤ m + M * M := Nat.add_le_add hL_le_m (Nat.mul_le_mul_right M hk0_le_M)
            have hcast : ((∑ r : Fin k₀, p₀ r : ℕ) : ℝ) ≤ ((m + M * M : ℕ) : ℝ) :=
              Nat.cast_le.mpr hnat
            push_cast at hcast; nlinarith
          calc ∑ x ∈ Es, ENNReal.ofReal (Real.exp (S ε * birkhoffSum T f m x))
              = ∑ x : {x // x ∈ Es},
                  ENNReal.ofReal (Real.exp (S ε * birkhoffSum T f m x.1)) :=
                (Finset.sum_coe_sort Es _).symm
            _ ≤ ∑ x : {x // x ∈ Es}, ENNReal.ofReal C_rem *
                  ∏ r : Fin k₀,
                    (ENNReal.ofReal (Real.exp (S ε * (p₀ r : ℝ) * ω (ε / 2))) *
                      ENNReal.ofReal
                        (Real.exp (S ε * ∑ j ∈ Finset.range (p₀ r), f (wOf x r j)))) := by
                refine Finset.sum_le_sum fun x _ ↦ ?_
                have hprod_eq :
                    ENNReal.ofReal C_rem *
                      (∏ r : Fin k₀,
                        (ENNReal.ofReal (Real.exp (S ε * (p₀ r : ℝ) * ω (ε / 2))) *
                          ENNReal.ofReal
                            (Real.exp (S ε * ∑ j ∈ Finset.range (p₀ r), f (wOf x r j))))) =
                    ENNReal.ofReal (Real.exp (S ε *
                      ((M : ℝ) * C + ∑ r : Fin k₀, (∑ j ∈ Finset.range (p₀ r), f (wOf x r j) +
                        (p₀ r : ℝ) * ω (ε / 2))))) := by
                  simp only [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
                  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ Real.exp_nonneg _),
                    ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_sum, ← Real.exp_add]
                  congr 2
                  have hsum_r : (∑ r : Fin k₀, (S ε * (p₀ r : ℝ) * ω (ε / 2) +
                      S ε * ∑ j ∈ Finset.range (p₀ r), f (wOf x r j))) =
                      ∑ r : Fin k₀, S ε * (∑ j ∈ Finset.range (p₀ r), f (wOf x r j) +
                        (p₀ r : ℝ) * ω (ε / 2)) :=
                    Finset.sum_congr rfl fun r _ ↦ by ring
                  rw [hsum_r, ← Finset.mul_sum]; ring
                rw [hprod_eq]
                exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
                  (mul_le_mul_of_nonneg_left
                    ((hbirk_split x).trans (add_le_add_right (hbirk_p x) _)) hSε_pos.le))
            _ = ENNReal.ofReal C_rem * ∑ x : {x // x ∈ Es},
                  ∏ r : Fin k₀,
                    (ENNReal.ofReal (Real.exp (S ε * (p₀ r : ℝ) * ω (ε / 2))) *
                      ENNReal.ofReal
                        (Real.exp (S ε * ∑ j ∈ Finset.range (p₀ r), f (wOf x r j)))) := by
                rw [Finset.mul_sum]
            _ ≤ ENNReal.ofReal C_rem * ∑ t ∈ (Finset.univ : Finset {x // x ∈ Es}).image tupleOf,
                  ∏ r : Fin k₀,
                    (ENNReal.ofReal (Real.exp (S ε * (p₀ r : ℝ) * ω (ε / 2))) *
                      ENNReal.ofReal
                        (Real.exp (S ε * ∑ j ∈ Finset.range (p₀ r), f ((t r).1 j)))) := by
                rw [Finset.sum_image (s := (Finset.univ : Finset {x // x ∈ Es}))
                  fun _ _ _ _ h ↦ htuple_inj h]
            _ ≤ ENNReal.ofReal C_rem * ∑ t : Π r : Fin k₀, {w // w ∈ Fr r},
                  ∏ r : Fin k₀,
                    (ENNReal.ofReal (Real.exp (S ε * (p₀ r : ℝ) * ω (ε / 2))) *
                      ENNReal.ofReal
                        (Real.exp (S ε * ∑ j ∈ Finset.range (p₀ r), f ((t r).1 j)))) := by
                gcongr
                exact Finset.subset_univ _
            _ = ENNReal.ofReal C_rem * ∏ r : Fin k₀,
                  (ENNReal.ofReal (Real.exp (S ε * (p₀ r : ℝ) * ω (ε / 2))) *
                    ∑ w ∈ Fr r, ENNReal.ofReal
                      (Real.exp (S ε * ∑ j ∈ Finset.range (p₀ r), f (w j)))) := by
                congr 1
                rw [Finset.prod_congr rfl fun r _ ↦ by rw [Finset.mul_sum, ← Finset.sum_coe_sort]]
                convert (Fintype.prod_sum _).symm; rfl
            _ ≤ ENNReal.ofReal C_rem * ∏ r : Fin k₀,
                  (ENNReal.ofReal (Real.exp (S ε * (p₀ r : ℝ) * ω (ε / 2))) *
                    (ENNReal.ofReal
                      (Real.exp ((|S ε - S (ε / 2)| * C + S ε * ε) * (p₀ r : ℝ))) *
                      ENNReal.ofReal (B * Real.exp (γ * (p₀ r : ℝ))))) := by
                gcongr with r _; exact (hFr_sum r).trans (by gcongr; exact hppo_all (p₀ r))
            _ = ENNReal.ofReal (C_rem * B ^ k₀ * Real.exp (β * ∑ r : Fin k₀, (p₀ r : ℝ))) := by
                have hfac : ∀ r : Fin k₀,
                    ENNReal.ofReal (Real.exp (S ε * (p₀ r : ℝ) * ω (ε / 2))) *
                      (ENNReal.ofReal
                        (Real.exp ((|S ε - S (ε / 2)| * C + S ε * ε) * (p₀ r : ℝ))) *
                        ENNReal.ofReal (B * Real.exp (γ * (p₀ r : ℝ)))) =
                    ENNReal.ofReal (B * Real.exp (β * (p₀ r : ℝ))) := fun r ↦ by
                  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),
                    ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
                  congr 1
                  calc Real.exp (S ε * (p₀ r : ℝ) * ω (ε / 2)) *
                        (Real.exp ((|S ε - S (ε / 2)| * C + S ε * ε) * (p₀ r : ℝ)) *
                          (B * Real.exp (γ * (p₀ r : ℝ))))
                      = B * (Real.exp (S ε * (p₀ r : ℝ) * ω (ε / 2)) *
                          (Real.exp ((|S ε - S (ε / 2)| * C + S ε * ε) * (p₀ r : ℝ)) *
                            Real.exp (γ * (p₀ r : ℝ)))) := by ring
                    _ = B * Real.exp (S ε * (p₀ r : ℝ) * ω (ε / 2) +
                          ((|S ε - S (ε / 2)| * C + S ε * ε) * (p₀ r : ℝ) +
                            γ * (p₀ r : ℝ))) := by
                        rw [← Real.exp_add, ← Real.exp_add]
                    _ = B * Real.exp (β * (p₀ r : ℝ)) := by
                        congr 2; dsimp [γ, e₀]; rw [abs_of_pos hSε_pos]; ring
                simp_rw [hfac]
                rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ by positivity),
                  Finset.prod_mul_distrib,
                  Finset.prod_const, Finset.card_fin, ← Real.exp_sum, Finset.mul_sum,
                  ← ENNReal.ofReal_mul hCrem_pos.le, mul_assoc]
            _ ≤ ENNReal.ofReal (C_rem * B ^ M * Real.exp (β * ((m : ℝ) + (M : ℝ) ^ 2))) := by
                rw [mul_assoc C_rem, mul_assoc C_rem]
                exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
                  (mul_le_mul (pow_le_pow_right₀ hB_ge_one hk0_le_M)
                    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hp0_sum_le hβ_pos.le))
                    (Real.exp_nonneg _) (pow_nonneg hB_pos.le M)) hCrem_pos.le)
      calc ∑ x ∈ E, ENNReal.ofReal (Real.exp (S ε * birkhoffSum T f m x))
          = ∑ s ∈ (Finset.univ : Finset Sig), ∑ x ∈ E.filter (fun x ↦ sigOf x = s),
              ENNReal.ofReal (Real.exp (S ε * birkhoffSum T f m x)) := by
            rw [← Finset.sum_fiberwise_of_maps_to (g := sigOf) (t := Finset.univ)
              (fun _ _ ↦ Finset.mem_univ _)]
        _ ≤ ∑ _s ∈ (Finset.univ : Finset Sig),
              ENNReal.ofReal (C_rem * B ^ M * Real.exp (β * ((m : ℝ) + (M : ℝ) ^ 2))) :=
            Finset.sum_le_sum fun s _ ↦ hbucket s
        _ = (Fintype.card Sig : ℝ≥0∞) *
              ENNReal.ofReal (C_rem * B ^ M * Real.exp (β * ((m : ℝ) + (M : ℝ) ^ 2))) := by
            rw [Finset.sum_const, Finset.card_univ (α := Sig), _root_.nsmul_eq_mul]
        _ ≤ ((C_poly * m ^ (3 * M) : ℕ) : ℝ≥0∞) *
              ENNReal.ofReal (C_rem * B ^ M * Real.exp (β * ((m : ℝ) + (M : ℝ) ^ 2))) := by gcongr
    have hgrowth_le : expGrowthSup (fun m ↦ scaledSepSum T f S m ε) ≤ (β : EReal) := by
      rw [expGrowthSup_le_iff]; intro b hb; induction b with
      | bot => exact absurd hb not_lt_bot
      | top =>
        filter_upwards [eventually_ge_atTop 1] with m hm
        rw [EReal.top_mul_of_pos (Nat.cast_pos'.mpr hm), EReal.exp_top]; exact le_top
      | coe b' =>
        have hgap : 0 < b' - β := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hb)
        let K_poly : ℝ := (C_poly : ℝ) * (C_rem * B ^ M * Real.exp (β * (M : ℝ) ^ 2))
        have htend :
            Tendsto (fun m : ℕ ↦ K_poly * ((m : ℝ) ^ (3 * M)) * Real.exp (-((b' - β) * (m : ℝ))))
            atTop (𝓝 0) := by
          have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (3 * M)).comp
            (tendsto_natCast_atTop_atTop.atTop_mul_const hgap)
          have heq : (fun m : ℕ ↦ K_poly * ((m : ℝ) ^ (3 * M)) * Real.exp (-((b' - β) * (m : ℝ)))) =
              fun m : ℕ ↦ (K_poly / (b' - β) ^ (3 * M)) *
                (((m : ℝ) * (b' - β)) ^ (3 * M) *
                  Real.exp (-((m : ℝ) * (b' - β)))) := funext fun m ↦ by
            have hne : (b' - β) ^ (3 * M) ≠ 0 := pow_ne_zero (3 * M) hgap.ne'
            rw [mul_pow]; field_simp [hne]
          rw [heq]; simpa using h1.const_mul (K_poly / (b' - β) ^ (3 * M))
        filter_upwards [htend.eventually (gt_mem_nhds zero_lt_one),
          eventually_ge_atTop 1] with m hm1 hm_pos
        rw [← EReal.coe_natCast, ← EReal.coe_mul, EReal.exp_coe]
        refine (hsep_bound m hm_pos).trans ?_
        have hcast_lhs : ((C_poly * m ^ (3 * M) : ℕ) : ℝ≥0∞) *
            ENNReal.ofReal (C_rem * B ^ M * Real.exp (β * ((m : ℝ) + (M : ℝ) ^ 2))) =
            ENNReal.ofReal (K_poly * (m : ℝ) ^ (3 * M) * Real.exp (β * (m : ℝ))) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1; push_cast; dsimp [K_poly]; rw [mul_add, Real.exp_add]; ring
        rw [hcast_lhs]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [show Real.exp (b' * (m : ℝ)) =
            Real.exp ((b' - β) * (m : ℝ)) * Real.exp (β * (m : ℝ)) by
          rw [← Real.exp_add]; congr 1; ring]
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
        have hmul_lt := mul_lt_mul_of_pos_right hm1 (Real.exp_pos ((b' - β) * (m : ℝ)))
        rw [one_mul, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul_lt
        exact hmul_lt.le
    exact not_le_of_gt hβ_lt hgrowth_le
  · rw [ppsdim_eq_sep T f hS, sdim_eq_psdim hT f hS, psdim_eq_sep T f hS]
    refine limsup_le_limsup ?_ (by isBoundedDefault) (by isBoundedDefault)
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε
    refine ereal_div_coe_le_div_coe (iInf₂_mono fun α _ ↦ expGrowthSup_monotone fun n ↦ ?_)
      (hS.1 ε hε)
    rw [ppoScaledSepSum_def, poScaledSepSum_def, seqScaledSepSum_def, seqScaledSepSum_def]
    exact biSup_mono fun _ hE ↦ ⟨fun x hx ↦ (hE.1 hx).1, hE.2⟩

end Theorem2_10_Part2

end Papers.arxiv_2305_04057
