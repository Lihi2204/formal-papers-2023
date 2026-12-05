module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex S. Arvanitakis, "Topological defects
   as lagrangian correspondences", arXiv:2301.04143 (v1), https://arxiv.org/abs/2301.04143v1, DOI:
   https://doi.org/10.1103/PhysRevD.107.066016. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_04143.WuYangPrescription
import TauCeti.Data.Fin.Basic
import TauCeti.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.Sort
import Mathlib.Order.Fin.InsertNth
import Mathlib.Tactic.FinCases

/-!
# Multi-Patch Wu–Yang Invariance Modulo `2πℤ` and Cotangent Witness

This module proves full partition-independence modulo `2πℤ` for `wuYangPartitionAction` across
arbitrary refinements and patch choices (`alvarez1985topological`, `arXiv:2301.04143v1` Sec. 2),
and constructs a concrete two-patch `WuYangPatchSystem` on `(T^* ℝ, ω)`, under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2301_04143.wuYangPartitionAction_insert_patch`: inserting a redundant split
  leaves `wuYangPartitionAction` invariant modulo `2πℤ`.
* `Papers.arxiv_2301_04143.wuYangPartitionAction_mod_two_pi_invariant`: full partition and
  patch independence of `wuYangPartitionAction` modulo `2 * Real.pi * ℤ`.
* `Papers.arxiv_2301_04143.wuYangCotangentSystem`: genuine two-patch `WuYangPatchSystem` on
  `CotangentBundle 𝓘(ℝ) ℝ` with non-constant overlap transition `g_{01}(x, p) = x`.

## Source correspondence

* Multi-patch Wu–Yang invariance (`arXivV3.tex:117`):
  `wuYangPartitionAction_insert_patch`, `wuYangPartitionAction_mod_two_pi_invariant`.
* Concrete `T^* ℝ` realization (`arXivV3.tex:104-116`): `wuYangCotangentSystem`.

## Formalization Notes

None.
-/

public noncomputable section

open Bundle Filter MeasureTheory Set TopologicalSpace Topology
open scoped ContDiff Manifold

namespace Papers.arxiv_2301_04143

private lemma succAbove_castSucc_succ_eq {n : ℕ} (k i : Fin (n + 1)) :
    (k.succ.succAbove i).castSucc = k.succ.castSucc.succAbove i.castSucc := by
  ext; simp only [Fin.val_castSucc, Fin.val_succAbove, Fin.val_succ]

private lemma succAbove_succ_succ_eq {n : ℕ} (k i : Fin (n + 1)) (hi : i ≠ k) :
    (k.succ.succAbove i).succ = k.succ.castSucc.succAbove i.succ := by
  have hne : (i : ℕ) ≠ k := fun h ↦ hi (Fin.ext h)
  ext; simp only [Fin.val_succ, Fin.val_succAbove, Fin.val_castSucc]; split_ifs <;> omega

/-- **Inserting a redundant patch** by splitting interval `k` at `s` (keeping patch `α k` on both
halves) changes `wuYangPartitionAction` by `sys.g (α k) (α k) (γ s) ∈ 2πℤ`. -/
theorem wuYangPartitionAction_insert_patch {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {σ : TauCeti.SmoothTwoForm I M} {ι : Type*}
    (sys : WuYangPatchSystem I σ ι) {h : M → ℝ} {γ : ℝ → M} {n : ℕ}
    (α : Fin (n + 1) → ι) (t : Fin (n + 2) → ℝ) (k : Fin (n + 1)) (s : ℝ)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ) (hh : Continuous h)
    (hs1 : γ '' uIcc (t k.castSucc) s ⊆ sys.U (α k))
    (hs2 : γ '' uIcc s (t k.succ) ⊆ sys.U (α k)) :
    ∃ m : ℤ,
      wuYangPartitionAction sys h γ (Fin.insertNth (α := fun _ ↦ ι) k.succ (α k) α)
          (Fin.insertNth (α := fun _ ↦ ℝ) k.succ.castSucc s t) -
        wuYangPartitionAction sys h γ α t =
      (m : ℝ) * (2 * Real.pi) := by
  let α' := Fin.insertNth (α := fun _ ↦ ι) k.succ (α k) α
  let t' := Fin.insertNth (α := fun _ ↦ ℝ) k.succ.castSucc s t
  obtain ⟨m, hm⟩ := sys.g_self_mod_two_pi (α k) (hs1 (mem_image_of_mem γ right_mem_uIcc))
  refine ⟨m, ?_⟩
  have hka : α' k.castSucc = α k := Fin.insertNth_succ_apply_castSucc k (α k) α
  have hkt0 : t' k.castSucc.castSucc = t k.castSucc := by
    dsimp only [t']; conv_lhs => rw [← Fin.succAbove_succ_self k, succAbove_castSucc_succ_eq]
    exact Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ) _ _ _ _
  have hkt1 : t' k.castSucc.succ = s := by
    dsimp only [t']; rw [Fin.succ_castSucc, Fin.insertNth_apply_same (α := fun _ ↦ ℝ)]
  have hkt2 : t' k.succ.castSucc = s := Fin.insertNth_apply_same (α := fun _ ↦ ℝ) _ _ _
  have hkt3 : t' k.succ.succ = t k.succ := Fin.insertNth_castSucc_apply_succ k.succ s t
  have hsum1 : ∑ i : Fin (n + 2),
      openWorldlineAction (sys.θ (α' i)) h γ (t' i.castSucc) (t' i.succ) =
      ∑ i : Fin (n + 1), openWorldlineAction (sys.θ (α i)) h γ (t i.castSucc) (t i.succ) := by
    rw [Fin.sum_univ_succAbove _ k.succ, Fin.sum_univ_succAbove _ k, Fin.sum_univ_succAbove _ k]
    have hrest : ∀ r : Fin n,
        openWorldlineAction (sys.θ (α' (k.succ.succAbove (k.succAbove r)))) h γ
          (t' (k.succ.succAbove (k.succAbove r)).castSucc)
          (t' (k.succ.succAbove (k.succAbove r)).succ) =
          openWorldlineAction (sys.θ (α (k.succAbove r))) h γ
            (t (k.succAbove r).castSucc) (t (k.succAbove r).succ) := fun r ↦ by
      dsimp only [α', t']
      rw [Fin.insertNth_apply_succAbove (α := fun _ ↦ ι), succAbove_castSucc_succ_eq,
        succAbove_succ_succ_eq k (k.succAbove r) (Fin.succAbove_ne k r),
        Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ),
        Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ)]
    have hk_adj : openWorldlineAction (sys.θ (α' (k.succ.succAbove k))) h γ
            (t' (k.succ.succAbove k).castSucc) (t' (k.succ.succAbove k).succ) +
          openWorldlineAction (sys.θ (α' k.succ)) h γ (t' k.succ.castSucc) (t' k.succ.succ) =
          openWorldlineAction (sys.θ (α k)) h γ (t k.castSucc) (t k.succ) := by
      rw [Fin.succAbove_succ_self, hka]
      dsimp only [α']; rw [Fin.insertNth_apply_same (α := fun _ ↦ ι), hkt0, hkt1, hkt2, hkt3]
      exact openWorldlineAction_add_adjacent (sys.θ (α k)) hγ hh hs1 hs2
    simp_rw [hrest]; linarith [hk_adj]
  have hsum2 : ∑ j : Fin (n + 1), sys.g (α' j.castSucc) (α' j.succ) (γ (t' j.succ.castSucc)) =
      sys.g (α k) (α k) (γ s) +
        ∑ r : Fin n, sys.g (α r.castSucc) (α r.succ) (γ (t r.succ.castSucc)) := by
    rw [Fin.sum_univ_succAbove _ k]
    have hrest : ∀ r : Fin n,
        sys.g (α' (k.succAbove r).castSucc) (α' (k.succAbove r).succ)
          (γ (t' (k.succAbove r).succ.castSucc)) =
          sys.g (α r.castSucc) (α r.succ) (γ (t r.succ.castSucc)) := fun r ↦ by
      have ha1 : α' (k.succAbove r).castSucc = α r.castSucc := by
        dsimp only [α']
        rcases eq_or_ne (r : ℕ) k with heq | hne
        · rw [show (k.succAbove r).castSucc = k.succ from by ext; simp [Fin.val_succAbove, heq],
            Fin.insertNth_apply_same, show r.castSucc = k from Fin.ext heq]
        · rw [show (k.succAbove r).castSucc = k.succ.succAbove r.castSucc from by
              ext; simp only [Fin.val_castSucc, Fin.val_succAbove, Fin.val_succ]
              split_ifs <;> omega,
            Fin.insertNth_apply_succAbove]
      have ha2 : α' (k.succAbove r).succ = α r.succ := by
        dsimp only [α']
        rw [show (k.succAbove r).succ = k.succ.succAbove r.succ from by
          ext; simp only [Fin.val_succ, Fin.val_succAbove]; split_ifs <;> omega,
          Fin.insertNth_apply_succAbove]
      have ht2 : t' (k.succAbove r).succ.castSucc = t r.succ.castSucc := by
        dsimp only [t']
        rw [show (k.succAbove r).succ.castSucc = k.succ.castSucc.succAbove r.succ.castSucc from by
          ext; simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_succAbove]; split_ifs <;> omega,
          Fin.insertNth_apply_succAbove]
      rw [ha1, ha2, ht2]
    simp_rw [hrest]; rw [hka]; dsimp only [α']
    rw [Fin.insertNth_apply_same (α := fun _ ↦ ι), hkt2]
  rw [wuYangPartitionAction_def, wuYangPartitionAction_def, hsum1, hsum2, ← hm]; ring

private lemma exists_interval_of_monotone {n : ℕ} {t : Fin (n + 2) → ℝ} (ht : Monotone t)
    {s : ℝ} (hs₀ : t 0 ≤ s) (hs₁ : s ≤ t (Fin.last (n + 1))) :
    ∃ k : Fin (n + 1), t k.castSucc ≤ s ∧ s ≤ t k.succ := by
  induction n with
  | zero => exact ⟨0, hs₀, hs₁⟩
  | succ n ih =>
    rcases le_or_gt s (t (Fin.last (n + 1)).castSucc) with h | h
    · obtain ⟨k, hk1, hk2⟩ := ih (fun _ _ hij ↦ ht (Fin.castSucc_le_castSucc_iff.mpr hij)) hs₀ h
      exact ⟨k.castSucc, hk1, (Fin.castSucc_succ k).symm ▸ hk2⟩
    · exact ⟨Fin.last (n + 1), h.le, hs₁⟩

private lemma list_ofFn_insertNth_perm {α : Type*} {n : ℕ} (i : Fin (n + 1)) (x : α)
    (f : Fin n → α) :
    (List.ofFn (Fin.insertNth (α := fun _ ↦ α) i x f)).Perm (x :: List.ofFn f) := by
  classical
  rw [List.perm_iff_count]; intro a
  rw [List.count_cons, List.count_ofFn, List.count_ofFn]
  simp only [Finset.card_filter, Fin.sum_univ_succAbove _ i, Fin.insertNth_apply_same,
    Fin.insertNth_apply_succAbove, beq_iff_eq, add_comm]

private lemma wuYangPartition_refine_by_list {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {σ : TauCeti.SmoothTwoForm I M} {ι : Type*}
    (sys : WuYangPatchSystem I σ ι) {h : M → ℝ} {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ) (hh : Continuous h) {T_I T_F : ℝ} :
    ∀ (l : List ℝ), (∀ s ∈ l, T_I ≤ s ∧ s ≤ T_F) →
    ∀ {n : ℕ} (α : Fin (n + 1) → ι) (t : Fin (n + 2) → ℝ),
      Monotone t → t 0 = T_I → t (Fin.last (n + 1)) = T_F →
      (∀ i : Fin (n + 1), γ '' uIcc (t i.castSucc) (t i.succ) ⊆ sys.U (α i)) →
      ∃ (n' : ℕ) (α' : Fin (n' + 1) → ι) (t' : Fin (n' + 2) → ℝ),
        Monotone t' ∧ t' 0 = T_I ∧ t' (Fin.last (n' + 1)) = T_F ∧
        α' 0 = α 0 ∧ α' (Fin.last n') = α (Fin.last n) ∧
        (∀ i : Fin (n' + 1), γ '' uIcc (t' i.castSucc) (t' i.succ) ⊆ sys.U (α' i)) ∧
        (List.ofFn t').Perm (l ++ List.ofFn t) ∧
        ∃ k : ℤ, wuYangPartitionAction sys h γ α' t' - wuYangPartitionAction sys h γ α t =
          (k : ℝ) * (2 * Real.pi) := by
  intro l hl; induction l with
  | nil =>
    intro n α t ht ht0 ht1 hcov
    exact ⟨n, α, t, ht, ht0, ht1, rfl, rfl, hcov, List.Perm.refl _, 0, by simp⟩
  | cons s l ih =>
    intro n α t ht ht0 ht1 hcov
    obtain ⟨hs₀, hs₁⟩ := hl s List.mem_cons_self
    obtain ⟨k, hk1, hk2⟩ := exists_interval_of_monotone ht (ht0 ▸ hs₀) (ht1 ▸ hs₁)
    let α₁ := Fin.insertNth (α := fun _ ↦ ι) k.succ (α k) α
    let t₁ := Fin.insertNth (α := fun _ ↦ ℝ) k.succ.castSucc s t
    have hs_left : γ '' uIcc (t k.castSucc) s ⊆ sys.U (α k) :=
      (image_mono (Set.uIcc_subset_uIcc left_mem_uIcc
        (Set.mem_uIcc.mpr (Or.inl ⟨hk1, hk2⟩)))).trans (hcov k)
    have hs_right : γ '' uIcc s (t k.succ) ⊆ sys.U (α k) :=
      (image_mono (Set.uIcc_subset_uIcc (Set.mem_uIcc.mpr (Or.inl ⟨hk1, hk2⟩))
        right_mem_uIcc)).trans (hcov k)
    have ht₁_mono : Monotone t₁ := by
      dsimp only [t₁]; rw [Fin.castSucc_succ]; exact Fin.insertNth_monotone ht k s hk1 hk2
    have ht₁0 : t₁ 0 = T_I := by
      dsimp only [t₁]; rw [Fin.insertNth_apply_zero_of_ne_zero (Fin.ne_of_val_ne (by simp)), ht0]
    have ht₁1 : t₁ (Fin.last (n + 2)) = T_F := by
      dsimp only [t₁]
      rw [Fin.insertNth_apply_last_of_ne_last (Fin.ne_of_val_ne (by simp; omega)), ht1]
    have hα₁0 : α₁ 0 = α 0 := Fin.insertNth_apply_zero_of_ne_zero (Fin.succ_ne_zero k) (α k) α
    have hα₁L : α₁ (Fin.last (n + 1)) = α (Fin.last n) := by
      rcases eq_or_ne k (Fin.last n) with hkl | hne
      · dsimp only [α₁]; rw [hkl, Fin.succ_last, Fin.insertNth_apply_same]
      · have hk : (k : ℕ) ≠ n := fun h ↦ hne (Fin.ext h)
        exact Fin.insertNth_apply_last_of_ne_last
          (Fin.ne_of_val_ne (by simp only [Fin.val_succ, Fin.val_last]; omega)) (α k) α
    have hcov₁ : ∀ i : Fin (n + 2), γ '' uIcc (t₁ i.castSucc) (t₁ i.succ) ⊆ sys.U (α₁ i) := by
      intro i
      rcases eq_or_ne i k.succ with hik | hi
      · dsimp only [α₁, t₁]
        rw [hik, Fin.insertNth_apply_same (α := fun _ ↦ ι),
          Fin.insertNth_apply_same (α := fun _ ↦ ℝ),
          ← Fin.succAbove_of_le_castSucc k.succ.castSucc k.succ le_rfl,
          Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ)]
        exact hs_right
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
        rcases eq_or_ne j k with hjk | hjk
        · rw [hjk, Fin.succAbove_succ_self]
          have htL : t₁ k.castSucc.castSucc = t k.castSucc := by
            dsimp only [t₁]
            conv_lhs => rw [← Fin.succAbove_succ_self k, succAbove_castSucc_succ_eq]
            exact Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ) _ _ _ _
          rw [htL]; dsimp only [α₁, t₁]
          rw [Fin.insertNth_succ_apply_castSucc, Fin.succ_castSucc,
            Fin.insertNth_apply_same (α := fun _ ↦ ℝ)]
          exact hs_left
        · dsimp only [α₁, t₁]
          rw [Fin.insertNth_apply_succAbove (α := fun _ ↦ ι), succAbove_castSucc_succ_eq,
            succAbove_succ_succ_eq k j hjk, Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ),
            Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ)]
          exact hcov j
    obtain ⟨m₁, hm₁⟩ := wuYangPartitionAction_insert_patch sys α t k s hγ hh hs_left hs_right
    obtain ⟨n', α', t', ht', ht'0, ht'1, hα'0, hα'1, hcov', hperm', m₂, hm₂⟩ :=
      ih (fun x hx ↦ hl x (List.mem_cons_of_mem s hx)) α₁ t₁ ht₁_mono ht₁0 ht₁1 hcov₁
    refine ⟨n', α', t', ht', ht'0, ht'1, hα'0.trans hα₁0, hα'1.trans hα₁L, hcov', ?_,
      m₁ + m₂, by push_cast; linarith⟩
    exact (hperm'.trans ((list_ofFn_insertNth_perm k.succ.castSucc s t).append_left l)).trans
      List.perm_middle

/-- **Full partition-independence of the Wu–Yang action modulo `2πℤ` (`alvarez1985topological`)**:
any two monotone patch partitions `(α, t)` and `(β, u)` of `γ` on `[T_I, T_F]` with matching
endpoint patches (`α 0 = β 0` and `α (Fin.last n) = β (Fin.last m)`) yield the same
`wuYangPartitionAction` modulo `2 * Real.pi * ℤ`. -/
theorem wuYangPartitionAction_mod_two_pi_invariant {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {σ : TauCeti.SmoothTwoForm I M} {ι : Type*}
    (sys : WuYangPatchSystem I σ ι) {h : M → ℝ} {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ) (hh : Continuous h) {T_I T_F : ℝ} {n m : ℕ}
    (α : Fin (n + 1) → ι) (t : Fin (n + 2) → ℝ)
    (β : Fin (m + 1) → ι) (u : Fin (m + 2) → ℝ)
    (ht_mono : Monotone t) (ht0 : t 0 = T_I) (ht_last : t (Fin.last (n + 1)) = T_F)
    (hu_mono : Monotone u) (hu0 : u 0 = T_I) (hu_last : u (Fin.last (m + 1)) = T_F)
    (h_end0 : α 0 = β 0) (h_end1 : α (Fin.last n) = β (Fin.last m))
    (hcov_t : ∀ i : Fin (n + 1), γ '' uIcc (t i.castSucc) (t i.succ) ⊆ sys.U (α i))
    (hcov_u : ∀ j : Fin (m + 1), γ '' uIcc (u j.castSucc) (u j.succ) ⊆ sys.U (β j)) :
    ∃ k : ℤ, wuYangPartitionAction sys h γ α t - wuYangPartitionAction sys h γ β u =
      (k : ℝ) * (2 * Real.pi) := by
  have hu_mem : ∀ s ∈ List.ofFn u, T_I ≤ s ∧ s ≤ T_F := fun s hs ↦ by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hs
    exact ⟨hu0 ▸ hu_mono (Fin.zero_le j), hu_last ▸ hu_mono (Fin.le_last j)⟩
  have ht_mem : ∀ s ∈ List.ofFn t, T_I ≤ s ∧ s ≤ T_F := fun s hs ↦ by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hs
    exact ⟨ht0 ▸ ht_mono (Fin.zero_le i), ht_last ▸ ht_mono (Fin.le_last i)⟩
  obtain ⟨n', α', t', ht'_mono, _, _, hα'0, hα'1, hcov', hperm1, k₁, hk₁⟩ :=
    wuYangPartition_refine_by_list sys hγ hh (List.ofFn u) hu_mem α t ht_mono ht0 ht_last hcov_t
  obtain ⟨m', β', u', hu'_mono, _, _, hβ'0, hβ'1, hcov'', hperm2, k₂, hk₂⟩ :=
    wuYangPartition_refine_by_list sys hγ hh (List.ofFn t) ht_mem β u hu_mono hu0 hu_last hcov_u
  have hperm := (hperm1.trans List.perm_append_comm).trans hperm2.symm
  have hlen : n' = m' := by simpa using hperm.length_eq
  subst hlen
  have htu : t' = u' := List.ofFn_inj.mp <| List.Perm.eq_of_pairwise
    (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2)
    (List.pairwise_ofFn.mpr fun _ _ h ↦ ht'_mono h.le)
    (List.pairwise_ofFn.mpr fun _ _ h ↦ hu'_mono h.le) hperm
  subst htu
  obtain ⟨k₃, hk₃⟩ := wuYangPartitionAction_congr_patches sys α' β' t' hγ hh
    (hα'0.trans (h_end0.trans hβ'0.symm)) (hα'1.trans (h_end1.trans hβ'1.symm)) hcov' hcov''
  refine ⟨-k₁ - k₃ + k₂, by push_cast; linarith⟩

private def cotangentProjFn :
    C^∞⟮𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ), TauCeti.CotangentBundle 𝓘(ℝ) ℝ; ℝ⟯ :=
  ⟨fun z ↦ z.proj, contMDiff_proj (n := ∞) _⟩

private lemma continuous_cotangentProj :
    Continuous (fun z : TauCeti.CotangentBundle 𝓘(ℝ) ℝ ↦ z.proj) :=
  (show ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) 𝓘(ℝ) ∞
      (fun z : TauCeti.CotangentBundle 𝓘(ℝ) ℝ ↦ z.proj) from
    contMDiff_proj (n := ∞) _).continuous

private def cotangentOpen : Fin 2 → Opens (TauCeti.CotangentBundle 𝓘(ℝ) ℝ)
  | 0 => ⟨{z | z.proj < 1}, isOpen_lt continuous_cotangentProj continuous_const⟩
  | 1 => ⟨{z | -1 < z.proj}, isOpen_lt continuous_const continuous_cotangentProj⟩

private def cotangentBaseTheta :
    TauCeti.SmoothForm (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) (TauCeti.CotangentBundle 𝓘(ℝ) ℝ) ℝ 1 :=
  -(TauCeti.CotangentBundle.liouvilleForm 𝓘(ℝ) ℝ)

private def cotangentDProj :
    TauCeti.SmoothForm (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) (TauCeti.CotangentBundle 𝓘(ℝ) ℝ) ℝ 1 :=
  TauCeti.mextDerivₗ (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) 0
    (TauCeti.SmoothForm.ofFunction cotangentProjFn)

private def cotangentTheta :
    ∀ α : Fin 2, TauCeti.SmoothForm (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) (cotangentOpen α) ℝ 1
  | 0 => TauCeti.SmoothForm.mpullback Subtype.val contMDiff_subtype_val cotangentBaseTheta
  | 1 => TauCeti.SmoothForm.mpullback Subtype.val contMDiff_subtype_val
      (cotangentBaseTheta + cotangentDProj)

private def cotangentG (α β : Fin 2) (z : TauCeti.CotangentBundle 𝓘(ℝ) ℝ) : ℝ :=
  if α = 0 ∧ β = 1 then z.proj else if α = 1 ∧ β = 0 then -z.proj else 0

private lemma mextDerivₗ_mpullback_of_mextDeriv_eq {E H M F' G' N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] [TopologicalSpace G'] {J : ModelWithCorners ℝ F' G'}
    [TopologicalSpace N] [ChartedSpace G' N] [IsManifold J ∞ N]
    {f : N → M} (hf : ContMDiff J I ∞ f) {θ : TauCeti.SmoothForm I M ℝ 1}
    {σ : TauCeti.SmoothForm I M ℝ 2}
    (hθ : ∀ y, TauCeti.mextDeriv θ.1 y = σ.1 y) :
    TauCeti.mextDerivₗ J 1 (TauCeti.SmoothForm.mpullback f hf θ) =
      TauCeti.SmoothForm.mpullback f hf σ := by
  rw [TauCeti.SmoothForm.mextDerivₗ_mpullback]
  apply TauCeti.SmoothBundleForm.ext
  intro x v
  rw [TauCeti.SmoothForm.coe_mpullback, TauCeti.SmoothForm.coe_mpullback,
    TauCeti.mpullback_apply, TauCeti.mpullback_apply, TauCeti.mextDerivₗ_apply, hθ (f x)]

private lemma mpullback_inclusion_mpullback_subtype_val_apply {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {U V : Opens M} (hUV : U ≤ V) (η : TauCeti.SmoothForm I M ℝ 1) (x : U) :
    (TauCeti.SmoothForm.mpullback (Opens.inclusion hUV) (contMDiff_inclusion hUV)
      (TauCeti.SmoothForm.mpullback (Subtype.val : V → M) contMDiff_subtype_val η)).1 x =
      (TauCeti.SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtype_val η).1 x := by
  rw [TauCeti.SmoothForm.coe_mpullback, TauCeti.SmoothForm.coe_mpullback,
    TauCeti.SmoothForm.coe_mpullback, ← TauCeti.mpullback_comp_at
      ((contMDiff_inclusion (n := ∞) hUV x).mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := ∞) _).mdifferentiableAt (by simp))]
  rfl

private lemma mpullback_inclusion_mpullback_subtype_val_add {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {U V : Opens M} (hUV : U ≤ V) (η₁ η₂ : TauCeti.SmoothForm I M ℝ 1) (x : U) :
    (TauCeti.SmoothForm.mpullback (Opens.inclusion hUV) (contMDiff_inclusion hUV)
      (TauCeti.SmoothForm.mpullback (Subtype.val : V → M) contMDiff_subtype_val (η₁ + η₂))).1 x =
      (TauCeti.SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtype_val η₁).1 x +
        (TauCeti.SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtype_val η₂).1 x := by
  rw [map_add, map_add, Submodule.coe_add, Pi.add_apply,
    mpullback_inclusion_mpullback_subtype_val_apply,
    mpullback_inclusion_mpullback_subtype_val_apply]

private lemma mextDeriv_ofFunction_congr {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] {f₁ f₂ : M → ℝ} (h : f₁ = f₂) (x : M) :
    TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction I f₁) x =
      TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction I f₂) x := by
  subst h; rfl

private lemma gauge_sub_eq_of_pullback_add {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (U₀ U₁ : Opens M) (θ₀ θ₁ : TauCeti.SmoothForm I M ℝ 1) (f g₀₁ g₁₀ : M → ℝ)
    (hθ₁ : ∀ W : Opens M, ∀ x : W,
      (TauCeti.SmoothForm.mpullback (Subtype.val : W → M) contMDiff_subtype_val θ₁).1 x =
        TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction I fun y : W ↦ f y.1) x)
    (hg₀₁ : ∀ y, g₀₁ y = f y) (hg₁₀ : ∀ y, g₁₀ y = (-1 : ℝ) • f y) :
    (∀ x : ↥(U₀ ⊓ U₁),
      (TauCeti.SmoothForm.mpullback (Opens.inclusion inf_le_right)
        (contMDiff_inclusion inf_le_right)
        (TauCeti.SmoothForm.mpullback Subtype.val contMDiff_subtype_val (θ₀ + θ₁))).1 x -
        (TauCeti.SmoothForm.mpullback (Opens.inclusion inf_le_left)
          (contMDiff_inclusion inf_le_left)
          (TauCeti.SmoothForm.mpullback Subtype.val contMDiff_subtype_val θ₀)).1 x =
        TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction I fun y : ↥(U₀ ⊓ U₁) ↦ g₀₁ y.1) x) ∧
    (∀ x : ↥(U₁ ⊓ U₀),
      (TauCeti.SmoothForm.mpullback (Opens.inclusion inf_le_right)
        (contMDiff_inclusion inf_le_right)
        (TauCeti.SmoothForm.mpullback Subtype.val contMDiff_subtype_val θ₀)).1 x -
        (TauCeti.SmoothForm.mpullback (Opens.inclusion inf_le_left)
          (contMDiff_inclusion inf_le_left)
          (TauCeti.SmoothForm.mpullback Subtype.val contMDiff_subtype_val (θ₀ + θ₁))).1 x =
        TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction I fun y : ↥(U₁ ⊓ U₀) ↦ g₁₀ y.1) x) := by
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [mpullback_inclusion_mpullback_subtype_val_add,
      mpullback_inclusion_mpullback_subtype_val_apply, add_sub_cancel_left, hθ₁]
    exact mextDeriv_ofFunction_congr (I := I)
      (funext fun y : ↥(U₀ ⊓ U₁) ↦ (hg₀₁ y.1).symm) x
  · rw [mpullback_inclusion_mpullback_subtype_val_apply,
      mpullback_inclusion_mpullback_subtype_val_add, sub_add_cancel_left]
    rw [mextDeriv_ofFunction_congr (I := I) (show (fun y : ↥(U₁ ⊓ U₀) ↦ g₁₀ y.1) =
        (-1 : ℝ) • fun y : ↥(U₁ ⊓ U₀) ↦ f y.1 from funext fun y ↦ hg₁₀ y.1) x,
      TauCeti.RoughForm.ofFunction_smul, TauCeti.mextDeriv_smul, Pi.smul_apply, neg_one_smul, hθ₁]

private lemma cotangentBaseTheta_d_eq (z : TauCeti.CotangentBundle 𝓘(ℝ) ℝ) :
    TauCeti.mextDeriv cotangentBaseTheta.1 z =
      (TauCeti.CotangentBundle.symplecticForm 𝓘(ℝ) ℝ).1 z := by
  have h := congrArg (fun η ↦ η.1 z)
    (TauCeti.CotangentBundle.symplecticForm_eq_neg_mextDerivₗ (I := 𝓘(ℝ)) (M := ℝ))
  rw [NegMemClass.coe_neg, Pi.neg_apply, TauCeti.mextDerivₗ_apply] at h
  rw [cotangentBaseTheta, NegMemClass.coe_neg, TauCeti.mextDeriv_neg, Pi.neg_apply, ← h]

private lemma cotangentDProj_d_eq (z : TauCeti.CotangentBundle 𝓘(ℝ) ℝ) :
    TauCeti.mextDeriv cotangentDProj.1 z = 0 := by
  have h := congrArg (fun η ↦ η.1 z) (LinearMap.congr_fun
    (TauCeti.mextDerivₗ_comp_mextDerivₗ (I := 𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ))
      (M := TauCeti.CotangentBundle 𝓘(ℝ) ℝ) (F := ℝ) 0)
    (TauCeti.SmoothForm.ofFunction cotangentProjFn))
  rw [LinearMap.comp_apply, TauCeti.mextDerivₗ_apply] at h
  exact h

private lemma cotangentTheta_d_eq :
    ∀ α : Fin 2,
      TauCeti.mextDerivₗ (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) 1 (cotangentTheta α) =
        TauCeti.SmoothForm.mpullback (Subtype.val : cotangentOpen α → _) contMDiff_subtype_val
          (TauCeti.CotangentBundle.symplecticForm 𝓘(ℝ) ℝ)
  | 0 => mextDerivₗ_mpullback_of_mextDeriv_eq contMDiff_subtype_val cotangentBaseTheta_d_eq
  | 1 => mextDerivₗ_mpullback_of_mextDeriv_eq contMDiff_subtype_val fun z ↦ by
      have hlin := congrArg (fun η ↦ η.1 z) (map_add
        (TauCeti.mextDerivₗ (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) 1) cotangentBaseTheta cotangentDProj)
      simp only [TauCeti.mextDerivₗ_apply, Submodule.coe_add, Pi.add_apply] at hlin
      change TauCeti.mextDeriv (cotangentBaseTheta + cotangentDProj).1 z = _
      rw [Submodule.coe_add, hlin, cotangentBaseTheta_d_eq z, cotangentDProj_d_eq z, add_zero]

private lemma cotangentDProj_pullback (W : Opens (TauCeti.CotangentBundle 𝓘(ℝ) ℝ)) (x : W) :
    (TauCeti.SmoothForm.mpullback
      (Subtype.val : W → _) contMDiff_subtype_val cotangentDProj).1 x =
      TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ))
        fun y : W ↦ y.1.proj) x := by
  rw [TauCeti.SmoothForm.coe_mpullback]
  change TauCeti.mpullback _ _ Subtype.val
    ((TauCeti.mextDerivₗ _ 0 (TauCeti.SmoothForm.ofFunction cotangentProjFn)).1) x = _
  rw [TauCeti.mextDerivₗ_apply, TauCeti.SmoothForm.coe_ofFunction,
    TauCeti.mpullback_mextDeriv_ofFunction
      ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp))
      (cotangentProjFn.contMDiff.mdifferentiable (by simp))]
  rfl

private lemma cotangent_gauge_diag (U : Opens (TauCeti.CotangentBundle 𝓘(ℝ) ℝ))
    (θ : TauCeti.SmoothForm (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) U ℝ 1)
    (g : TauCeti.CotangentBundle 𝓘(ℝ) ℝ → ℝ) (hg : ∀ y, g y = 0) (x : ↥(U ⊓ U)) :
    (TauCeti.SmoothForm.mpullback (Opens.inclusion inf_le_right)
      (contMDiff_inclusion inf_le_right) θ).1 x -
      (TauCeti.SmoothForm.mpullback (Opens.inclusion inf_le_left)
        (contMDiff_inclusion inf_le_left) θ).1 x =
      TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ))
        fun y : ↥(U ⊓ U) ↦ g y.1) x := by
  rw [sub_self, mextDeriv_ofFunction_congr (show (fun y : ↥(U ⊓ U) ↦ g y.1) = 0
    from funext fun y ↦ hg y.1) x, TauCeti.mextDeriv_ofFunction_zero]; rfl

private lemma cotangent_gauge_eq :
    ∀ (α β : Fin 2) (x : ↥(cotangentOpen α ⊓ cotangentOpen β)),
      (TauCeti.SmoothForm.mpullback (Opens.inclusion inf_le_right)
        (contMDiff_inclusion inf_le_right) (cotangentTheta β)).1 x -
        (TauCeti.SmoothForm.mpullback (Opens.inclusion inf_le_left)
          (contMDiff_inclusion inf_le_left) (cotangentTheta α)).1 x =
        TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ))
          fun y : ↥(cotangentOpen α ⊓ cotangentOpen β) ↦ cotangentG α β y.1) x
  | 0, 0, x => cotangent_gauge_diag _ _ _ (fun _ ↦ by simp [cotangentG]) x
  | 0, 1, x =>
    (gauge_sub_eq_of_pullback_add _ _ cotangentBaseTheta cotangentDProj (fun y ↦ y.proj)
      (cotangentG 0 1) (cotangentG 1 0) cotangentDProj_pullback
      (fun _ ↦ by simp [cotangentG]) (fun _ ↦ by simp [cotangentG])).1 x
  | 1, 0, x =>
    (gauge_sub_eq_of_pullback_add _ _ cotangentBaseTheta cotangentDProj (fun y ↦ y.proj)
      (cotangentG 0 1) (cotangentG 1 0) cotangentDProj_pullback
      (fun _ ↦ by simp [cotangentG]) (fun _ ↦ by simp [cotangentG])).2 x
  | 1, 1, x => cotangent_gauge_diag _ _ _ (fun _ ↦ by simp [cotangentG]) x

private lemma cotangentG_smooth :
    ∀ α β : Fin 2, ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) 𝓘(ℝ) ∞
      (fun y : ↥(cotangentOpen α ⊓ cotangentOpen β) ↦ cotangentG α β y.1)
  | 0, 0 => by
    rw [show (fun y : ↥(cotangentOpen 0 ⊓ cotangentOpen 0) ↦ cotangentG 0 0 y.1) = fun _ ↦ 0
      from funext fun _ ↦ by simp [cotangentG]]; exact contMDiff_const
  | 0, 1 => by
    rw [show (fun y : ↥(cotangentOpen 0 ⊓ cotangentOpen 1) ↦ cotangentG 0 1 y.1) =
      fun y ↦ y.1.proj from funext fun _ ↦ by simp [cotangentG]]
    exact (contMDiff_proj (n := ∞) _).comp contMDiff_subtype_val
  | 1, 0 => by
    rw [show (fun y : ↥(cotangentOpen 1 ⊓ cotangentOpen 0) ↦ cotangentG 1 0 y.1) =
      fun y ↦ -y.1.proj from funext fun _ ↦ by simp [cotangentG]]
    exact ((contMDiff_proj (n := ∞) _).comp contMDiff_subtype_val).neg
  | 1, 1 => by
    rw [show (fun y : ↥(cotangentOpen 1 ⊓ cotangentOpen 1) ↦ cotangentG 1 1 y.1) = fun _ ↦ 0
      from funext fun _ ↦ by simp [cotangentG]]; exact contMDiff_const

/-- **Genuine two-patch `WuYangPatchSystem` on `(T^* ℝ, ω)`**: covers `CotangentBundle 𝓘(ℝ) ℝ`
by `{z | z.proj < 1}` and `{z | -1 < z.proj}`, with potentials `-θ_Liouville` and
`-θ_Liouville + d(proj)` related on the overlap `(-1, 1) × ℝ` by the non-constant transition
function `g_{01}(x, p) = x`. -/
def wuYangCotangentSystem :
    WuYangPatchSystem (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ))
      (TauCeti.CotangentBundle.symplecticForm 𝓘(ℝ) ℝ) (Fin 2) where
  U := cotangentOpen
  covers z := by
    rcases lt_or_ge z.proj 1 with h | h
    · exact ⟨0, by dsimp only [cotangentOpen]; exact h⟩
    · exact ⟨1, by dsimp only [cotangentOpen]; change -1 < z.proj; linarith⟩
  θ := cotangentTheta
  d_θ_eq := cotangentTheta_d_eq
  g := cotangentG
  g_smooth := cotangentG_smooth
  gauge_eq := cotangent_gauge_eq
  cocycle α β γ x _ := by
    fin_cases α <;> fin_cases β <;> fin_cases γ <;> refine ⟨0, ?_⟩ <;> simp [cotangentG]

end Papers.arxiv_2301_04143
