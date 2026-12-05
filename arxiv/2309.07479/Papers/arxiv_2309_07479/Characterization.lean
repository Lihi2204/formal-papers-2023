module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Younjin Kim, Jihye Kwon, Hyang-Sook Lee,
   "On Ideal Secret-Sharing Schemes for $k$-homogeneous access structures", arXiv:2309.07479,
   https://arxiv.org/abs/2309.07479. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2309_07479/README.md.
-/

public import Papers.arxiv_2309_07479.AccessStructures
public import Papers.arxiv_2309_07479.ReducedAccessStructures
public import Papers.arxiv_2309_07479.SecretSharing
public import Papers.arxiv_2309_07479.ThresholdK3

/-!
# Characterization of Ideal $k$-Homogeneous Access Structures (Theorem 1.1)

Formalizes the sound characterization results and Lemma 4.2 of Younjin Kim, Jihye Kwon, and
Hyang-Sook Lee, *On Ideal Secret-Sharing Schemes for $k$-homogeneous access structures*
(`arXiv:2309.07479v1`):

* `threshold_of_omegaSet_le_two`: For $1 \le k \le 2$, any connected $k$-homogeneous access
  structure $\Gamma'$ with $1, k \notin \Omega(k+1, \Gamma')$ and
  $k+1 \in \Omega(k+1, \Gamma')$ is $(k, n)$-threshold.
* `theorem_1_1_cycle_all_k`: For every $1 \le k$, the implications `(1) → (2) → (3)`, `(4) → (1)`,
  `(4) → (2)`, and `(4) → (3)` of Theorem 1.1 hold unconditionally.
* `theorem_1_1`: Full four-way equivalence `(1) ↔ (2) ↔ (3) ↔ (4)` of Theorem 1.1 for
  $1 \le k \le 3$ with literal hypotheses
  $1, k \notin \Omega(k+1, \Gamma)$ and $k+1 \in \Omega(k+1, \Gamma)$ (`main.tex:167`), while
  `counterexample_theorem_1_1_k4` and `not_theorem_1_1_of_omegaSet` in `CounterexamplesK4.lean`
  refute `(3) → (4)` for $k \ge 4$.
* `theorem_1_1_of_reduced_omegaSet`: Variant of Theorem 1.1 for $2 \le k \le 3$ stated directly in
  terms of $\Omega(k+1, \Gamma_\sim)$ (`main.tex:977`).
* `lemma_4_2`: Literal Lemma 4.2 for all $1 \le k$ (without the proof's
  invalid `1 ≤ i, j ≤ s` restriction, which fails at $s = k = 2$).
* `lemma_4_5`: Lemma 4.5 for $2 \le k \le 3$ (refuted for $k \ge 4$ in
  `CounterexamplesK4.lean`).

Lemmas 4.1, 4.3, and 4.4 (`lemma_4_3_k_eq_three`, `lemma_4_4_k_eq_three`, `lemma_4_1`, `lemma_4_3`,
`lemma_4_4`) live in `Section4LemmasK3.lean`, `Section4Lemma43.lean`, and `Section4Lemma44.lean`.
-/

public section

open Finset SecretSharing

namespace Papers.arxiv_2309_07479

section ThresholdCharacterization

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- Case `k = 1` of the threshold characterization: a connected `1`-homogeneous access structure
authorizes every nonempty subset. -/
private theorem threshold_of_k_eq_one {Γ' : AccessStructure Q}
    (hHom : IsKHomogeneous 1 Γ') (hConn : ∀ q : Q, Γ'.IsEssential q) :
    Γ' = AccessStructure.threshold Q 1 := by
  rw [eq_threshold_iff]
  intro A
  constructor
  · intro hA
    exact card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr fun h0 ↦
      hHom.empty_notMem le_rfl (h0 ▸ hA))
  · intro hA1
    obtain ⟨q, hqA⟩ := card_pos.mp hA1
    obtain ⟨M, hM, hqM⟩ := (isEssential_iff_exists_minimalAuthorized Γ' q).mp (hConn q)
    obtain ⟨x, hx⟩ := card_eq_one.mp (hHom M hM)
    have hqx : q = x := mem_singleton.mp (hx ▸ hqM)
    subst hqx
    exact Γ'.mono (hx ▸ singleton_subset_iff.mpr hqA) (((Γ'.mem_minimalAuthorized M).mp hM).1)

/-- Case `k = 2` of the threshold characterization: a connected `2`-homogeneous access structure
with $1, 2 \notin \Omega(3, \Gamma')$ and $3 \in \Omega(3, \Gamma')$ is $(2, n)$-threshold. -/
private theorem threshold_of_k_eq_two {Γ' : AccessStructure Q}
    (hHom : IsKHomogeneous 2 Γ') (hConn : ∀ q : Q, Γ'.IsEssential q)
    (h1 : 1 ∉ omegaSet 3 Γ') (h2 : 2 ∉ omegaSet 3 Γ') (h3 : 3 ∈ omegaSet 3 Γ') :
    Γ' = AccessStructure.threshold Q 2 := by
  classical
  obtain ⟨T₀, hT₀3, _⟩ := mem_omegaSet_iff.mp h3
  obtain ⟨u₀, _⟩ := card_pos.mp (by omega : 0 < T₀.card)
  let C : Finset Q := univ.filter fun q : Q ↦ q = u₀ ∨ ({u₀, q} : Finset Q) ∈ Γ'
  have hu₀C : u₀ ∈ C := mem_filter.mpr ⟨mem_univ u₀, Or.inl rfl⟩
  have hC_pair : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → ({x, y} : Finset Q) ∈ Γ' := by
    intro x hx y hy hxy
    rcases (mem_filter.mp hx).2 with rfl | hux
    · exact (mem_filter.mp hy).2.resolve_left hxy.symm
    · rcases (mem_filter.mp hy).2 with rfl | huy
      · rwa [pair_comm]
      · have hxu₀ : x ≠ u₀ := fun h ↦ by
          subst h
          simp only [pair_eq_singleton] at hux
          exact hHom.card_lt_notMem (by simp) hux
        have hyu₀ : y ≠ u₀ := fun h ↦ by
          subst h
          simp only [pair_eq_singleton] at huy
          exact hHom.card_lt_notMem (by simp) huy
        let T : Finset Q := {u₀, x, y}
        have hT3 : T.card = 3 := by
          rw [card_insert_of_notMem (by simp [hxu₀.symm, hyu₀.symm]), card_pair hxy]
        have hw_ge2 : 2 ≤ wCount T Γ' := by
          have hsub : ({({u₀, x} : Finset Q), ({u₀, y} : Finset Q)} : Finset (Finset Q)) ⊆
              Γ'.minimalAuthorized.filter (· ⊆ T) := by
            intro E hE
            rcases mem_insert.mp hE with rfl | hE'
            · exact mem_filter.mpr ⟨(hHom.mem_minimalAuthorized_iff_of_card_eq
                (card_pair hxu₀.symm)).mpr hux, by intro z hz; simp [T] at hz ⊢; tauto⟩
            · rw [mem_singleton.mp hE']
              exact mem_filter.mpr ⟨(hHom.mem_minimalAuthorized_iff_of_card_eq
                (card_pair hyu₀.symm)).mpr huy, by intro z hz; simp [T] at hz ⊢; tauto⟩
          have hle := card_le_card hsub
          rw [card_pair (fun hEq ↦ by
            have hy_in : y ∈ ({u₀, x} : Finset Q) := hEq ▸ mem_insert_of_mem (mem_singleton_self y)
            simp [hyu₀, hxy.symm] at hy_in)] at hle
          exact hle
        have hw_le3 : wCount T Γ' ≤ 3 := hHom.wCount_le_succ hT3
        have hw_ne2 : wCount T Γ' ≠ 2 := fun hw ↦ h2 (mem_omegaSet_iff.mpr ⟨T, hT3, hw⟩)
        exact ((hHom.wCount_eq_succ_iff hT3).mp (by omega)) {x, y}
          (by intro z hz; simp [T] at hz ⊢; tauto) (card_pair hxy)
  have hC_univ : ∀ b : Q, b ∈ C := by
    intro b
    by_cases hbu₀ : b = u₀
    · exact hbu₀ ▸ hu₀C
    · obtain ⟨M, hM, hbM⟩ := (isEssential_iff_exists_minimalAuthorized Γ' b).mp (hConn b)
      obtain ⟨c, hbc, hMeq⟩ : ∃ c : Q, b ≠ c ∧ M = {b, c} := by
        obtain ⟨x, y, hxy, hMxy⟩ := card_eq_two.mp (hHom M hM)
        rw [hMxy] at hbM
        rcases mem_insert.mp hbM with rfl | hbM'
        · exact ⟨y, hxy, hMxy⟩
        · rw [mem_singleton.mp hbM']; exact ⟨x, hxy.symm, by rw [hMxy, pair_comm]⟩
      have hbc_q : ({b, c} : Finset Q) ∈ Γ' :=
        hMeq ▸ ((Γ'.mem_minimalAuthorized M).mp hM).1
      by_cases hcu₀ : c = u₀
      · subst hcu₀
        exact mem_filter.mpr ⟨mem_univ b, Or.inr (by rwa [pair_comm])⟩
      · let T : Finset Q := {u₀, b, c}
        have hT3 : T.card = 3 := by
          rw [card_insert_of_notMem (by simp [Ne.symm hbu₀, Ne.symm hcu₀]), card_pair hbc]
        obtain ⟨E₂, hE₂T, hE₂k, hE₂ne, hE₂q⟩ :=
          hHom.exists_other_mem_of_one_notMem_omegaSet h1 hT3
            (by intro z hz; simp [T] at hz ⊢; tauto) (card_pair hbc) hbc_q
        have hcC : c ∈ C := by
          have hcases : E₂ = {u₀, b} ∨ E₂ = {u₀, c} := by
            have hsub_u₀ : u₀ ∈ E₂ := by
              by_contra hu₀E₂
              have hsub_bc : E₂ ⊆ {b, c} := by
                intro z hz
                have hzT := hE₂T hz
                simp only [T, mem_insert, mem_singleton] at hzT ⊢
                rcases hzT with rfl | rfl | rfl
                · exact absurd hz hu₀E₂
                · exact Or.inl rfl
                · exact Or.inr rfl
              exact hE₂ne (eq_of_subset_of_card_le hsub_bc (by rw [card_pair hbc, hE₂k]))
            obtain ⟨z, hzE₂, hzu₀⟩ := exists_mem_ne (by omega : 1 < E₂.card) u₀
            have hE₂_eq : E₂ = {u₀, z} :=
              (eq_of_subset_of_card_le (insert_subset hsub_u₀ (singleton_subset_iff.mpr hzE₂))
                (by rw [card_pair hzu₀.symm, hE₂k])).symm
            have hzT := hE₂T hzE₂
            simp only [T, mem_insert, mem_singleton] at hzT
            rcases hzT with rfl | rfl | rfl
            · exact absurd rfl hzu₀
            · exact Or.inl hE₂_eq
            · exact Or.inr hE₂_eq
          rcases hcases with rfl | rfl
          · have hw_ge2 : 2 ≤ wCount T Γ' := by
              have hsub : ({({u₀, b} : Finset Q), ({b, c} : Finset Q)} : Finset (Finset Q)) ⊆
                  Γ'.minimalAuthorized.filter (· ⊆ T) := by
                intro E hE
                rcases mem_insert.mp hE with rfl | hE'
                · exact mem_filter.mpr ⟨(hHom.mem_minimalAuthorized_iff_of_card_eq
                    (card_pair (Ne.symm hbu₀))).mpr hE₂q, by intro z hz; simp [T] at hz ⊢; tauto⟩
                · rw [mem_singleton.mp hE']
                  exact mem_filter.mpr ⟨(hHom.mem_minimalAuthorized_iff_of_card_eq
                    (card_pair hbc)).mpr hbc_q, by intro z hz; simp [T] at hz ⊢; tauto⟩
              have hle := card_le_card hsub
              rw [card_pair (fun hEq ↦ by
                have hu_in : u₀ ∈ ({b, c} : Finset Q) := hEq ▸ mem_insert_self u₀ _
                simp only [mem_insert, mem_singleton] at hu_in
                rcases hu_in with rfl | rfl
                · exact hbu₀ rfl
                · exact hcu₀ rfl)] at hle
              exact hle
            have hw3 : wCount T Γ' = 3 := by
              have := hHom.wCount_le_succ hT3
              have : wCount T Γ' ≠ 2 := fun hw ↦ h2 (mem_omegaSet_iff.mpr ⟨T, hT3, hw⟩)
              omega
            exact mem_filter.mpr ⟨mem_univ c, Or.inr
              (((hHom.wCount_eq_succ_iff hT3).mp hw3) {u₀, c}
                (by intro z hz; simp [T] at hz ⊢; tauto) (card_pair (Ne.symm hcu₀)))⟩
          · exact mem_filter.mpr ⟨mem_univ c, Or.inr hE₂q⟩
        have hw_ge2 : 2 ≤ wCount T Γ' := by
          have huc_q : ({u₀, c} : Finset Q) ∈ Γ' :=
            (mem_filter.mp hcC).2.resolve_left hcu₀
          have hsub : ({({u₀, c} : Finset Q), ({b, c} : Finset Q)} : Finset (Finset Q)) ⊆
              Γ'.minimalAuthorized.filter (· ⊆ T) := by
            intro E hE
            rcases mem_insert.mp hE with rfl | hE'
            · exact mem_filter.mpr ⟨(hHom.mem_minimalAuthorized_iff_of_card_eq
                (card_pair (Ne.symm hcu₀))).mpr huc_q, by intro z hz; simp [T] at hz ⊢; tauto⟩
            · rw [mem_singleton.mp hE']
              exact mem_filter.mpr ⟨(hHom.mem_minimalAuthorized_iff_of_card_eq
                (card_pair hbc)).mpr hbc_q, by intro z hz; simp [T] at hz ⊢; tauto⟩
          have hle := card_le_card hsub
          rw [card_pair (fun hEq ↦ by
            have hu_in : u₀ ∈ ({b, c} : Finset Q) := hEq ▸ mem_insert_self u₀ _
            simp only [mem_insert, mem_singleton] at hu_in
            rcases hu_in with rfl | rfl
            · exact hbu₀ rfl
            · exact hcu₀ rfl)] at hle
          exact hle
        have hw3 : wCount T Γ' = 3 := by
          have := hHom.wCount_le_succ hT3
          have : wCount T Γ' ≠ 2 := fun hw ↦ h2 (mem_omegaSet_iff.mpr ⟨T, hT3, hw⟩)
          omega
        exact mem_filter.mpr ⟨mem_univ b, Or.inr
          (((hHom.wCount_eq_succ_iff hT3).mp hw3) {u₀, b}
            (by intro z hz; simp [T] at hz ⊢; tauto) (card_pair (Ne.symm hbu₀)))⟩
  rw [eq_threshold_iff]
  intro A
  constructor
  · intro hA
    by_contra hlt
    exact hHom.card_lt_notMem (by omega) hA
  · intro hA2
    obtain ⟨E, hEA, hE2⟩ := exists_subset_card_eq hA2
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hE2
    exact Γ'.mono hEA (hC_pair x (hC_univ x) y (hC_univ y) hxy)

/-- For `1 ≤ k ≤ 2`, any connected `k`-homogeneous access structure `Γ'` with
$1, k \notin \Omega(k+1, \Gamma')$ and $k+1 \in \Omega(k+1, \Gamma')$ is $(k, n)$-threshold. -/
theorem threshold_of_omegaSet_le_two {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2)
    {Γ' : AccessStructure Q} (hHom : IsKHomogeneous k Γ')
    (hConn : ∀ q : Q, Γ'.IsEssential q)
    (h1 : 1 ∉ omegaSet (k + 1) Γ') (hk_not : k ∉ omegaSet (k + 1) Γ')
    (hk1_mem : k + 1 ∈ omegaSet (k + 1) Γ') :
    Γ' = AccessStructure.threshold Q k := by
  interval_cases k
  · exact threshold_of_k_eq_one hHom hConn
  · exact threshold_of_k_eq_two hHom hConn h1 hk_not hk1_mem

end ThresholdCharacterization

section MainTheorem

variable {P : Type*} [Fintype P] [DecidableEq P] [Nonempty P]

/-- For every `1 ≤ k`, the implications `(1) → (2) → (3)`, `(4) → (1)`, `(4) → (2)`, and
`(4) → (3)` of Theorem 1.1 hold unconditionally. -/
theorem theorem_1_1_cycle_all_k {k : ℕ} (hk : 1 ≤ k) {Γ : AccessStructure P}
    (hHom : IsKHomogeneous k Γ) (hConn : ∀ p : P, Γ.IsEssential p) :
    (IsVectorSpaceAccessStructure Γ → IsIdeal Γ) ∧
    (IsIdeal Γ → ((k : ℝ) - 1) / (k : ℝ) < optimalInfoRate Γ) ∧
    (reducedAccessStructure Γ = AccessStructure.threshold _ k →
      IsVectorSpaceAccessStructure Γ) ∧
    (reducedAccessStructure Γ = AccessStructure.threshold _ k → IsIdeal Γ) ∧
    (reducedAccessStructure Γ = AccessStructure.threshold _ k →
      ((k : ℝ) - 1) / (k : ℝ) < optimalInfoRate Γ) := by
  classical
  let _ : Fintype (Quotient (participantSetoid Γ)) := Fintype.ofFinite _
  have h12 : IsVectorSpaceAccessStructure Γ → IsIdeal Γ :=
    IsVectorSpaceAccessStructure.isIdeal
  have h23 : IsIdeal Γ → ((k : ℝ) - 1) / (k : ℝ) < optimalInfoRate Γ := by
    intro hId
    rw [hId.optimalInfoRate_eq_one hConn]
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_lt_one hk_pos]
    linarith
  have h4_card : reducedAccessStructure Γ = AccessStructure.threshold _ k →
      k ≤ Fintype.card (Quotient (participantSetoid Γ)) := by
    intro hThresh
    have hConn_red := forall_isEssential_reducedAccessStructure hConn
    obtain ⟨q₀⟩ := Nonempty.map (Quotient.mk (participantSetoid Γ)) ‹Nonempty P›
    obtain ⟨M, hM, _⟩ := (isEssential_iff_exists_minimalAuthorized _ q₀).mp (hConn_red q₀)
    have hM_card : M.card = k := hHom.reducedAccessStructure M hM
    exact hM_card ▸ card_le_univ M
  have h41 : reducedAccessStructure Γ = AccessStructure.threshold _ k →
      IsVectorSpaceAccessStructure Γ := by
    intro hThresh
    rw [← isVectorSpaceAccessStructure_reduced_iff Γ, hThresh]
    exact threshold_isVectorSpaceAccessStructure hk _ (h4_card hThresh)
  exact ⟨h12, h23, h41, fun h ↦ h12 (h41 h), fun h ↦ h23 (h12 (h41 h))⟩

/-- **Theorem 1.1** (`main.tex` line 977 `Ω(k + 1, Γ_~)` formulation)
for `2 ≤ k ≤ 3`: let `Γ` be a connected `k`-homogeneous access structure on `P` (`2 ≤ k ≤ 3`)
such that `1, k ∉ Ω(k + 1, Γ_~)` and `k + 1 ∈ Ω(k + 1, Γ_~)`. Then `(1) ↔ (2) ↔ (3) ↔ (4)` hold.
(Notice `k = 1` is excluded in this `Γ_~` formulation because any connected `1`-homogeneous
access structure collapses to one equivalence class; use `theorem_1_1` for `1 ≤ k ≤ 3`.) -/
theorem theorem_1_1_of_reduced_omegaSet {k : ℕ} (hk2 : 2 ≤ k) (hk3 : k ≤ 3)
    {Γ : AccessStructure P} (hHom : IsKHomogeneous k Γ) (hConn : ∀ p : P, Γ.IsEssential p)
    [Fintype (Quotient (participantSetoid Γ))] [DecidableEq (Quotient (participantSetoid Γ))]
    (h1 : 1 ∉ omegaSet (k + 1) (reducedAccessStructure Γ))
    (hk_not : k ∉ omegaSet (k + 1) (reducedAccessStructure Γ))
    (hk1_mem : k + 1 ∈ omegaSet (k + 1) (reducedAccessStructure Γ)) :
    (IsVectorSpaceAccessStructure Γ ↔ IsIdeal Γ) ∧
    (IsIdeal Γ ↔ ((k : ℝ) - 1) / (k : ℝ) < optimalInfoRate Γ) ∧
    (((k : ℝ) - 1) / (k : ℝ) < optimalInfoRate Γ ↔
      reducedAccessStructure Γ = AccessStructure.threshold _ k) := by
  have hk1 : 1 ≤ k := by omega
  have ⟨h12, h23, h41, h42, h43⟩ := theorem_1_1_cycle_all_k hk1 hHom hConn
  have h34 : ((k : ℝ) - 1) / (k : ℝ) < optimalInfoRate Γ →
      reducedAccessStructure Γ = AccessStructure.threshold _ k := by
    intro hrate
    have hConn_red := forall_isEssential_reducedAccessStructure hConn
    have hHom_red := hHom.reducedAccessStructure
    interval_cases k
    · exact threshold_of_omegaSet_le_two (by decide) (by decide) hHom_red hConn_red
        h1 hk_not hk1_mem
    · have hrate_red : (2 : ℝ) / 3 < optimalInfoRate (reducedAccessStructure Γ) := by
        have hle := optimalInfoRate_le_reducedAccessStructure hConn
        norm_num at hrate
        linarith
      exact threshold_of_k_eq_three hHom_red hConn_red
        (isReducedAccessStructure_reducedAccessStructure Γ) h1 hk_not hk1_mem hrate_red
  exact ⟨⟨h12, fun hId ↦ h41 (h34 (h23 hId))⟩, ⟨h23, fun h3 ↦ h42 (h34 h3)⟩, ⟨h34, h43⟩⟩

/-- **Theorem 1.1** (`main.tex` lines 166–176) for `1 ≤ k ≤ 3`:
let `Γ` be a connected `k`-homogeneous access structure on `P` (`1 ≤ k ≤ 3`) such that
`1, k ∉ Ω(k + 1, Γ)` and `k + 1 ∈ Ω(k + 1, Γ)`. Then the following are equivalent:
1. `Γ` is a vector space access structure;
2. `Γ` is an ideal access structure;
3. `ρ*(Γ) > (k - 1) / k`;
4. the reduced access structure `Γ_~` is a `(k, n)`-threshold access structure.
(For `k ≥ 4`, `(3) → (4)` fails as shown by `counterexample_theorem_1_1_k4` and
`not_theorem_1_1_of_omegaSet` in `CounterexamplesK4.lean`.) -/
theorem theorem_1_1 {k : ℕ} (hk1 : 1 ≤ k) (hk3 : k ≤ 3) {Γ : AccessStructure P}
    (hHom : IsKHomogeneous k Γ) (hConn : ∀ p : P, Γ.IsEssential p)
    (h1 : 1 ∉ omegaSet (k + 1) Γ)
    (hk_not : k ∉ omegaSet (k + 1) Γ)
    (hk1_mem : k + 1 ∈ omegaSet (k + 1) Γ) :
    (IsVectorSpaceAccessStructure Γ ↔ IsIdeal Γ) ∧
    (IsIdeal Γ ↔ ((k : ℝ) - 1) / (k : ℝ) < optimalInfoRate Γ) ∧
    (((k : ℝ) - 1) / (k : ℝ) < optimalInfoRate Γ ↔
      reducedAccessStructure Γ = AccessStructure.threshold _ k) := by
  classical
  let _ : Fintype (Quotient (participantSetoid Γ)) := Fintype.ofFinite _
  by_cases hk_eq1 : k = 1
  · subst hk_eq1
    have ⟨h12, h23, h41, h42, h43⟩ := theorem_1_1_cycle_all_k le_rfl hHom hConn
    have h34 : (((1 : ℕ) : ℝ) - 1) / ((1 : ℕ) : ℝ) < optimalInfoRate Γ →
        reducedAccessStructure Γ = AccessStructure.threshold _ 1 := fun _ ↦
      threshold_of_k_eq_one hHom.reducedAccessStructure
        (forall_isEssential_reducedAccessStructure hConn)
    exact ⟨⟨h12, fun hId ↦ h41 (h34 (h23 hId))⟩, ⟨h23, fun h3 ↦ h42 (h34 h3)⟩, ⟨h34, h43⟩⟩
  · have hk2 : 2 ≤ k := by omega
    have hsub := omegaSet_reducedAccessStructure_subset (Γ := Γ) (k + 1)
    exact theorem_1_1_of_reduced_omegaSet hk2 hk3 hHom hConn
      (fun h ↦ h1 (hsub h)) (fun h ↦ hk_not (hsub h))
      (mem_omegaSet_reducedAccessStructure_of_mem hk2 hHom hk1_mem)

end MainTheorem

section Lemma42

variable {P : Type*} [Fintype P] [DecidableEq P]

/-- **Lemma 4.2** (`main.tex` lines 328–342) for all `1 ≤ k`:
if `Γ` is `k`-homogeneous with `k ∉ Ω(k + 1, Γ)`, then for any `k + 2` distinct participants
`u 0, ..., u k, v`, there exist distinct indices `i ≠ j : Fin (k + 1)` such that either
`w(range u, Γ) = k + 1` or `(range u \ {u i, u j}) ∪ {v} ∉ Γ`. (This holds unconditionally
without `(4.2)` or `ρ*(Γ) > (k - 1) / k`; the proof's stronger claim restricting `i, j` to
`{0, ..., s - 1}` is false for `s = k = 2`, as shown in `Counterexamples.lean`.) -/
theorem lemma_4_2 {k : ℕ} (hk : 1 ≤ k) {Γ : AccessStructure P}
    (hHom : IsKHomogeneous k Γ) (hk_not : k ∉ omegaSet (k + 1) Γ)
    {u : Fin (k + 1) → P} (hu : Function.Injective u) {v : P}
    (hv : ∀ r : Fin (k + 1), u r ≠ v) :
    ∃ i j : Fin (k + 1), i ≠ j ∧
      (wCount (univ.image u) Γ = k + 1 ∨
        insert v (((univ.erase j).erase i).image u) ∉ Γ) := by
  classical
  by_cases hw : wCount (univ.image u) Γ = k + 1
  · exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff], Or.inl hw⟩
  · have himg : (univ.image u).card = k + 1 := by
      rw [card_image_of_injective _ hu, card_fin]
    have hnot_all : ¬ ∀ E ⊆ univ.image u, E.card = k → E ∈ Γ := by
      rwa [← hHom.wCount_eq_succ_iff himg]
    push Not at hnot_all
    obtain ⟨E, hEu, hEk, hE_not⟩ := hnot_all
    have hvE : v ∉ E := fun hv_in ↦ by
      obtain ⟨r, _, hr⟩ := mem_image.mp (hEu hv_in)
      exact hv r hr
    let Q : Finset P := insert v E
    have hQ_card : Q.card = k + 1 := by rw [card_insert_of_notMem hvE, hEk]
    have hE_mem : E ∈ Q.powersetCard k := mem_powersetCard.mpr ⟨subset_insert v E, hEk⟩
    have hsub : Γ.minimalAuthorized.filter (· ⊆ Q) ⊆ (Q.powersetCard k).erase E := by
      intro M hM
      rcases mem_filter.mp hM with ⟨hMm, hMQ⟩
      refine mem_erase.mpr ⟨fun hEq ↦ hE_not (hEq ▸ ((Γ.mem_minimalAuthorized M).mp hMm).1),
        mem_powersetCard.mpr ⟨hMQ, hHom M hMm⟩⟩
    have hw_le : wCount Q Γ ≤ k := by
      rw [wCount_def]
      calc
        (Γ.minimalAuthorized.filter (· ⊆ Q)).card
          ≤ ((Q.powersetCard k).erase E).card := card_le_card hsub
        _ = (Q.powersetCard k).card - 1 := card_erase_of_mem hE_mem
        _ = k := by rw [card_powersetCard, hQ_card, Nat.choose_succ_self_right]; omega
    have hw_ne : wCount Q Γ ≠ k := fun hwq ↦ hk_not (mem_omegaSet_iff.mpr ⟨Q, hQ_card, hwq⟩)
    have hw_lt : (Γ.minimalAuthorized.filter (· ⊆ Q)).card <
        ((Q.powersetCard k).erase E).card := by
      rw [← wCount_def, card_erase_of_mem hE_mem, card_powersetCard, hQ_card,
        Nat.choose_succ_self_right]
      omega
    obtain ⟨E', hE'_er, hE'_not_filt⟩ := exists_mem_notMem_of_card_lt_card hw_lt
    have hE'_ne : E' ≠ E := (mem_erase.mp hE'_er).1
    rcases mem_powersetCard.mp (mem_erase.mp hE'_er).2 with ⟨hE'Q, hE'k⟩
    have hE'_not_qual : E' ∉ Γ := fun hq ↦ hE'_not_filt <|
      mem_filter.mpr ⟨(hHom.mem_minimalAuthorized_iff_of_card_eq hE'k).mpr hq, hE'Q⟩
    have hvE' : v ∈ E' := by
      by_contra hv_not
      have hsub_E : E' ⊆ E := fun x hx ↦ (mem_insert.mp (hE'Q hx)).resolve_left (fun hx_eq ↦
        hv_not (hx_eq ▸ hx))
      exact hE'_ne (eq_of_subset_of_card_le hsub_E (by omega))
    have hE'er_sub : E'.erase v ⊆ univ.image u := by
      intro x hx
      have hxv : x ≠ v := (mem_erase.mp hx).1
      have hxQ : x ∈ insert v E := hE'Q (mem_of_mem_erase hx)
      exact hEu ((mem_insert.mp hxQ).resolve_left hxv)
    let M : Finset (Fin (k + 1)) := univ.filter fun m ↦ u m ∈ E'.erase v
    have hM_img : M.image u = E'.erase v := by
      ext x
      simp only [M, mem_image, mem_filter, mem_univ, true_and]
      refine ⟨fun ⟨m, hm, hmx⟩ ↦ hmx ▸ hm, fun hx ↦ ?_⟩
      obtain ⟨m, _, hm⟩ := mem_image.mp (hE'er_sub hx)
      exact ⟨m, hm ▸ hx, hm⟩
    have hM_card : M.card = k - 1 := by
      rw [← card_image_of_injective M hu, hM_img, card_erase_of_mem hvE', hE'k]
    have hsdiff_card : (univ \ M).card = 2 := by
      rw [card_sdiff_of_subset (subset_univ M), card_univ, Fintype.card_fin, hM_card]
      omega
    obtain ⟨i, j, hij, hsdiff_eq⟩ := card_eq_two.mp hsdiff_card
    have hM_eq : M = (univ.erase j).erase i := by
      ext m
      have hm_iff : m ∈ M ↔ m ∉ ({i, j} : Finset (Fin (k + 1))) := by
        rw [← hsdiff_eq, mem_sdiff]
        simp only [mem_univ, true_and, not_not]
      rw [hm_iff, mem_erase, mem_erase]
      simp [mem_insert, mem_singleton, not_or]
    refine ⟨i, j, hij, Or.inr ?_⟩
    rw [← hM_eq, hM_img, insert_erase hvE']
    exact hE'_not_qual

end Lemma42

section NonVacuityExamples

private lemma fin_threshold_forall_isEssential_char {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∀ p : Fin n, (AccessStructure.threshold (Fin n) k).IsEssential p := by
  intro p
  rw [isEssential_iff_exists_minimalAuthorized]
  have hcard_er : k - 1 ≤ ((Finset.univ : Finset (Fin n)).erase p).card := by
    rw [card_erase_of_mem (mem_univ p), card_univ, Fintype.card_fin]
    omega
  obtain ⟨S, hSsub, hScard⟩ := exists_subset_card_eq hcard_er
  have hpS : p ∉ S := fun hp ↦ (mem_erase.mp (hSsub hp)).1 rfl
  refine ⟨insert p S, ?_, mem_insert_self p S⟩
  rw [minimalAuthorized_threshold, mem_powersetCard]
  exact ⟨subset_univ _, by rw [card_insert_of_notMem hpS, hScard]; omega⟩

private lemma fin_threshold_omegaSet_char {k n : ℕ} (hk1n : k + 1 ≤ n) :
    omegaSet (k + 1) (AccessStructure.threshold (Fin n) k) = {k + 1} := by
  have hHom := threshold_isKHomogeneous (P := Fin n) k
  ext r
  rw [mem_omegaSet_iff, mem_singleton]
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    exact (hHom.wCount_eq_succ_iff hQ).mpr fun E _ hEk ↦
      AccessStructure.mem_threshold.mpr (by omega)
  · rintro rfl
    obtain ⟨Q, _, hQ⟩ := exists_subset_card_eq (by simpa using hk1n :
      k + 1 ≤ (Finset.univ : Finset (Fin n)).card)
    refine ⟨Q, hQ, (hHom.wCount_eq_succ_iff hQ).mpr fun E _ hEk ↦
      AccessStructure.mem_threshold.mpr (by omega)⟩

private lemma fin_threshold_isReduced {k n : ℕ} (hk : 2 ≤ k) (hk1n : k + 1 ≤ n) :
    IsReducedAccessStructure (AccessStructure.threshold (Fin n) k) := by
  intro a b hab
  rcases hab with rfl | ⟨hne, h1, _⟩
  · rfl
  · have hcard : k - 2 ≤ (((Finset.univ : Finset (Fin n)).erase a).erase b).card := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hne.symm, mem_univ b⟩),
        card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin]
      omega
    obtain ⟨S, hSsub, hScard⟩ := exists_subset_card_eq hcard
    have haS : a ∉ S := fun h ↦ (mem_erase.mp (mem_of_mem_erase (hSsub h))).1 rfl
    have hbS : b ∉ S := fun h ↦ (mem_erase.mp (hSsub h)).1 rfl
    have hM : insert a (insert b S) ∈
        (AccessStructure.threshold (Fin n) k).minimalAuthorized := by
      rw [minimalAuthorized_threshold, mem_powersetCard]
      refine ⟨subset_univ _, ?_⟩
      rw [card_insert_of_notMem (by simp [hne, haS]), card_insert_of_notMem hbS, hScard]
      omega
    exact absurd ⟨mem_insert_self a _, mem_insert_of_mem (mem_insert_self b _)⟩ (h1 _ hM)

-- Non-vacuity check for `theorem_1_1` at `k = 1` on `Fin 2`.
example :
    let Γ := AccessStructure.threshold (Fin 2) 1
    IsKHomogeneous 1 Γ ∧ (∀ p : Fin 2, Γ.IsEssential p) ∧
      1 ∉ omegaSet 2 Γ ∧ 2 ∈ omegaSet 2 Γ ∧
      ((IsVectorSpaceAccessStructure Γ ↔ IsIdeal Γ) ∧
        (IsIdeal Γ ↔ ((1 : ℝ) - 1) / (1 : ℝ) < optimalInfoRate Γ) ∧
        (((1 : ℝ) - 1) / (1 : ℝ) < optimalInfoRate Γ ↔
          reducedAccessStructure Γ = AccessStructure.threshold _ 1)) := by
  let Γ := AccessStructure.threshold (Fin 2) 1
  have hHom : IsKHomogeneous 1 Γ := threshold_isKHomogeneous 1
  have hConn : ∀ p : Fin 2, Γ.IsEssential p :=
    fin_threshold_forall_isEssential_char (by decide) (by decide)
  have hOm : omegaSet 2 Γ = {2} := fin_threshold_omegaSet_char (by decide)
  have h1 : 1 ∉ omegaSet 2 Γ := by rw [hOm]; decide
  have h2 : 2 ∈ omegaSet 2 Γ := by rw [hOm]; decide
  have hres := theorem_1_1 (by decide) (by decide) hHom hConn h1 h1 h2
  rw [Nat.cast_one] at hres
  exact ⟨hHom, hConn, h1, h2, hres⟩

-- Non-vacuity check for `theorem_1_1` at `k = 2` on `Fin 4`.
example :
    let Γ := AccessStructure.threshold (Fin 4) 2
    IsKHomogeneous 2 Γ ∧ (∀ p : Fin 4, Γ.IsEssential p) ∧
      1 ∉ omegaSet 3 Γ ∧ 2 ∉ omegaSet 3 Γ ∧ 3 ∈ omegaSet 3 Γ ∧
      ((IsVectorSpaceAccessStructure Γ ↔ IsIdeal Γ) ∧
        (IsIdeal Γ ↔ ((2 : ℝ) - 1) / (2 : ℝ) < optimalInfoRate Γ) ∧
        (((2 : ℝ) - 1) / (2 : ℝ) < optimalInfoRate Γ ↔
          reducedAccessStructure Γ = AccessStructure.threshold _ 2)) := by
  let Γ := AccessStructure.threshold (Fin 4) 2
  have hHom : IsKHomogeneous 2 Γ := threshold_isKHomogeneous 2
  have hConn : ∀ p : Fin 4, Γ.IsEssential p :=
    fin_threshold_forall_isEssential_char (by decide) (by decide)
  have hOm : omegaSet 3 Γ = {3} := fin_threshold_omegaSet_char (by decide)
  have h1 : 1 ∉ omegaSet 3 Γ := by rw [hOm]; decide
  have h2 : 2 ∉ omegaSet 3 Γ := by rw [hOm]; decide
  have h3 : 3 ∈ omegaSet 3 Γ := by rw [hOm]; decide
  exact ⟨hHom, hConn, h1, h2, h3,
    theorem_1_1 (by decide) (by decide) hHom hConn h1 h2 h3⟩

-- Non-vacuity check for `theorem_1_1` and `theorem_1_1_of_reduced_omegaSet`
-- at `k = 3` on `Fin 5`.
example :
    let Γ := AccessStructure.threshold (Fin 5) 3
    ∃ (instF : Fintype (Quotient (participantSetoid Γ)))
      (instD : DecidableEq (Quotient (participantSetoid Γ))),
      IsKHomogeneous 3 Γ ∧ (∀ p : Fin 5, Γ.IsEssential p) ∧
        1 ∉ omegaSet 4 Γ ∧ 3 ∉ omegaSet 4 Γ ∧ 4 ∈ omegaSet 4 Γ ∧
        1 ∉ @omegaSet _ instF instD 4 (reducedAccessStructure Γ) ∧
        3 ∉ @omegaSet _ instF instD 4 (reducedAccessStructure Γ) ∧
        4 ∈ @omegaSet _ instF instD 4 (reducedAccessStructure Γ) ∧
        ((IsVectorSpaceAccessStructure Γ ↔ IsIdeal Γ) ∧
          (IsIdeal Γ ↔ ((3 : ℝ) - 1) / (3 : ℝ) < optimalInfoRate Γ) ∧
          (((3 : ℝ) - 1) / (3 : ℝ) < optimalInfoRate Γ ↔
            reducedAccessStructure Γ = AccessStructure.threshold _ 3)) := by
  classical
  let Γ := AccessStructure.threshold (Fin 5) 3
  let instF : Fintype (Quotient (participantSetoid Γ)) := Fintype.ofFinite _
  let instD : DecidableEq (Quotient (participantSetoid Γ)) := Classical.decEq _
  have hHom : IsKHomogeneous 3 Γ := threshold_isKHomogeneous 3
  have hConn : ∀ p : Fin 5, Γ.IsEssential p :=
    fin_threshold_forall_isEssential_char (by decide) (by decide)
  have hRed : IsReducedAccessStructure Γ := fin_threshold_isReduced (by decide) (by decide)
  have hOm : omegaSet 4 Γ = {4} := fin_threshold_omegaSet_char (by decide)
  have h1 : 1 ∉ omegaSet 4 Γ := by rw [hOm]; decide
  have h3 : 3 ∉ omegaSet 4 Γ := by rw [hOm]; decide
  have h4 : 4 ∈ omegaSet 4 Γ := by rw [hOm]; decide
  have hOmRed := @IsReducedAccessStructure.omegaSet_reducedAccessStructure
    (Fin 5) _ _ Γ hRed instF instD 4
  exact ⟨instF, instD, hHom, hConn, h1, h3, h4,
    by rw [hOmRed]; exact h1, by rw [hOmRed]; exact h3, by rw [hOmRed]; exact h4,
    @theorem_1_1_of_reduced_omegaSet (Fin 5) _ _ _ 3 (by decide) le_rfl Γ hHom hConn instF instD
      (by rw [hOmRed]; exact h1) (by rw [hOmRed]; exact h3) (by rw [hOmRed]; exact h4)⟩

end NonVacuityExamples

section Lemma45

open InformationTheory MeasureTheory ProbabilityTheory

variable {P : Type*} [Fintype P] [DecidableEq P]

private noncomputable def induceScheme {Γ : AccessStructure P}
    (scheme : SecretSharingScheme Γ) (S : Finset P) :
    SecretSharingScheme (induce Γ S) :=
  let choosePre (A : Finset ↥S) (q : A.image Subtype.val) : A :=
    ⟨(Finset.mem_image.mp q.2).choose, (Finset.mem_image.mp q.2).choose_spec.1⟩
  have hchoosePre : ∀ (A : Finset ↥S) (q : A.image Subtype.val),
      ((choosePre A q).1 : P) = q.1 :=
    fun A q ↦ (Finset.mem_image.mp q.2).choose_spec.2
  { Ω := scheme.Ω
    prob := scheme.prob
    Secret := scheme.Secret
    two_le_card_secret := scheme.two_le_card_secret
    secretRV := scheme.secretRV
    uniform_secret := scheme.uniform_secret
    Share := fun p ↦ scheme.Share p.1
    shareRV := fun p ↦ scheme.shareRV p.1
    correct := by
      intro A hA
      rw [mem_induce] at hA
      apply le_antisymm _ (condEntropyRVReal_nonneg _ _ _)
      rw [← scheme.correct (A.image Subtype.val) hA]
      let proj : (∀ p : A, scheme.Share p.1.1) →
          ∀ q : A.image Subtype.val, scheme.Share q.1 :=
        fun s q ↦ hchoosePre A q ▸ s (choosePre A q)
      have hrv_eq : ∀ {x y : P} (h : x = y) (ω : scheme.Ω),
          scheme.shareRV y ω = h ▸ scheme.shareRV x ω := by
        rintro x _ rfl _; rfl
      have hcomp : (fun ω (q : A.image Subtype.val) ↦ scheme.shareRV q.1 ω) =
          proj ∘ (fun ω (p : A) ↦ scheme.shareRV p.1.1 ω) := by
        ext ω q; exact hrv_eq (hchoosePre A q) ω
      rw [hcomp]
      exact condEntropyRVReal_le_comp_right (h := proj) AEMeasurable.of_discrete
        AEMeasurable.of_discrete Measurable.of_discrete
    secret_indep := by
      intro B hB
      rw [mem_induce] at hB
      apply le_antisymm (condEntropyRVReal_le_shannonEntropyRVReal
        AEMeasurable.of_discrete AEMeasurable.of_discrete)
      rw [← scheme.secret_indep (B.image Subtype.val) hB]
      let proj : (∀ q : B.image Subtype.val, scheme.Share q.1) →
          ∀ p : B, scheme.Share p.1.1 :=
        fun s p ↦ s ⟨p.1.1, mem_image_of_mem _ p.2⟩
      have hcomp : (fun ω (p : B) ↦ scheme.shareRV p.1.1 ω) =
          proj ∘ (fun ω (q : B.image Subtype.val) ↦ scheme.shareRV q.1 ω) := rfl
      rw [hcomp]
      exact condEntropyRVReal_le_comp_right (h := proj) AEMeasurable.of_discrete
        AEMeasurable.of_discrete Measurable.of_discrete }

private lemma infoRate_le_induceScheme {Γ : AccessStructure P} {S : Finset P}
    [Nonempty ↥S] (hConnS : ∀ p : ↥S, (induce Γ S).IsEssential p)
    (scheme : SecretSharingScheme Γ) :
    scheme.infoRate ≤ (induceScheme scheme S).infoRate := by
  classical
  have : Nonempty P := Nonempty.map Subtype.val ‹Nonempty ↥S›
  rw [SecretSharingScheme.infoRate_eq_entropy_div,
    SecretSharingScheme.infoRate_eq_entropy_div,
    SecretSharingScheme.shannonEntropyRVReal_secretRV,
    SecretSharingScheme.shannonEntropyRVReal_secretRV]
  dsimp only [induceScheme]
  have hsup_le : sup' univ univ_nonempty
        (fun p : ↥S ↦ Real.log (Fintype.card (scheme.Share p.1))) ≤
      sup' univ univ_nonempty
        (fun p : P ↦ Real.log (Fintype.card (scheme.Share p))) :=
    sup'_le _ _ fun p _ ↦
      le_sup' (fun q : P ↦ Real.log (Fintype.card (scheme.Share q))) (mem_univ p.1)
  obtain ⟨p₀⟩ := ‹Nonempty ↥S›
  obtain ⟨M₀, hM₀, hp₀⟩ := (isEssential_iff_exists_minimalAuthorized _ p₀).mp (hConnS p₀)
  have hM₀_mem : M₀.image Subtype.val ∈ Γ.minimalAuthorized :=
    mem_induce_minimalAuthorized.mp hM₀
  have hden_pos : 0 < sup' univ univ_nonempty
      (fun p : ↥S ↦ Real.log (Fintype.card (scheme.Share p.1))) :=
    lt_of_lt_of_le scheme.log_card_secret_pos
      ((scheme.log_card_secret_le_log_card_share hM₀_mem (mem_image_of_mem _ hp₀)).trans
        (le_sup' (fun p : ↥S ↦ Real.log (Fintype.card (scheme.Share p.1))) (mem_univ p₀)))
  exact div_le_div_of_nonneg_left scheme.log_card_secret_pos.le hden_pos hsup_le

private lemma optimalInfoRate_le_induce {Γ : AccessStructure P} {S : Finset P}
    [Nonempty ↥S] (hConnS : ∀ p : ↥S, (induce Γ S).IsEssential p) :
    optimalInfoRate Γ ≤ optimalInfoRate (induce Γ S) := by
  have hbdd : BddAbove { r : ℝ |
      ∃ scheme : SecretSharingScheme (induce Γ S), scheme.infoRate = r } :=
    ⟨1, fun r ⟨scheme, hr⟩ ↦ hr ▸ (SecretSharingScheme.infoRate_pos_and_le_one scheme hConnS).2⟩
  rw [optimalInfoRate_def, optimalInfoRate_def]
  by_cases hne : ({ r : ℝ | ∃ scheme : SecretSharingScheme Γ, scheme.infoRate = r }).Nonempty
  · refine csSup_le hne fun r ⟨scheme, hr⟩ ↦ ?_
    rw [← hr]
    exact (infoRate_le_induceScheme hConnS scheme).trans
      (le_csSup hbdd ⟨induceScheme scheme S, rfl⟩)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    by_cases hne' : ({ r : ℝ |
        ∃ scheme : SecretSharingScheme (induce Γ S), scheme.infoRate = r }).Nonempty
    · obtain ⟨r', scheme', rfl⟩ := hne'
      exact (SecretSharingScheme.infoRate_pos_and_le_one scheme' hConnS).1.le.trans
        (le_csSup hbdd ⟨scheme', rfl⟩)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne', Real.sSup_empty]

private lemma omegaSet_induce_subset {Γ : AccessStructure P} (S : Finset P) (m : ℕ) :
    omegaSet m (induce Γ S) ⊆ omegaSet m Γ := by
  classical
  intro r hr
  obtain ⟨Q, hQm, rfl⟩ := mem_omegaSet_iff.mp hr
  have himg_card : (Q.image Subtype.val).card = m := by
    rw [card_image_of_injective _ Subtype.val_injective, hQm]
  refine mem_omegaSet_iff.mpr ⟨Q.image Subtype.val, himg_card, ?_⟩
  rw [wCount_def, wCount_def]
  refine Eq.symm (Finset.card_bij (fun M _ ↦ M.image Subtype.val) ?_ ?_ ?_)
  · intro M hM
    rcases mem_filter.mp hM with ⟨hMm, hMQ⟩
    exact mem_filter.mpr
      ⟨mem_induce_minimalAuthorized.mp hMm, image_subset_image hMQ⟩
  · intro M₁ _ M₂ _ hEq
    exact image_injective Subtype.val_injective hEq
  · intro M hM
    rcases mem_filter.mp hM with ⟨hMm, hMQ⟩
    let M' : Finset ↥S := univ.filter fun x : ↥S ↦ x.1 ∈ M
    have hM'_img : M'.image Subtype.val = M := by
      ext x
      simp only [M', mem_image, mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦
        let ⟨y, _, hyx⟩ := mem_image.mp (hMQ hx); ⟨y, hyx ▸ hx, hyx⟩⟩
    have hM'Q : M' ⊆ Q := fun x hx ↦ by
      obtain ⟨y, hyQ, hyx⟩ := mem_image.mp (hMQ (mem_filter.mp hx).2)
      exact Subtype.ext hyx ▸ hyQ
    exact ⟨M', mem_filter.mpr ⟨mem_induce_minimalAuthorized.mpr
      (hM'_img ▸ hMm), hM'Q⟩, hM'_img⟩

private lemma equivParticipant_induce_essential_iff {Γ : AccessStructure P}
    {S : Finset P} (hS_all : ∀ M ∈ Γ.minimalAuthorized, M ⊆ S) (x y : ↥S) :
    EquivParticipant (induce Γ S) x y ↔ EquivParticipant Γ x.1 y.1 := by
  have h1_iff :
      (∀ M' ∈ (induce Γ S).minimalAuthorized, ¬ (x ∈ M' ∧ y ∈ M')) ↔
        (∀ M ∈ Γ.minimalAuthorized, ¬ (x.1 ∈ M ∧ y.1 ∈ M)) := by
    constructor
    · intro h M hMm ⟨hxM, hyM⟩
      let M' : Finset ↥S := univ.filter fun z : ↥S ↦ z.1 ∈ M
      have hM'_img : M'.image Subtype.val = M := by
        ext z
        simp only [M', mem_image, mem_filter, mem_univ, true_and]
        exact ⟨fun ⟨w, hw, hwz⟩ ↦ hwz ▸ hw, fun hz ↦ ⟨⟨z, hS_all M hMm hz⟩, hz, rfl⟩⟩
      exact h M' (mem_induce_minimalAuthorized.mpr (hM'_img ▸ hMm))
        ⟨mem_filter.mpr ⟨mem_univ x, hxM⟩, mem_filter.mpr ⟨mem_univ y, hyM⟩⟩
    · intro h M' hM'm ⟨hxM', hyM'⟩
      exact h (M'.image Subtype.val) (mem_induce_minimalAuthorized.mp hM'm)
        ⟨mem_image_of_mem _ hxM', mem_image_of_mem _ hyM'⟩
  have h2_iff :
      (∀ A' : Finset ↥S, x ∉ A' → y ∉ A' →
          (insert x A' ∈ (induce Γ S).minimalAuthorized ↔
            insert y A' ∈ (induce Γ S).minimalAuthorized)) ↔
        (∀ A : Finset P, x.1 ∉ A → y.1 ∉ A →
          (insert x.1 A ∈ Γ.minimalAuthorized ↔ insert y.1 A ∈ Γ.minimalAuthorized)) := by
    constructor
    · intro h A hxA hyA
      by_cases hAS : A ⊆ S
      · let A' : Finset ↥S := univ.filter fun z : ↥S ↦ z.1 ∈ A
        have hA'_img : A'.image Subtype.val = A := by
          ext z
          simp only [A', mem_image, mem_filter, mem_univ, true_and]
          exact ⟨fun ⟨w, hw, hwz⟩ ↦ hwz ▸ hw, fun hz ↦ ⟨⟨z, hAS hz⟩, hz, rfl⟩⟩
        have hxA' : x ∉ A' := fun hx' ↦ hxA (mem_filter.mp hx').2
        have hyA' : y ∉ A' := fun hy' ↦ hyA (mem_filter.mp hy').2
        have hEq := h A' hxA' hyA'
        rw [mem_induce_minimalAuthorized, mem_induce_minimalAuthorized,
          image_insert, image_insert, hA'_img] at hEq
        exact hEq
      · obtain ⟨z, hzA, hzS⟩ := not_subset.mp hAS
        have hnx : insert x.1 A ∉ Γ.minimalAuthorized := fun hm ↦
          hzS (hS_all _ hm (mem_insert_of_mem hzA))
        have hny : insert y.1 A ∉ Γ.minimalAuthorized := fun hm ↦
          hzS (hS_all _ hm (mem_insert_of_mem hzA))
        exact ⟨fun hm ↦ absurd hm hnx, fun hm ↦ absurd hm hny⟩
    · intro h A' hxA' hyA'
      have hxA : x.1 ∉ A'.image Subtype.val := fun hx ↦ by
        obtain ⟨z, hzA', hzx⟩ := mem_image.mp hx
        exact hxA' (Subtype.ext hzx ▸ hzA')
      have hyA : y.1 ∉ A'.image Subtype.val := fun hy ↦ by
        obtain ⟨z, hzA', hzy⟩ := mem_image.mp hy
        exact hyA' (Subtype.ext hzy ▸ hzA')
      rw [mem_induce_minimalAuthorized, mem_induce_minimalAuthorized, image_insert, image_insert]
      exact h (A'.image Subtype.val) hxA hyA
  simp only [equivParticipant_def, Subtype.ext_iff, ne_eq, h1_iff, h2_iff]

/-- **Lemma 4.5 (`\label{lemma4}`, `main.tex:606-627`)** for `2 ≤ k ≤ 3`:
if `Γ` is `k`-homogeneous (`2 ≤ k ≤ 3`) with `1, k ∉ Ω(k + 1, Γ)` and `(k - 1) / k < ρ*(Γ)`, and
`a 0, ..., a k, b` are distinct participants satisfying `(i)`, `(ii)`, and `(iv)` (`4.15`, `4.16`,
`4.17`–`4.19`), then `b` is equivalent to either `a k` or `a (k - 1)`. (Condition `(iii)`
`¬ a (k - 1) ~ a k` is omitted because it follows automatically from `w(range a, Γ) = k + 1` when
`2 ≤ k`. At `k = 2`, `(i)–(iv)` are jointly vacuous; at `k = 3`, `(i)–(iv)` are satisfiable and
the conclusion holds via `threshold_of_k_eq_three`; for `k ≥ 4`, Lemma 4.5 fails as shown in
`CounterexamplesK4.lean`.) -/
theorem lemma_4_5 {k : ℕ} (hk2 : 2 ≤ k) (hk3 : k ≤ 3) {Γ : AccessStructure P}
    (hHom : IsKHomogeneous k Γ)
    (h1 : 1 ∉ omegaSet (k + 1) Γ)
    (hk_not : k ∉ omegaSet (k + 1) Γ)
    (hrate : ((k : ℝ) - 1) / (k : ℝ) < optimalInfoRate Γ)
    {a : Fin (k + 1) → P} (ha : Function.Injective a)
    {b : P} (hb : ∀ i : Fin (k + 1), a i ≠ b)
    (hw : wCount (univ.image a) Γ = k + 1)
    (hii : insert b ((univ.filter fun j : Fin (k + 1) ↦ j.val < k - 1).image a) ∈ Γ)
    (hiv :
      (∀ (idx : Fin (k - 3) → {j : Fin (k + 1) // j.val < k - 1}),
        Function.Injective idx →
        ({a ⟨k - 1, by omega⟩, a ⟨k, by omega⟩, b} ∪
          univ.image (fun t ↦ a (idx t).1)) ∉ Γ) ∨
      (∀ (idx : Fin (k - 2) → {j : Fin (k + 1) // j.val < k - 1}),
        Function.Injective idx →
        ({a ⟨k, by omega⟩, b} ∪ univ.image (fun t ↦ a (idx t).1)) ∉ Γ) ∨
      (∀ (idx : Fin (k - 2) → {j : Fin (k + 1) // j.val < k - 1}),
        Function.Injective idx →
        ({a ⟨k - 1, by omega⟩, b} ∪ univ.image (fun t ↦ a (idx t).1)) ∉ Γ)) :
    EquivParticipant Γ b (a ⟨k, by omega⟩) ∨
      EquivParticipant Γ b (a ⟨k - 1, by omega⟩) := by
  classical
  have himg_card : (univ.image a).card = k + 1 := by
    rw [card_image_of_injective _ ha, card_fin]
  have hall_a := (hHom.wCount_eq_succ_iff himg_card).mp hw
  interval_cases k
  · have hpref : (univ.filter fun j : Fin 3 ↦ j.val < 2 - 1).image a = {a 0} := by
      ext x
      simp only [mem_image, mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun ⟨j, hj, hjx⟩ ↦ by
          fin_cases j
          · exact hjx.symm
          · exact absurd hj (by decide)
          · exact absurd hj (by decide),
        fun hx ↦ ⟨0, by decide, hx.symm⟩⟩
    rw [hpref] at hii
    have h0b : ({a 0, b} : Finset P) ∈ Γ := by
      simpa [pair_comm] using hii
    have hpair_a : ∀ i j : Fin 3, i ≠ j → ({a i, a j} : Finset P) ∈ Γ := fun i j hij ↦
      hall_a {a i, a j} (by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact mem_image_of_mem _ (mem_univ _))
        (card_pair fun h ↦ hij (ha h))
    have force_mem : ∀ j : Fin 3, j ≠ 0 → ({a j, b} : Finset P) ∈ Γ := by
      intro j hj0
      let Q : Finset P := {a 0, a j, b}
      have hQ3 : Q.card = 3 := by
        rw [card_insert_of_notMem (by
          simp only [mem_insert, mem_singleton]
          rintro (h | h)
          · exact hj0 (ha h).symm
          · exact hb 0 h), card_pair (hb j)]
      have hw2 : 2 ≤ wCount Q Γ := by
        rw [wCount_def]
        have hsub : ({({a 0, a j} : Finset P), {a 0, b}} : Finset (Finset P)) ⊆
            Γ.minimalAuthorized.filter (· ⊆ Q) := by
          intro E hE
          simp only [mem_insert, mem_singleton] at hE
          rcases hE with rfl | rfl
          · exact mem_filter.mpr ⟨(hHom.mem_minimalAuthorized_iff_of_card_eq
              (card_pair fun h ↦ hj0 (ha h).symm)).mpr (hpair_a 0 j hj0.symm), by
              intro x hx; simp only [mem_insert, mem_singleton, Q] at hx ⊢; tauto⟩
          · exact mem_filter.mpr ⟨(hHom.mem_minimalAuthorized_iff_of_card_eq
              (card_pair (hb 0))).mpr h0b, by
              intro x hx; simp only [mem_insert, mem_singleton, Q] at hx ⊢; tauto⟩
        have hpair_ne : ({a 0, a j} : Finset P) ≠ {a 0, b} := fun hEq ↦ by
          have hmem : a j ∈ ({a 0, b} : Finset P) := hEq ▸ mem_insert_of_mem (mem_singleton_self _)
          simp only [mem_insert, mem_singleton] at hmem
          rcases hmem with h | h
          · exact hj0 (ha h)
          · exact hb j h
        exact (card_pair hpair_ne).symm.trans_le (card_le_card hsub)
      have hw_le := hHom.wCount_le_succ hQ3
      have hw_ne : wCount Q Γ ≠ 2 := fun h ↦ hk_not (mem_omegaSet_iff.mpr ⟨Q, hQ3, h⟩)
      have hall_Q := (hHom.wCount_eq_succ_iff hQ3).mp (by omega)
      exact hall_Q {a j, b} (by
        intro x hx; simp only [mem_insert, mem_singleton, Q] at hx ⊢; tauto)
        (card_pair (hb j))
    exfalso
    rcases hiv with h17 | h18 | h19
    · let idx0 : Fin (2 - 3) → {j : Fin 3 // j.val < 2 - 1} := fun t ↦ Fin.elim0 t
      have hmem := h17 idx0 (fun t ↦ Fin.elim0 t)
      have himg0 : (univ.image fun t ↦ a (idx0 t).1) = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun _ h ↦ let ⟨t, _, _⟩ := mem_image.mp h; Fin.elim0 t
      rw [himg0, union_empty] at hmem
      change ({a 1, a 2, b} : Finset P) ∉ Γ at hmem
      exact hmem (Γ.mono (by intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; tauto)
        (hpair_a 1 2 (by decide)))
    · let idx0 : Fin (2 - 2) → {j : Fin 3 // j.val < 2 - 1} := fun t ↦ Fin.elim0 t
      have hmem := h18 idx0 (fun t ↦ Fin.elim0 t)
      have himg0 : (univ.image fun t ↦ a (idx0 t).1) = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun _ h ↦ let ⟨t, _, _⟩ := mem_image.mp h; Fin.elim0 t
      rw [himg0, union_empty] at hmem
      change ({a 2, b} : Finset P) ∉ Γ at hmem
      exact hmem (force_mem 2 (by decide))
    · let idx0 : Fin (2 - 2) → {j : Fin 3 // j.val < 2 - 1} := fun t ↦ Fin.elim0 t
      have hmem := h19 idx0 (fun t ↦ Fin.elim0 t)
      have himg0 : (univ.image fun t ↦ a (idx0 t).1) = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun _ h ↦ let ⟨t, _, _⟩ := mem_image.mp h; Fin.elim0 t
      rw [himg0, union_empty] at hmem
      change ({a 1, b} : Finset P) ∉ Γ at hmem
      exact hmem (force_mem 1 (by decide))
  · have hpref : (univ.filter fun j : Fin 4 ↦ j.val < 3 - 1).image a = {a 0, a 1} := by
      ext x
      simp only [mem_image, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      constructor
      · rintro ⟨j, hj, rfl⟩
        fin_cases j
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd hj (by decide)
        · exact absurd hj (by decide)
      · rintro (rfl | rfl)
        · exact ⟨0, by decide, rfl⟩
        · exact ⟨1, by decide, rfl⟩
    rw [hpref] at hii
    have h01b_mem : ({a 0, a 1, b} : Finset P) ∈ Γ :=
      Γ.mono (by intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; tauto) hii
    have h01b_card : ({a 0, a 1, b} : Finset P).card = 3 := by
      rw [card_insert_of_notMem (by
        simp only [mem_insert, mem_singleton]
        rintro (h | h)
        · exact absurd (ha h) (by decide)
        · exact hb 0 h), card_pair (hb 1)]
    have h01b_min : ({a 0, a 1, b} : Finset P) ∈ Γ.minimalAuthorized :=
      (hHom.mem_minimalAuthorized_iff_of_card_eq h01b_card).mpr h01b_mem
    have hnot_mem_pair : ∃ i j : Fin 4, i ≠ j ∧ ({a i, a j, b} : Finset P) ∉ Γ := by
      rcases hiv with h17 | h18 | h19
      · let idx0 : Fin (3 - 3) → {j : Fin 4 // j.val < 3 - 1} := fun t ↦ Fin.elim0 t
        have hmem := h17 idx0 (fun t ↦ Fin.elim0 t)
        have himg0 : (univ.image fun t ↦ a (idx0 t).1) = ∅ :=
          eq_empty_iff_forall_notMem.mpr fun _ h ↦ let ⟨t, _, _⟩ := mem_image.mp h; Fin.elim0 t
        rw [himg0, union_empty] at hmem
        change ({a 2, a 3, b} : Finset P) ∉ Γ at hmem
        exact ⟨2, 3, by decide, hmem⟩
      · let idx : Fin 1 → {j : Fin 4 // j.val < 3 - 1} := fun _ ↦ ⟨0, by decide⟩
        have hidx : Function.Injective idx := fun x y _ ↦ Fin.ext (by omega)
        have hmem := h18 idx hidx
        have himg1 : (univ.image fun t : Fin 1 ↦ a (idx t).1) = {a 0} := by
          ext x; simp [idx]
        rw [himg1] at hmem
        refine ⟨0, 3, by decide, fun hq ↦ hmem ?_⟩
        simpa [insert_comm, pair_comm] using hq
      · let idx : Fin 1 → {j : Fin 4 // j.val < 3 - 1} := fun _ ↦ ⟨0, by decide⟩
        have hidx : Function.Injective idx := fun x y _ ↦ Fin.ext (by omega)
        have hmem := h19 idx hidx
        have himg1 : (univ.image fun t : Fin 1 ↦ a (idx t).1) = {a 0} := by
          ext x; simp [idx]
        rw [himg1] at hmem
        refine ⟨0, 2, by decide, fun hq ↦ hmem ?_⟩
        simpa [insert_comm, pair_comm] using hq
    let S : Finset P := univ.filter fun p ↦ Γ.IsEssential p
    have hS_all : ∀ M ∈ Γ.minimalAuthorized, M ⊆ S := fun M hM p hp ↦
      mem_filter.mpr ⟨mem_univ p, (isEssential_iff_exists_minimalAuthorized Γ p).mpr ⟨M, hM, hp⟩⟩
    have hbS : b ∈ S :=
      hS_all _ h01b_min (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self b)))
    have haS : ∀ i : Fin 4, a i ∈ S := by
      intro i
      obtain ⟨j, l, hij, hjl, hil⟩ :
          ∃ j l : Fin 4, i ≠ j ∧ j ≠ l ∧ i ≠ l := by
        fin_cases i
        · exact ⟨1, 2, by decide, by decide, by decide⟩
        · exact ⟨0, 2, by decide, by decide, by decide⟩
        · exact ⟨0, 1, by decide, by decide, by decide⟩
        · exact ⟨0, 1, by decide, by decide, by decide⟩
      have h3_card : ({a i, a j, a l} : Finset P).card = 3 := by
        rw [card_insert_of_notMem (by
          simp only [mem_insert, mem_singleton]
          rintro (h | h)
          · exact hij (ha h)
          · exact hil (ha h)), card_pair fun h ↦ hjl (ha h)]
      have h3_mem : ({a i, a j, a l} : Finset P) ∈ Γ := hall_a {a i, a j, a l} (by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> exact mem_image_of_mem _ (mem_univ _)) h3_card
      exact hS_all _ ((hHom.mem_minimalAuthorized_iff_of_card_eq h3_card).mpr h3_mem)
        (mem_insert_self _ _)
    let ΓS := induce Γ S
    have : Nonempty ↥S := ⟨⟨b, hbS⟩⟩
    have hHomS : IsKHomogeneous 3 ΓS := induce_isKHomogeneous hHom S
    have hConnS : ∀ p : ↥S, ΓS.IsEssential p := by
      intro p
      obtain ⟨M, hMm, hpM⟩ := (isEssential_iff_exists_minimalAuthorized Γ p.1).mp
        (mem_filter.mp p.2).2
      let M' : Finset ↥S := univ.filter fun z : ↥S ↦ z.1 ∈ M
      have hM'_img : M'.image Subtype.val = M := by
        ext z
        simp only [M', mem_image, mem_filter, mem_univ, true_and]
        exact ⟨fun ⟨w, hw, hwz⟩ ↦ hwz ▸ hw, fun hz ↦ ⟨⟨z, hS_all M hMm hz⟩, hz, rfl⟩⟩
      exact (isEssential_iff_exists_minimalAuthorized ΓS p).mpr
        ⟨M', mem_induce_minimalAuthorized.mpr (hM'_img ▸ hMm),
          mem_filter.mpr ⟨mem_univ p, hpM⟩⟩
    have hSubOm := omegaSet_induce_subset (Γ := Γ) S 4
    have h1S : 1 ∉ omegaSet 4 ΓS := fun h ↦ h1 (hSubOm h)
    have h3S : 3 ∉ omegaSet 4 ΓS := fun h ↦ hk_not (hSubOm h)
    have hrateS : (2 : ℝ) / 3 < optimalInfoRate ΓS := by
      have hle := optimalInfoRate_le_induce hConnS
      norm_num at hrate
      linarith
    let aS : Fin 4 → ↥S := fun i ↦ ⟨a i, haS i⟩
    let bS : ↥S := ⟨b, hbS⟩
    have haS_inj : Function.Injective aS := fun i j hij ↦ ha (congrArg Subtype.val hij)
    have h4S : 4 ∈ omegaSet 4 ΓS := by
      refine mem_omegaSet_iff.mpr ⟨univ.image aS, by
        rw [card_image_of_injective _ haS_inj, card_fin], ?_⟩
      rw [hHomS.wCount_eq_succ_iff (by rw [card_image_of_injective _ haS_inj, card_fin])]
      intro E hEa hE3
      rw [mem_induce]
      refine hall_a (E.image Subtype.val) ?_
        (by rwa [card_image_of_injective _ Subtype.val_injective])
      intro x hx
      obtain ⟨y, hyE, rfl⟩ := mem_image.mp hx
      obtain ⟨i, _, hi⟩ := mem_image.mp (hEa hyE)
      rw [← hi]
      exact mem_image_of_mem _ (mem_univ i)
    let _ : Fintype (Quotient (participantSetoid ΓS)) := Fintype.ofFinite _
    let _ : DecidableEq (Quotient (participantSetoid ΓS)) := Classical.decEq _
    have hSubRed := omegaSet_reducedAccessStructure_subset (Γ := ΓS) 4
    have hThS : reducedAccessStructure ΓS = AccessStructure.threshold _ 3 :=
      threshold_of_k_eq_three hHomS.reducedAccessStructure
        (forall_isEssential_reducedAccessStructure hConnS)
        (isReducedAccessStructure_reducedAccessStructure ΓS)
        (fun h ↦ h1S (hSubRed h)) (fun h ↦ h3S (hSubRed h))
        (mem_omegaSet_reducedAccessStructure_of_mem (by decide) hHomS h4S)
        (by
          have hle := optimalInfoRate_le_reducedAccessStructure hConnS
          linarith)
    by_contra hcontra
    push Not at hcontra
    rcases hcontra with ⟨hb3, hb2⟩
    let mk := Quotient.mk (participantSetoid ΓS)
    have ha_ne_mk : ∀ i j : Fin 4, i ≠ j → mk (aS i) ≠ mk (aS j) := by
      intro i j hij hEq
      have heqv := (Quotient.exact hEq).resolve_left fun h ↦ hij (haS_inj h)
      obtain ⟨l, hil, hjl⟩ : ∃ l : Fin 4, i ≠ l ∧ j ≠ l := by
        fin_cases i <;> fin_cases j <;> first
          | exact absurd rfl hij
          | exact ⟨0, by decide, by decide⟩
          | exact ⟨1, by decide, by decide⟩
          | exact ⟨2, by decide, by decide⟩
      have h3_card : ({a i, a j, a l} : Finset P).card = 3 := by
        rw [card_insert_of_notMem (by
          simp only [mem_insert, mem_singleton]
          rintro (h | h)
          · exact hij (ha h)
          · exact hil (ha h)), card_pair fun h ↦ hjl (ha h)]
      have h3_mem : ({a i, a j, a l} : Finset P) ∈ Γ := hall_a {a i, a j, a l} (by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> exact mem_image_of_mem _ (mem_univ _)) h3_card
      have h3_minS : ({aS i, aS j, aS l} : Finset ↥S) ∈ ΓS.minimalAuthorized := by
        rw [mem_induce_minimalAuthorized, image_insert, image_insert, image_singleton]
        exact (hHom.mem_minimalAuthorized_iff_of_card_eq h3_card).mpr h3_mem
      exact heqv.2.1 _ h3_minS ⟨mem_insert_self _ _, mem_insert_of_mem (mem_insert_self _ _)⟩
    have hb_ne_mk : ∀ i : Fin 4, mk bS ≠ mk (aS i) := by
      intro i hEq
      have heqvS : EquivParticipant ΓS bS (aS i) := Quotient.exact hEq
      have heqv : EquivParticipant Γ b (a i) :=
        (equivParticipant_induce_essential_iff hS_all bS (aS i)).mp heqvS
      fin_cases i
      · exact (heqv.resolve_left (hb _).symm).2.1 _ h01b_min
          ⟨mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)), mem_insert_self _ _⟩
      · exact (heqv.resolve_left (hb _).symm).2.1 _ h01b_min
          ⟨mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)),
            mem_insert_of_mem (mem_insert_self _ _)⟩
      · exact hb2 heqv
      · exact hb3 heqv
    obtain ⟨i₁, i₂, hi₁₂, hnot_mem⟩ := hnot_mem_pair
    let T : Finset ↥S := {aS i₁, aS i₂, bS}
    have hT_img_card : (T.image mk).card = 3 := by
      rw [image_insert, image_insert, image_singleton,
        card_insert_of_notMem (by
          simp only [mem_insert, mem_singleton]
          rintro (h | h)
          · exact ha_ne_mk i₁ i₂ hi₁₂ h
          · exact (hb_ne_mk i₁).symm h),
        card_pair (hb_ne_mk i₂).symm]
    have hT_mem_red : T.image mk ∈ reducedAccessStructure ΓS := by
      rw [hThS, AccessStructure.mem_threshold]
      omega
    have hT_memS : T ∈ ΓS := (image_mk_mem_reducedAccessStructure_iff ΓS T).mp hT_mem_red
    rw [mem_induce] at hT_memS
    simp only [T, image_insert, image_singleton] at hT_memS
    exact hnot_mem hT_memS

end Lemma45

section NonVacuityLemma45

open InformationTheory MeasureTheory ProbabilityTheory

private def fClone45 : Fin 5 → Fin 4 := fun p ↦ if h : p.val = 4 then 3 else ⟨p.val, by omega⟩

private noncomputable def gammaClone45 : AccessStructure (Fin 5) where
  authorized := { A : Finset (Fin 5) | 3 ≤ (A.image fClone45).card }
  mono' {_ _} hAB hA := hA.trans (card_le_card (image_subset_image hAB))

private lemma mem_gammaClone45_iff {A : Finset (Fin 5)} :
    A ∈ gammaClone45 ↔ 3 ≤ (A.image fClone45).card := Iff.rfl

private lemma mem_gammaClone45_minimalAuthorized {M : Finset (Fin 5)} :
    M ∈ gammaClone45.minimalAuthorized ↔ M.card = 3 ∧ (M.image fClone45).card = 3 := by
  rw [AccessStructure.mem_minimalAuthorized, AccessStructure.isMinimalAuthorized_iff,
    mem_gammaClone45_iff]
  constructor
  · rintro ⟨hM3, hmin⟩
    have hcard_ge : 3 ≤ M.card := hM3.trans card_image_le
    by_cases h34 : (3 : Fin 5) ∈ M ∧ (4 : Fin 5) ∈ M
    · have hle : (M.image fClone45).card ≤ M.card - 1 := by
        have hsub : M.image fClone45 ⊆ (M.erase 4).image fClone45 := by
          intro y hy
          obtain ⟨x, hxM, rfl⟩ := mem_image.mp hy
          by_cases hx4 : x = 4
          · rw [hx4]
            exact mem_image.mpr ⟨3, mem_erase.mpr ⟨by decide, h34.1⟩, rfl⟩
          · exact mem_image_of_mem _ (mem_erase.mpr ⟨hx4, hxM⟩)
        exact (card_le_card hsub).trans
          (card_image_le.trans (by rw [card_erase_of_mem h34.2]))
      have hge4 : 4 ≤ M.card := by omega
      obtain ⟨x, hxM, hxf⟩ : ∃ x ∈ M, (M.erase x).image fClone45 = M.image fClone45 := by
        refine ⟨4, h34.2, Finset.Subset.antisymm (image_subset_image (erase_subset _ _)) ?_⟩
        intro y hy
        obtain ⟨z, hzM, rfl⟩ := mem_image.mp hy
        by_cases hz4 : z = 4
        · rw [hz4]; exact mem_image.mpr ⟨3, mem_erase.mpr ⟨by decide, h34.1⟩, rfl⟩
        · exact mem_image_of_mem _ (mem_erase.mpr ⟨hz4, hzM⟩)
      exact absurd (by rw [mem_gammaClone45_iff, hxf]; exact hM3)
        (hmin (M.erase x) (erase_ssubset hxM))
    · have hinj : Set.InjOn fClone45 (M : Set (Fin 5)) := by
        intro x hx y hy hxy
        by_contra hne
        have h_cases : ∀ a b : Fin 5, a ≠ b → fClone45 a = fClone45 b →
            (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 3) := by decide
        rcases h_cases x y hne hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h34 ⟨hx, hy⟩
        · exact h34 ⟨hy, hx⟩
      have hEq : (M.image fClone45).card = M.card := card_image_of_injOn hinj
      by_cases h3 : M.card = 3
      · exact ⟨h3, by omega⟩
      · obtain ⟨x, hxM⟩ := card_pos.mp (by omega : 0 < M.card)
        have hsub_card : ((M.erase x).image fClone45).card = M.card - 1 := by
          rw [card_image_of_injOn (hinj.mono (Finset.coe_subset.mpr (erase_subset _ _))),
            card_erase_of_mem hxM]
        exact absurd (by rw [mem_gammaClone45_iff, hsub_card]; omega)
          (hmin (M.erase x) (erase_ssubset hxM))
  · rintro ⟨hM3, hMf3⟩
    refine ⟨by omega, fun B hBM hB ↦ ?_⟩
    rw [mem_gammaClone45_iff] at hB
    have hB_lt : B.card < M.card := card_lt_card hBM
    have := hB.trans card_image_le
    omega

private lemma gammaClone45_isIdeal : IsIdeal gammaClone45 := by
  classical
  obtain ⟨scheme, hrate⟩ := threshold_isIdeal (by decide : 1 ≤ 3) (Fin 4) (by decide : 3 ≤ 4)
  let choosePre (A : Finset (Fin 5)) (q : A.image fClone45) : A :=
    ⟨(Finset.mem_image.mp q.2).choose, (Finset.mem_image.mp q.2).choose_spec.1⟩
  have hchoosePre : ∀ (A : Finset (Fin 5)) (q : A.image fClone45),
      fClone45 (choosePre A q).1 = q.1 :=
    fun A q ↦ (Finset.mem_image.mp q.2).choose_spec.2
  let scheme5 : SecretSharingScheme gammaClone45 :=
    { Ω := scheme.Ω
      prob := scheme.prob
      Secret := scheme.Secret
      two_le_card_secret := scheme.two_le_card_secret
      secretRV := scheme.secretRV
      uniform_secret := scheme.uniform_secret
      Share := fun p ↦ scheme.Share (fClone45 p)
      shareRV := fun p ↦ scheme.shareRV (fClone45 p)
      correct := by
        intro A hA
        rw [mem_gammaClone45_iff, ← AccessStructure.mem_threshold (P := Fin 4) (t := 3)] at hA
        apply le_antisymm _ (condEntropyRVReal_nonneg _ _ _)
        rw [← scheme.correct (A.image fClone45) hA]
        let proj : (∀ p : A, scheme.Share (fClone45 p.1)) →
            ∀ q : A.image fClone45, scheme.Share q.1 :=
          fun s q ↦ hchoosePre A q ▸ s (choosePre A q)
        have hrv_eq : ∀ {x y : Fin 4} (h : x = y) (ω : scheme.Ω),
            scheme.shareRV y ω = h ▸ scheme.shareRV x ω := by
          rintro x _ rfl _; rfl
        have hcomp : (fun ω (q : A.image fClone45) ↦ scheme.shareRV q.1 ω) =
            proj ∘ (fun ω (p : A) ↦ scheme.shareRV (fClone45 p.1) ω) := by
          ext ω q; exact hrv_eq (hchoosePre A q) ω
        rw [hcomp]
        exact condEntropyRVReal_le_comp_right (h := proj) AEMeasurable.of_discrete
          AEMeasurable.of_discrete Measurable.of_discrete
      secret_indep := by
        intro B hB
        rw [mem_gammaClone45_iff, ← AccessStructure.mem_threshold (P := Fin 4) (t := 3)] at hB
        apply le_antisymm (condEntropyRVReal_le_shannonEntropyRVReal
          AEMeasurable.of_discrete AEMeasurable.of_discrete)
        rw [← scheme.secret_indep (B.image fClone45) hB]
        let proj : (∀ q : B.image fClone45, scheme.Share q.1) →
            ∀ p : B, scheme.Share (fClone45 p.1) :=
          fun s p ↦ s ⟨fClone45 p.1, mem_image_of_mem _ p.2⟩
        have hcomp : (fun ω (p : B) ↦ scheme.shareRV (fClone45 p.1) ω) =
            proj ∘ (fun ω (q : B.image fClone45) ↦ scheme.shareRV q.1 ω) := rfl
        rw [hcomp]
        exact condEntropyRVReal_le_comp_right (h := proj) AEMeasurable.of_discrete
          AEMeasurable.of_discrete Measurable.of_discrete }
  have hConn5 : ∀ p : Fin 5, gammaClone45.IsEssential p := by
    intro p
    rw [isEssential_iff_exists_minimalAuthorized]
    fin_cases p
    · exact ⟨{0, 1, 2}, mem_gammaClone45_minimalAuthorized.mpr ⟨by decide, by decide⟩, by decide⟩
    · exact ⟨{0, 1, 2}, mem_gammaClone45_minimalAuthorized.mpr ⟨by decide, by decide⟩, by decide⟩
    · exact ⟨{0, 1, 2}, mem_gammaClone45_minimalAuthorized.mpr ⟨by decide, by decide⟩, by decide⟩
    · exact ⟨{0, 1, 3}, mem_gammaClone45_minimalAuthorized.mpr ⟨by decide, by decide⟩, by decide⟩
    · exact ⟨{0, 1, 4}, mem_gammaClone45_minimalAuthorized.mpr ⟨by decide, by decide⟩, by decide⟩
  have hrate_ge : scheme.infoRate ≤ scheme5.infoRate := by
    rw [SecretSharingScheme.infoRate_eq_entropy_div,
      SecretSharingScheme.infoRate_eq_entropy_div,
      SecretSharingScheme.shannonEntropyRVReal_secretRV]
    dsimp only [scheme5]
    have hsup_le : sup' univ univ_nonempty
          (fun p : Fin 5 ↦ Real.log (Fintype.card (scheme.Share (fClone45 p)))) ≤
        sup' univ univ_nonempty
          (fun q : Fin 4 ↦ Real.log (Fintype.card (scheme.Share q))) :=
      sup'_le _ _ fun p _ ↦
        le_sup' (fun q : Fin 4 ↦ Real.log (Fintype.card (scheme.Share q))) (mem_univ (fClone45 p))
    have h012 : ({0, 1, 2} : Finset (Fin 4)) ∈
        (AccessStructure.threshold (Fin 4) 3).minimalAuthorized := by
      rw [minimalAuthorized_threshold]; decide
    have hden_pos : 0 < sup' univ univ_nonempty
        (fun p : Fin 5 ↦ Real.log (Fintype.card (scheme.Share (fClone45 p)))) :=
      lt_of_lt_of_le scheme.log_card_secret_pos
        ((scheme.log_card_secret_le_log_card_share h012 (by decide)).trans
          (le_sup' (fun p : Fin 5 ↦ Real.log (Fintype.card (scheme.Share (fClone45 p))))
            (mem_univ 0)))
    exact div_le_div_of_nonneg_left scheme.log_card_secret_pos.le hden_pos hsup_le
  refine ⟨scheme5, le_antisymm (scheme5.infoRate_pos_and_le_one hConn5).2 ?_⟩
  linarith

-- Non-vacuity check for `lemma_4_5` at `k = 3` on `Fin 5` (`gammaClone45` cloning `3` into `4`).
example :
    EquivParticipant gammaClone45 (4 : Fin 5) (3 : Fin 5) ∨
      EquivParticipant gammaClone45 (4 : Fin 5) (2 : Fin 5) := by
  have hHom : IsKHomogeneous 3 gammaClone45 := fun M hM ↦
    (mem_gammaClone45_minimalAuthorized.mp hM).1
  have hConn : ∀ p : Fin 5, gammaClone45.IsEssential p := by
    intro p; rw [isEssential_iff_exists_minimalAuthorized]
    fin_cases p
    · exact ⟨{0, 1, 2}, mem_gammaClone45_minimalAuthorized.mpr ⟨by decide, by decide⟩, by decide⟩
    · exact ⟨{0, 1, 2}, mem_gammaClone45_minimalAuthorized.mpr ⟨by decide, by decide⟩, by decide⟩
    · exact ⟨{0, 1, 2}, mem_gammaClone45_minimalAuthorized.mpr ⟨by decide, by decide⟩, by decide⟩
    · exact ⟨{0, 1, 3}, mem_gammaClone45_minimalAuthorized.mpr ⟨by decide, by decide⟩, by decide⟩
    · exact ⟨{0, 1, 4}, mem_gammaClone45_minimalAuthorized.mpr ⟨by decide, by decide⟩, by decide⟩
  have hw_even : ∀ Q : Finset (Fin 5), Q.card = 4 → wCount Q gammaClone45 = 2 ∨
      wCount Q gammaClone45 = 4 := by
    intro Q hQ
    have hallQ : Q = {0, 1, 2, 3} ∨ Q = {0, 1, 2, 4} ∨ Q = {0, 1, 3, 4} ∨
        Q = {0, 2, 3, 4} ∨ Q = {1, 2, 3, 4} := by
      have hQp : Q ∈ (Finset.univ : Finset (Fin 5)).powersetCard 4 :=
        mem_powersetCard.mpr ⟨subset_univ _, hQ⟩
      have hall4 : ∀ R ∈ (Finset.univ : Finset (Fin 5)).powersetCard 4,
          R ∈ ({({0, 1, 2, 3} : Finset (Fin 5)), {0, 1, 2, 4}, {0, 1, 3, 4},
            {0, 2, 3, 4}, {1, 2, 3, 4}} : Finset (Finset (Fin 5))) := by decide
      simpa [mem_insert, mem_singleton] using hall4 Q hQp
    have hfilt : ∀ R : Finset (Fin 5),
        gammaClone45.minimalAuthorized.filter (· ⊆ R) =
          (Finset.univ.filter fun M : Finset (Fin 5) ↦
            M.card = 3 ∧ (M.image fClone45).card = 3 ∧ M ⊆ R) := by
      intro R; ext M
      simp only [mem_filter, mem_univ, true_and, mem_gammaClone45_minimalAuthorized]
      tauto
    rw [wCount_def]
    rcases hallQ with rfl | rfl | rfl | rfl | rfl
    · rw [hfilt]; exact Or.inr (by decide)
    · rw [hfilt]; exact Or.inr (by decide)
    · rw [hfilt]; exact Or.inl (by decide)
    · rw [hfilt]; exact Or.inl (by decide)
    · rw [hfilt]; exact Or.inl (by decide)
  have h1 : 1 ∉ omegaSet 4 gammaClone45 := by
    rw [mem_omegaSet_iff]; rintro ⟨Q, hQ, hw⟩
    rcases hw_even Q hQ with h | h <;> omega
  have h3 : 3 ∉ omegaSet 4 gammaClone45 := by
    rw [mem_omegaSet_iff]; rintro ⟨Q, hQ, hw⟩
    rcases hw_even Q hQ with h | h <;> omega
  have hrate : ((3 : ℝ) - 1) / (3 : ℝ) < optimalInfoRate gammaClone45 := by
    rw [gammaClone45_isIdeal.optimalInfoRate_eq_one hConn]; norm_num
  let a : Fin 4 → Fin 5 := fun i ↦ ⟨i.val, by omega⟩
  have ha : Function.Injective a := fun i j hij ↦ by simpa [a, Fin.ext_iff] using hij
  have hw : wCount (univ.image a) gammaClone45 = 4 := by
    refine (hHom.wCount_eq_succ_iff (by rw [card_image_of_injective _ ha, card_fin])).mpr ?_
    intro E hEa hE3
    have hE_sub : E ⊆ {0, 1, 2, 3} := hEa.trans (by decide)
    have hsub : E ∈ ({0, 1, 2, 3} : Finset (Fin 5)).powersetCard 3 :=
      mem_powersetCard.mpr ⟨hE_sub, hE3⟩
    have hmem : ∀ M ∈ ({0, 1, 2, 3} : Finset (Fin 5)).powersetCard 3,
        3 ≤ (M.image fClone45).card := by decide
    exact hmem E hsub
  have hii : insert (4 : Fin 5) ((univ.filter fun j : Fin 4 ↦ j.val < 3 - 1).image a) ∈
      gammaClone45 := by
    rw [mem_gammaClone45_iff]; decide
  have hiv : ∀ (idx : Fin (3 - 3) → {j : Fin 4 // j.val < 3 - 1}),
      Function.Injective idx →
      ({a ⟨3 - 1, by omega⟩, a ⟨3, by omega⟩, (4 : Fin 5)} ∪
        univ.image (fun t ↦ a (idx t).1)) ∉ gammaClone45 := by
    intro idx _
    have himg : (univ.image fun t ↦ a (idx t).1) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ h ↦ let ⟨t, _, _⟩ := mem_image.mp h; Fin.elim0 t
    rw [himg, union_empty, mem_gammaClone45_iff]
    change ¬ 3 ≤ (({2, 3, 4} : Finset (Fin 5)).image fClone45).card
    decide
  exact lemma_4_5 (by decide) le_rfl hHom h1 h3 hrate ha (fun i ↦ by fin_cases i <;> decide)
    hw hii (Or.inl hiv)

end NonVacuityLemma45

end Papers.arxiv_2309_07479
