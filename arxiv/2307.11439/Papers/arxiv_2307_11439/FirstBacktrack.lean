module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Stéphane Dartois, Camille Male, and Ion Nechita, "The S_k-circular limit of random tensor
flattenings", arXiv:2307.11439 (v1), https://arxiv.org/abs/2307.11439. Original paper copyright
(c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2307_11439.LoomBound

import TauCeti.Order.Partition.Finpartition

/-!
# First Backtrack Structure and Length-2 Contributing Classification

Structural analysis of the first backtrack step $b$ of a contributing partition: columns $0, \dots,
b$ have pairwise distinct quotient vertices, hyperedge $b$ pairs with hyperedge $b - 1$, there is
a unique twist $\eta \in \mathfrak{S}_k$ gluing column $b + 1$ to column $b - 1$, equivalence with
`pairTwistMatch`, and the exact $L = 2$ classification.

## Main declarations

- `prefix_cols_injective_before_firstBacktrack`: distinctness of quotient vertices up to column $b$.
- `entryTuple_pred_eq_iff_pairTwistMatch`: algebraic match for $(b-1, b)$.
- `firstBacktrack_pairs_pred`: complete structural description of the first backtrack step.
- `firstBacktrackTwist`, `firstBacktrackTwist_spec`, `firstBacktrackTwist_pairTwistMatch`.
- `isContributingPartition_two_iff`: exact classification for $L = 2$.

## Source correspondence

Formalizes the first-backtrack reduction of Section 5.4 in
`arXiv:2307.11439v1`.

## Formalization Notes

None.
-/

public section

open Finset

namespace Papers.arxiv_2307_11439

section FirstBacktrackStructure

theorem mem_edgeSupport_strip_iff {k L : ℕ} [NeZero L]
    (σ : Fin L → Equiv.Perm (Fin (2 * k))) (ε : Fin L → Bool)
    (π : Finpartition (Finset.univ : Finset (Fin k × Fin L))) (e : Fin L) (B : π.parts) :
    B ∈ edgeSupport ((stripHypergraph k L σ ε).quotient π) e ↔
      (∃ r : Fin k, π.part (r, e) = B.1) ∨
        ∃ r : Fin k, π.part (r, ⟨(e.val + 1) % L, Nat.mod_lt _ (NeZero.pos L)⟩) = B.1 := by
  rw [edgeSupport_eq_image_output_union_input, Finset.mem_union, Finset.mem_image, Finset.mem_image]
  simp only [mem_univ, true_and, quotient_output, quotient_input, stripHypergraph_output,
    stripHypergraph_input, Subtype.ext_iff]

/-- Quotient vertices in columns $0, \dots, b$ before and at the first backtrack step are pairwise
distinct. -/
theorem prefix_cols_injective_before_firstBacktrack {k L : ℕ} [NeZero L] (hk : 1 ≤ k)
    {σ : Fin L → Equiv.Perm (Fin (2 * k))} {ε : Fin L → Bool}
    {π : Finpartition (Finset.univ : Finset (Fin k × Fin L))}
    (hπ : IsContributingPartition (stripHypergraph k L σ ε) π)
    {r₁ r₂ : Fin k} {c₁ c₂ : Fin L}
    (hc₁ : c₁.val ≤ (firstBacktrack hk σ ε π hπ).val)
    (hc₂ : c₂.val ≤ (firstBacktrack hk σ ε π hπ).val)
    (hpart : π.part (r₁, c₁) = π.part (r₂, c₂)) : r₁ = r₂ ∧ c₁ = c₂ := by
  set b := firstBacktrack hk σ ε π hπ
  have ⟨_, _, hmin⟩ := firstBacktrack_spec hk hπ
  have ⟨hq, _⟩ := loomQ_eq_zero_of_isContributingPartition hk hπ
  have hcol0 := (loomQ_zero_eq_zero_iff (stripHypergraph k L σ ε) π).1 (hq 0 (Nat.zero_le L))
  have hstep : ∀ (ℓ : ℕ) (hℓb : ℓ < b.val),
      let hlt : ℓ + 1 < L := lt_of_le_of_lt hℓb b.isLt
      Function.Injective (fun r : Fin k ↦ π.part (r, ⟨ℓ + 1, hlt⟩)) ∧
      ∀ r : Fin k, (⟨π.part (r, ⟨ℓ + 1, hlt⟩), π.part_mem.2 (mem_univ _)⟩ : π.parts) ∉
        prefixQuotVerts π ℓ := fun ℓ hℓb ↦ by
    obtain ⟨_, hinj, hdisj⟩ := growth_step_props hk (hℓb.trans b.isLt)
      (by rw [hq (ℓ + 1) (by omega), hq ℓ (by omega)]) (hmin ⟨ℓ, hℓb.trans b.isLt⟩ hℓb)
    exact ⟨hinj, hdisj⟩
  have hlt_absurd : ∀ {r₁' r₂' : Fin k} {c₁' c₂' : Fin L},
      c₁'.val < c₂'.val → c₂'.val ≤ b.val → π.part (r₁', c₁') = π.part (r₂', c₂') → False := by
    intro r₁' r₂' c₁' c₂' hlt hc₂' hpart'
    have hlt2 : c₂'.val - 1 + 1 < L := by have := c₂'.isLt; omega
    apply (hstep (c₂'.val - 1) (by omega)).2 r₂'
    have hsub : (⟨π.part (r₂', ⟨c₂'.val - 1 + 1, hlt2⟩), π.part_mem.2 (mem_univ _)⟩ : π.parts) =
        ⟨π.part (r₁', c₁'), π.part_mem.2 (mem_univ _)⟩ :=
      Subtype.ext (by dsimp; rw [show (⟨c₂'.val - 1 + 1, hlt2⟩ : Fin L) = c₂' from
        Fin.ext (by simp; omega), hpart'])
    rw [hsub, prefixQuotVerts_def]
    exact Finset.mem_image.2 ⟨(r₁', c₁'), (mem_prefixVerts_iff _).2 (by dsimp; omega), rfl⟩
  rcases lt_trichotomy c₁.val c₂.val with hlt | heq | hgt
  · exact (hlt_absurd hlt hc₂ hpart).elim
  · obtain rfl : c₁ = c₂ := Fin.ext heq
    by_cases hc0 : c₁.val = 0
    · obtain rfl : c₁ = 0 := Fin.ext hc0; exact ⟨hcol0 hpart, rfl⟩
    · have hlt1 : c₁.val - 1 + 1 < L := by have := c₁.isLt; omega
      rw [show c₁ = ⟨c₁.val - 1 + 1, hlt1⟩ from Fin.ext (by simp; omega)] at hpart
      exact ⟨(hstep (c₁.val - 1) (by omega)).1 hpart, rfl⟩
  · exact (hlt_absurd hgt hc₁ hpart.symm).elim

/-- Algebraic equivalence between equality of quotient entry tuples of two consecutive edges
$(b - 1, b)$ (when column $b+1$ is glued to column $b-1$ via $\eta$ and edge $b-1$ has distinct
vertices) and `pairTwistMatch`. -/
theorem entryTuple_pred_eq_iff_pairTwistMatch {k L : ℕ} [NeZero L]
    (σ : Fin L → Equiv.Perm (Fin (2 * k))) (ε : Fin L → Bool)
    (π : Finpartition (Finset.univ : Finset (Fin k × Fin L)))
    {b : Fin L} (hb : 0 < b.val) (η : Equiv.Perm (Fin k))
    (hinj : Function.Injective
      (entryTuple ((stripHypergraph k L σ ε).quotient π) ⟨b.val - 1, by omega⟩))
    (hglue : ∀ r : Fin k,
      π.part (r, ⟨(b.val + 1) % L, Nat.mod_lt _ (NeZero.pos L)⟩) =
        π.part (η r, ⟨b.val - 1, by omega⟩)) :
    entryTuple ((stripHypergraph k L σ ε).quotient π) ⟨b.val - 1, by omega⟩ =
        entryTuple ((stripHypergraph k L σ ε).quotient π) b ↔
      pairTwistMatch k (σ ⟨b.val - 1, by omega⟩) (ε ⟨b.val - 1, by omega⟩) (σ b) (ε b) η := by
  set T := stripHypergraph k L σ ε
  set bm1 : Fin L := ⟨b.val - 1, by omega⟩
  have hbm1_next : (⟨(bm1.val + 1) % L, Nat.mod_lt _ (NeZero.pos L)⟩ : Fin L) = b :=
    Fin.ext (by simp [bm1, Nat.mod_eq_of_lt (show b.val - 1 + 1 < L by omega)]; omega)
  let u : Fin k → π.parts := (T.quotient π).output bm1
  let v : Fin k → π.parts := (T.quotient π).input bm1
  have hv_eq : (T.quotient π).output b = v := funext fun r ↦ by
    dsimp only [v]; rw [quotient_output, quotient_input, stripHypergraph_output,
      stripHypergraph_input, hbm1_next]
  have hu_eq : (T.quotient π).input b = u ∘ η := funext fun r ↦ by
    dsimp only [u, Function.comp_apply]
    rw [quotient_input, quotient_output, stripHypergraph_input, stripHypergraph_output]
    exact Subtype.ext (hglue r)
  have he1 : entryTuple (T.quotient π) bm1 =
      joinIdx u v ∘ ((if ε bm1 then swapPerm k else 1) * σ bm1) := by
    rw [entryTuple_eq_joinIdx (T.quotient π) bm1, quotient_adj, quotient_perm, stripHypergraph_adj,
      stripHypergraph_perm]
  have he2 : entryTuple (T.quotient π) b =
      joinIdx u v ∘ (permGluing η 1 * (if ε b then 1 else swapPerm k) * σ b) := by
    rw [entryTuple_eq_joinIdx (T.quotient π) b, quotient_adj, quotient_perm, stripHypergraph_adj,
      stripHypergraph_perm, hv_eq, hu_eq]
    have h1 : joinIdx v (u ∘ η) = joinIdx u v ∘ (permGluing η 1 * swapPerm k) := by
      rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, joinIdx_comp_permGluing,
        joinIdx_comp_swapPerm]; rfl
    rw [h1, Function.comp_assoc]; congr 1; ext r; cases hε : ε b
    · exact congrArg Fin.val (by simp [mul_assoc])
    · have hc : permGluing η 1 * swapPerm k * (swapPerm k * σ b) =
          permGluing η 1 * 1 * σ b := by
        rw [mul_assoc (permGluing η 1), ← mul_assoc (swapPerm k), swapPerm_mul_self,
          one_mul, mul_one]
      exact congrArg (fun g : Equiv.Perm (Fin (2 * k)) ↦ (g r).val) hc
  have hjuv_inj : Function.Injective (joinIdx u v) :=
    Function.Injective.of_comp_right (he1 ▸ hinj)
      ((if ε bm1 then swapPerm k else 1) * σ bm1).surjective
  rw [he1, he2, pairTwistMatch_iff]
  exact ⟨fun heq ↦ Equiv.ext fun r ↦ hjuv_inj (congrFun heq r), fun hp ↦ by rw [hp]⟩

/-- Structure of the first backtrack step $b$ of a contributing partition ($k \ge 1$):
$e_b$ pairs with $e_{b-1}$, all $2k$ vertices of $e_{b-1}$ in $T^\pi$ are distinct, there is a
unique twist $\eta \in \mathfrak{S}_k$ gluing $(r, b+1) \sim (\eta r, b-1)$, and column $b$ is
disjoint from `edgeSupport (T.quotient π) e` for every $e \notin \{b-1, b\}$. -/
theorem firstBacktrack_pairs_pred {k L : ℕ} [NeZero L] (hk : 1 ≤ k)
    {σ : Fin L → Equiv.Perm (Fin (2 * k))} {ε : Fin L → Bool}
    {π : Finpartition (Finset.univ : Finset (Fin k × Fin L))}
    (hπ : IsContributingPartition (stripHypergraph k L σ ε) π) :
    let T := stripHypergraph k L σ ε
    let b := firstBacktrack hk σ ε π hπ
    have hb : 0 < b.val := (firstBacktrack_spec hk hπ).1
    let bm1 : Fin L := ⟨b.val - 1, by omega⟩
    entryTuple (T.quotient π) b = entryTuple (T.quotient π) bm1 ∧
      Function.Injective (entryTuple (T.quotient π) bm1) ∧
      (∃! η : Equiv.Perm (Fin k), ∀ r : Fin k,
        π.part (r, ⟨(b.val + 1) % L, Nat.mod_lt _ (NeZero.pos L)⟩) = π.part (η r, bm1)) ∧
      ∀ e : Fin L, e ≠ bm1 → e ≠ b → ∀ r : Fin k,
        (⟨π.part (r, b), π.part_mem.2 (Finset.mem_univ _)⟩ : π.parts) ∉
          edgeSupport (T.quotient π) e := by
  set T := stripHypergraph k L σ ε; set b := firstBacktrack hk σ ε π hπ
  have ⟨hb, hmem, _⟩ := firstBacktrack_spec hk hπ
  set bm1 : Fin L := ⟨b.val - 1, by omega⟩
  have hbm1_le : bm1.val ≤ b.val := by dsimp [bm1]; omega
  have ⟨hq, hskel_eq⟩ := loomQ_eq_zero_of_isContributingPartition hk hπ
  have hsupp := (card_skeletonEdges_eq_card_depClasses_iff (T.quotient π)).1 hskel_eq
  have hlt_not : ∀ (e : Fin L), e.val < b.val → e ≠ bm1 → ∀ r : Fin k,
      (⟨π.part (r, b), π.part_mem.2 (mem_univ _)⟩ : π.parts) ∉ edgeSupport (T.quotient π) e := by
    intro e he hne r hm
    rcases (mem_edgeSupport_strip_iff σ ε π e _).1 hm with ⟨_, hs⟩ | ⟨_, hs⟩
    · exact ne_of_lt he (congrArg Fin.val
        (prefix_cols_injective_before_firstBacktrack hk hπ (le_of_lt he) le_rfl hs).2)
    · have hm' : (e.val + 1) % L = e.val + 1 := Nat.mod_eq_of_lt (by omega)
      have h2 := congrArg Fin.val
        (prefix_cols_injective_before_firstBacktrack hk hπ (by simp [hm']; omega) le_rfl hs).2
      simp [hm'] at h2; exact hne (Fin.ext (by simp [bm1]; omega))
  rw [prefixSkeletonEdges_def] at hmem
  obtain ⟨e₀, he₀_f, he₀_eq⟩ := Finset.mem_image.1 hmem
  obtain rfl : e₀ = bm1 := by
    by_contra hne; exact hlt_not e₀ (Finset.mem_filter.1 he₀_f).2 hne ⟨0, hk⟩
      (he₀_eq ▸ strip_output_mem_edgeSupport σ ε π b ⟨0, hk⟩)
  have hentry : entryTuple (T.quotient π) b = entryTuple (T.quotient π) bm1 :=
    (hsupp bm1 b he₀_eq).symm
  have hbm1_next : (⟨(bm1.val + 1) % L, Nat.mod_lt _ (NeZero.pos L)⟩ : Fin L) = b :=
    Fin.ext (by simp [bm1, Nat.mod_eq_of_lt (show b.val - 1 + 1 < L by omega)]; omega)
  have hbm1_inj : Function.Injective (entryTuple (T.quotient π) bm1) := by
    rw [entryTuple_eq_joinIdx (T.quotient π) bm1]
    refine Function.Injective.comp ((joinIdx_injective_iff _ _).2
      ⟨fun i j h ↦ (prefix_cols_injective_before_firstBacktrack hk hπ hbm1_le hbm1_le
          (by simpa [T] using congrArg Subtype.val h)).1,
        fun i j h ↦ (prefix_cols_injective_before_firstBacktrack hk hπ le_rfl le_rfl
          (by simpa [T, hbm1_next] using congrArg Subtype.val h)).1,
        fun i j h ↦ by
          have := congrArg Fin.val (prefix_cols_injective_before_firstBacktrack hk hπ hbm1_le le_rfl
            (by simpa [T, hbm1_next] using congrArg Subtype.val h)).2
          dsimp [bm1] at this; omega⟩) (Equiv.injective _)
  have hcard_b : (edgeSupport (T.quotient π) b).card = 2 * k := by
    rw [← he₀_eq, edgeSupport_def, Finset.card_image_of_injective _ hbm1_inj, Finset.card_univ,
      Fintype.card_fin]
  have hle_out : (Finset.univ.image ((T.quotient π).output b)).card ≤ k :=
    Finset.card_image_le.trans (by simp)
  have hle_in : (Finset.univ.image ((T.quotient π).input b)).card ≤ k :=
    Finset.card_image_le.trans (by simp)
  have hbp1_in_bm1 : ∀ r : Fin k, ∃ r' : Fin k,
      π.part (r, ⟨(b.val + 1) % L, Nat.mod_lt _ (NeZero.pos L)⟩) = π.part (r', bm1) := by
    intro r
    have hm : (⟨π.part (r, ⟨(b.val + 1) % L, Nat.mod_lt _ (NeZero.pos L)⟩),
        π.part_mem.2 (mem_univ _)⟩ : π.parts) ∈ edgeSupport (T.quotient π) bm1 := by
      rw [he₀_eq, mem_edgeSupport_strip_iff]; exact Or.inr ⟨r, rfl⟩
    rcases (mem_edgeSupport_strip_iff σ ε π bm1 _).1 hm with ⟨r', hr'⟩ | ⟨r', hr'⟩
    · exact ⟨r', hr'.symm⟩
    · exfalso; rw [hbm1_next] at hr'
      have hsub := Finset.card_union_add_card_inter
        (Finset.univ.image ((T.quotient π).output b)) (Finset.univ.image ((T.quotient π).input b))
      rw [← edgeSupport_eq_image_output_union_input, hcard_b] at hsub
      have hinter : (Finset.univ.image ((T.quotient π).output b) ∩
          Finset.univ.image ((T.quotient π).input b)).card = 0 := by omega
      rw [Finset.card_eq_zero] at hinter
      exact Finset.notMem_empty _ (hinter ▸ Finset.mem_inter.2
        ⟨Finset.mem_image.2 ⟨r', mem_univ _, by rw [quotient_output, stripHypergraph_output]⟩,
         Finset.mem_image.2 ⟨r, mem_univ _, by
           rw [quotient_input, stripHypergraph_input]; exact Subtype.ext hr'.symm⟩⟩)
  have huniq_η : ∃! η : Equiv.Perm (Fin k), ∀ r : Fin k,
      π.part (r, ⟨(b.val + 1) % L, Nat.mod_lt _ (NeZero.pos L)⟩) = π.part (η r, bm1) := by
    classical
    let f : Fin k → Fin k := fun r ↦ (hbp1_in_bm1 r).choose
    have hf : ∀ r,
        π.part (r, ⟨(b.val + 1) % L, Nat.mod_lt _ (NeZero.pos L)⟩) = π.part (f r, bm1) :=
      fun r ↦ (hbp1_in_bm1 r).choose_spec
    have hle_u := Finset.card_union_le
      (Finset.univ.image ((T.quotient π).output b)) (Finset.univ.image ((T.quotient π).input b))
    rw [← edgeSupport_eq_image_output_union_input, hcard_b] at hle_u
    have hin_inj : Function.Injective (fun r : Fin k ↦
        π.part (r, ⟨(b.val + 1) % L, Nat.mod_lt _ (NeZero.pos L)⟩)) := fun r₁ r₂ hr ↦
      (Finset.card_image_iff.1
        ((by omega : (Finset.univ.image ((T.quotient π).input b)).card = k).trans
          (Fintype.card_fin k).symm))
        (mem_univ r₁) (mem_univ r₂) (Subtype.ext (by simpa [T] using hr))
    refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 fun r₁ r₂ h ↦
          hin_inj (show π.part _ = π.part _ by rw [hf r₁, hf r₂, h])),
      hf, fun μ hμ ↦ Equiv.ext fun r ↦ (prefix_cols_injective_before_firstBacktrack hk hπ
        hbm1_le hbm1_le ((hμ r).symm.trans (hf r))).1⟩
  refine ⟨hentry, hbm1_inj, huniq_η, fun e he1 he2 r hmem_e ↦ ?_⟩
  have hgt : b.val < e.val := by
    by_contra hle
    exact hlt_not e (lt_of_le_of_ne (not_lt.1 hle) (fun h ↦ he2 (Fin.ext h))) he1 r hmem_e
  let Sc := (Finset.univ : Finset (Fin L)).filter fun c ↦
    b.val < c.val ∧ ∃ s : Fin k, π.part (s, c) = π.part (r, b)
  have hSc_ne : Sc.Nonempty := by
    rcases (mem_edgeSupport_strip_iff σ ε π e _).1 hmem_e with ⟨s, hs⟩ | ⟨s, hs⟩
    · exact ⟨e, Finset.mem_filter.2 ⟨mem_univ e, hgt, s, hs⟩⟩
    · by_cases hlast : e.val + 1 = L
      · rw [show (⟨(e.val + 1) % L, Nat.mod_lt _ (NeZero.pos L)⟩ : Fin L) = 0 from
          Fin.ext (by simp [hlast])] at hs
        have hb0 := congrArg Fin.val
          (prefix_cols_injective_before_firstBacktrack hk hπ (by simp) le_rfl hs).2
        simp at hb0; omega
      · exact ⟨⟨(e.val + 1) % L, Nat.mod_lt _ (NeZero.pos L)⟩, Finset.mem_filter.2 ⟨mem_univ _,
          by simp [Nat.mod_eq_of_lt (show e.val + 1 < L by omega)]; omega, s, hs⟩⟩
  set c := Sc.min' hSc_ne; have hc_mem := Finset.mem_filter.1 (Sc.min'_mem hSc_ne)
  obtain ⟨s, hs⟩ := hc_mem.2.2
  have hcb : b.val < c.val := hc_mem.2.1; have hcm1_lt : c.val - 1 < L := by have := c.isLt; omega
  have hcm1_gt_b : b.val < c.val - 1 := by
    refine lt_of_le_of_ne (by omega) fun heqb ↦ ?_
    have hc_eq : c = ⟨(b.val + 1) % L, Nat.mod_lt _ (NeZero.pos L)⟩ :=
      Fin.ext (by simp [Nat.mod_eq_of_lt (show b.val + 1 < L by have := c.isLt; omega)]; omega)
    obtain ⟨r', hr'⟩ := hbp1_in_bm1 s; rw [← hc_eq, hs] at hr'
    have := congrArg Fin.val
      (prefix_cols_injective_before_firstBacktrack hk hπ le_rfl hbm1_le hr').2
    dsimp [bm1] at this; omega
  have hcm1_bt : edgeSupport (T.quotient π) ⟨c.val - 1, hcm1_lt⟩ ∈
      prefixSkeletonEdges T π (c.val - 1) := by
    by_contra hnot
    obtain ⟨hlt, _, hdisj⟩ := growth_step_props hk hcm1_lt
      (by rw [hq (c.val - 1 + 1) (by have := c.isLt; omega), hq (c.val - 1) (by omega)]) hnot
    apply hdisj s
    rw [show (⟨π.part (s, ⟨c.val - 1 + 1, hlt⟩), π.part_mem.2 (mem_univ _)⟩ : π.parts) =
        ⟨π.part (r, b), π.part_mem.2 (mem_univ _)⟩ from Subtype.ext (by
      rw [show (⟨c.val - 1 + 1, hlt⟩ : Fin L) = c from Fin.ext (by simp; omega)]; exact hs)]
    rw [prefixQuotVerts_def]
    exact Finset.mem_image.2 ⟨(r, b), (mem_prefixVerts_iff _).2 (by dsimp; omega), rfl⟩
  rw [prefixSkeletonEdges_def] at hcm1_bt
  obtain ⟨f, hf_filt, hf_eq⟩ := Finset.mem_image.1 hcm1_bt
  have hf_lt : f.val < c.val - 1 := (Finset.mem_filter.1 hf_filt).2
  have hrb_in_f : (⟨π.part (r, b), π.part_mem.2 (mem_univ _)⟩ : π.parts) ∈
      edgeSupport (T.quotient π) f := by
    rw [hf_eq, show (⟨π.part (r, b), π.part_mem.2 (mem_univ _)⟩ : π.parts) =
        ⟨π.part (s, c), π.part_mem.2 (mem_univ _)⟩ from Subtype.ext hs.symm]
    have hcin := strip_input_mem_edgeSupport σ ε π
      (e := ⟨c.val - 1, hcm1_lt⟩) (by dsimp; have := c.isLt; omega) s
    rwa [show (⟨c.val - 1 + 1, by have := c.isLt; omega⟩ : Fin L) = c from Fin.ext (by simp; omega)]
      at hcin
  have hf_in_pair : f = bm1 ∨ f = b := by
    rcases (mem_edgeSupport_strip_iff σ ε π f _).1 hrb_in_f with ⟨t, ht⟩ | ⟨t, ht⟩
    · rcases lt_trichotomy f.val b.val with hfb | hfb | hfb
      · exact absurd (congrArg Fin.val (prefix_cols_injective_before_firstBacktrack hk hπ
          (le_of_lt hfb) le_rfl ht).2) (ne_of_lt hfb)
      · exact Or.inr (Fin.ext hfb)
      · have hle := Finset.min'_le Sc f (Finset.mem_filter.2 ⟨mem_univ f, hfb, t, ht⟩); omega
    · have hfp1_lt : f.val + 1 < L := by have := c.isLt; omega
      have hmod : (f.val + 1) % L = f.val + 1 := Nat.mod_eq_of_lt hfp1_lt
      rcases lt_trichotomy (f.val + 1) b.val with hfb | hfb | hfb
      · have := congrArg Fin.val (prefix_cols_injective_before_firstBacktrack hk hπ
          (by simp [hmod]; omega) le_rfl ht).2
        simp [hmod] at this; omega
      · exact Or.inl (Fin.ext (by simp [bm1]; omega))
      · rw [show (⟨(f.val + 1) % L, Nat.mod_lt _ (NeZero.pos L)⟩ : Fin L) =
            ⟨f.val + 1, hfp1_lt⟩ from Fin.ext (by simp [hmod])] at ht
        have hle := Finset.min'_le Sc _ (Finset.mem_filter.2 ⟨mem_univ _, hfb, t, ht⟩)
        rw [Fin.le_def] at hle; dsimp at hle; omega
  have hcm1_eq_bm1 : entryTuple (T.quotient π) ⟨c.val - 1, hcm1_lt⟩ =
      entryTuple (T.quotient π) bm1 := hf_in_pair.elim
    (fun h ↦ (hsupp bm1 ⟨c.val - 1, hcm1_lt⟩ (h ▸ hf_eq)).symm)
    (fun h ↦ (hsupp b ⟨c.val - 1, hcm1_lt⟩ (h ▸ hf_eq)).symm.trans hentry)
  have hcard3 : ({bm1, b, (⟨c.val - 1, hcm1_lt⟩ : Fin L)} : Finset (Fin L)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair]
    · intro h; have := congrArg Fin.val h; simp at this; omega
    · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, bm1]; omega
  have hπ' := (isContributingPartition_iff T π).mp hπ
  have hle2 := Finset.card_le_card (fun x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [mem_depClassEdges_iff]; rcases hx with rfl | rfl | rfl; exacts [rfl, hentry, hcm1_eq_bm1] :
    ({bm1, b, (⟨c.val - 1, hcm1_lt⟩ : Fin L)} : Finset (Fin L)) ⊆
      depClassEdges (T.quotient π) (entryTuple (T.quotient π) bm1))
  rw [hcard3, hπ'.2 _ ((mem_depClasses_iff _ _).2 ⟨bm1, rfl⟩)] at hle2; omega

/-- The unique twist permutation $\eta \in \mathfrak{S}_k$ at the first backtrack step,
gluing $(r, b+1) \sim (\eta r, b-1)$. -/
noncomputable def firstBacktrackTwist {k L : ℕ} [NeZero L] (hk : 1 ≤ k)
    (σ : Fin L → Equiv.Perm (Fin (2 * k))) (ε : Fin L → Bool)
    (π : Finpartition (Finset.univ : Finset (Fin k × Fin L)))
    (hπ : IsContributingPartition (stripHypergraph k L σ ε) π) : Equiv.Perm (Fin k) :=
  (firstBacktrack_pairs_pred hk hπ).2.2.1.choose

theorem firstBacktrackTwist_spec {k L : ℕ} [NeZero L] (hk : 1 ≤ k)
    {σ : Fin L → Equiv.Perm (Fin (2 * k))} {ε : Fin L → Bool}
    {π : Finpartition (Finset.univ : Finset (Fin k × Fin L))}
    (hπ : IsContributingPartition (stripHypergraph k L σ ε) π) (r : Fin k) :
    let b := firstBacktrack hk σ ε π hπ
    π.part (r, ⟨(b.val + 1) % L, Nat.mod_lt _ (NeZero.pos L)⟩) =
      π.part (firstBacktrackTwist hk σ ε π hπ r,
        ⟨b.val - 1, by have := (firstBacktrack_spec hk hπ).1; omega⟩) :=
  (firstBacktrack_pairs_pred hk hπ).2.2.1.choose_spec.1 r

theorem firstBacktrackTwist_pairTwistMatch {k L : ℕ} [NeZero L] (hk : 1 ≤ k)
    {σ : Fin L → Equiv.Perm (Fin (2 * k))} {ε : Fin L → Bool}
    {π : Finpartition (Finset.univ : Finset (Fin k × Fin L))}
    (hπ : IsContributingPartition (stripHypergraph k L σ ε) π) :
    let b := firstBacktrack hk σ ε π hπ
    let hb := (firstBacktrack_spec hk hπ).1
    pairTwistMatch k (σ ⟨b.val - 1, by omega⟩) (ε ⟨b.val - 1, by omega⟩) (σ b) (ε b)
      (firstBacktrackTwist hk σ ε π hπ) := by
  have ⟨hb, _, _⟩ := firstBacktrack_spec hk hπ
  have ⟨heq, hinj, _, _⟩ := firstBacktrack_pairs_pred hk hπ
  exact (entryTuple_pred_eq_iff_pairTwistMatch σ ε π hb (firstBacktrackTwist hk σ ε π hπ)
    hinj (firstBacktrackTwist_spec hk hπ)).1 heq.symm

/-- Length-$2$ classification: for $k \ge 1$ and $L = 2$, a partition $\pi$ is contributing iff
$\pi = \bot$ and `pairTwistMatch k (σ 0) (ε 0) (σ 1) (ε 1) 1`. -/
theorem isContributingPartition_two_iff {k : ℕ} (hk : 1 ≤ k)
    (σ : Fin 2 → Equiv.Perm (Fin (2 * k))) (ε : Fin 2 → Bool)
    (π : Finpartition (Finset.univ : Finset (Fin k × Fin 2))) :
    IsContributingPartition (stripHypergraph k 2 σ ε) π ↔
      π = ⊥ ∧ pairTwistMatch k (σ 0) (ε 0) (σ 1) (ε 1) 1 := by
  set T := stripHypergraph k 2 σ ε
  refine ⟨fun hπ ↦ ?_, fun ⟨hbot, hmatch⟩ ↦ ?_⟩
  · have ⟨_, _, _, hV⟩ := even_length_of_isContributingPartition hπ
    have hbot : π = ⊥ := (Finpartition.eq_of_le_of_card_parts_le bot_le (by
      rw [Finpartition.card_bot, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin, hV])).symm
    have hb_eq : firstBacktrack hk σ ε π hπ = 1 := Fin.ext (by
      have := (firstBacktrack_spec hk hπ).1; have := (firstBacktrack hk σ ε π hπ).isLt; omega)
    have hη_eq : firstBacktrackTwist hk σ ε π hπ = 1 := Equiv.ext fun r ↦ by
      have h1 : π.part (r, 0) = π.part (firstBacktrackTwist hk σ ε π hπ r, 0) := by
        simpa [hb_eq] using firstBacktrackTwist_spec hk hπ r
      have hmem : (r, (0 : Fin 2)) ∈ (⊥ : Finpartition (Finset.univ : Finset (Fin k × Fin 2))).part
          (firstBacktrackTwist hk σ ε π hπ r, 0) := by
        rw [← hbot, ← h1]; exact π.mem_part_self.2 (mem_univ _)
      rw [Finpartition.part_bot (mem_univ _), Finset.mem_singleton, Prod.mk.injEq] at hmem
      exact hmem.1.symm
    have hmatch := firstBacktrackTwist_pairTwistMatch hk hπ
    simp only [hb_eq, hη_eq] at hmatch; exact ⟨hbot, hmatch⟩
  · subst hbot
    have hinj0 : Function.Injective (entryTuple (T.quotient ⊥) 0) := by
      rw [entryTuple_eq_joinIdx (T.quotient ⊥) 0]
      refine Function.Injective.comp ?_ (Equiv.injective _)
      rw [joinIdx_injective_iff]
      exact ⟨fun i j h ↦ by simpa [T] using congrArg Subtype.val h,
        fun i j h ↦ by simpa [T] using congrArg Subtype.val h,
        fun i j h ↦ by simp [T] at h⟩
    have heq01 : entryTuple (T.quotient ⊥) 0 = entryTuple (T.quotient ⊥) 1 :=
      (entryTuple_pred_eq_iff_pairTwistMatch σ ε ⊥ (b := 1) (by decide) 1 hinj0
        (fun r ↦ by simp)).2 hmatch
    have hdep : depClasses (T.quotient ⊥) = {entryTuple (T.quotient ⊥) 0} := by
      ext c; simp only [mem_depClasses_iff, Finset.mem_singleton]
      exact ⟨fun ⟨e, he⟩ ↦ by fin_cases e <;> simp [← he, heq01], fun h ↦ ⟨0, h.symm⟩⟩
    have hcard_bot : (⊥ : Finpartition (Finset.univ : Finset (Fin k × Fin 2))).parts.card = 2 * k :=
      by rw [Finpartition.card_bot]; simp; ring
    rw [isContributingPartition_iff]
    refine ⟨by rw [hdep, Finset.card_singleton, hcard_bot]; push_cast; ring, fun c hc ↦ ?_⟩
    rw [hdep, Finset.mem_singleton] at hc; subst hc
    have hall : depClassEdges (T.quotient ⊥) (entryTuple (T.quotient ⊥) 0) = Finset.univ := by
      ext e; simp only [mem_depClassEdges_iff, mem_univ, iff_true]
      fin_cases e; exacts [rfl, heq01.symm]
    rw [hall, Finset.card_univ, Fintype.card_fin]

end FirstBacktrackStructure

end Papers.arxiv_2307_11439
