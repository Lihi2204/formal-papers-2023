module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Stéphane Dartois, Camille Male, and Ion Nechita, "The S_k-circular limit of random tensor
flattenings", arXiv:2307.11439 (v1), https://arxiv.org/abs/2307.11439. Original paper copyright
(c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2307_11439.TestHypergraph

import Mathlib.Tactic.Linarith

/-!
# The Loom Bound and First Backtrack of Contributing Partitions

Prefix vertex/edge sets $V_\ell^\pi$ and $\bar{E}_\ell^\pi$, the Loom invariant
$q(\pi, \ell) = -k - k|\bar{E}_\ell^\pi| + |V_\ell^\pi|$,
Loom monotonicity, the dependence-exponent bound
$-k - k|\hat{E}^\pi| + |V^\pi| \le 0$, contributing vertex partitions `IsContributingPartition`,
and existence/minimality of the first backtrack step `firstBacktrack`.

## Main declarations

- `prefixVerts`, `prefixQuotVerts`, `prefixSkeletonEdges`, `loomQ`.
- `loomQ_zero_le`, `loomQ_zero_eq_zero_iff`, `loomQ_step_le`, `loomQ_antitone`, `loomQ_final`,
  `depExponent_le_zero`.
- `IsContributingPartition`, `even_length_of_isContributingPartition`,
  `loomQ_eq_zero_of_isContributingPartition`, `growth_step_props`.
- `exists_backtrack_of_isContributingPartition`, `firstBacktrack`, `firstBacktrack_spec`.

## Source correspondence

Formalizes Section 5.3 (`\label{Eq:CombQuantOfInterest}` and `\label{LoomBound}`) and the initial
backtrack analysis of Section 5.4 in `arXiv:2307.11439v1`.

## Formalization Notes

None.
-/

public section

open Finset

namespace Papers.arxiv_2307_11439

section LoomBound

/-- Prefix vertex set of the cyclic strip up to column $\ell$: all $(r, c)$ with $c \le \ell$. -/
def prefixVerts (k L ℓ : ℕ) : Finset (Fin k × Fin L) :=
  Finset.univ.filter (fun p : Fin k × Fin L ↦ p.2.val ≤ ℓ)

@[simp] theorem mem_prefixVerts_iff {k L ℓ : ℕ} (p : Fin k × Fin L) :
    p ∈ prefixVerts k L ℓ ↔ p.2.val ≤ ℓ := by rw [prefixVerts]; simp

@[simp] theorem prefixVerts_zero (k L : ℕ) [NeZero L] :
    prefixVerts k L 0 = Finset.univ.image (fun r : Fin k ↦ (r, (0 : Fin L))) := by
  ext ⟨r, c⟩
  simp only [mem_prefixVerts_iff, Nat.le_zero, Finset.mem_image, mem_univ, true_and,
    Prod.mk.injEq]
  exact ⟨fun hc ↦ ⟨r, rfl, Fin.ext hc.symm⟩, fun ⟨_, _, h⟩ ↦ by subst h; rfl⟩

@[simp] theorem prefixVerts_eq_univ_of_sub_one_le (k L ℓ : ℕ) (hℓ : L - 1 ≤ ℓ) :
    prefixVerts k L ℓ = Finset.univ := by
  ext ⟨r, c⟩; simp only [mem_prefixVerts_iff, Finset.mem_univ, iff_true]; omega

/-- Prefix quotient vertex set $V_\ell^\pi$ of blocks meeting `prefixVerts k L ℓ`. -/
def prefixQuotVerts {k L : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin k × Fin L))) (ℓ : ℕ) : Finset π.parts :=
  (prefixVerts k L ℓ).image (fun p ↦ ⟨π.part p, π.part_mem.2 (Finset.mem_univ _)⟩)

theorem prefixQuotVerts_def {k L : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin k × Fin L))) (ℓ : ℕ) :
    prefixQuotVerts π ℓ =
      (prefixVerts k L ℓ).image (fun p ↦ ⟨π.part p, π.part_mem.2 (Finset.mem_univ _)⟩) := by
  rw [prefixQuotVerts]

@[simp] theorem prefixQuotVerts_eq_univ_of_sub_one_le {k L ℓ : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin k × Fin L))) (hℓ : L - 1 ≤ ℓ) :
    prefixQuotVerts π ℓ = Finset.univ := by
  rw [prefixQuotVerts_def, prefixVerts_eq_univ_of_sub_one_le k L ℓ hℓ]
  ext B; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
  obtain ⟨p, hp⟩ := π.nonempty_of_mem_parts B.2
  exact ⟨p, Subtype.ext (π.part_eq_of_mem B.2 hp)⟩

/-- Prefix skeleton edge set $\bar{E}_\ell^\pi$ of the first $\ell$ hyperedges in $T^\pi$. -/
def prefixSkeletonEdges {k L : ℕ}
    (T : StarTestHypergraph k (Fin k × Fin L) (Fin L))
    (π : Finpartition (Finset.univ : Finset (Fin k × Fin L))) (ℓ : ℕ) :
    Finset (Finset π.parts) :=
  (Finset.univ.filter (fun e : Fin L ↦ e.val < ℓ)).image (edgeSupport (T.quotient π))

theorem prefixSkeletonEdges_def {k L : ℕ}
    (T : StarTestHypergraph k (Fin k × Fin L) (Fin L))
    (π : Finpartition (Finset.univ : Finset (Fin k × Fin L))) (ℓ : ℕ) :
    prefixSkeletonEdges T π ℓ =
      (Finset.univ.filter (fun e : Fin L ↦ e.val < ℓ)).image (edgeSupport (T.quotient π)) := by
  rw [prefixSkeletonEdges]

@[simp] theorem prefixSkeletonEdges_zero {k L : ℕ}
    (T : StarTestHypergraph k (Fin k × Fin L) (Fin L))
    (π : Finpartition (Finset.univ : Finset (Fin k × Fin L))) :
    prefixSkeletonEdges T π 0 = ∅ := by simp [prefixSkeletonEdges_def]

@[simp] theorem prefixSkeletonEdges_of_le {k L ℓ : ℕ}
    (T : StarTestHypergraph k (Fin k × Fin L) (Fin L))
    (π : Finpartition (Finset.univ : Finset (Fin k × Fin L))) (hℓ : L ≤ ℓ) :
    prefixSkeletonEdges T π ℓ = skeletonEdges (T.quotient π) := by
  rw [prefixSkeletonEdges_def, skeletonEdges_def]; congr 1; ext e; simp [e.isLt.trans_le hℓ]

/-- Prefix Loom invariant $q(\pi, \ell) = -k - k |\bar{E}_\ell^\pi| + |V_\ell^\pi|$. -/
def loomQ {k L : ℕ} (T : StarTestHypergraph k (Fin k × Fin L) (Fin L))
    (π : Finpartition (Finset.univ : Finset (Fin k × Fin L))) (ℓ : ℕ) : ℤ :=
  -(k : ℤ) - (k : ℤ) * (prefixSkeletonEdges T π ℓ).card + (prefixQuotVerts π ℓ).card

theorem loomQ_def {k L : ℕ} (T : StarTestHypergraph k (Fin k × Fin L) (Fin L))
    (π : Finpartition (Finset.univ : Finset (Fin k × Fin L))) (ℓ : ℕ) :
    loomQ T π ℓ =
      -(k : ℤ) - (k : ℤ) * (prefixSkeletonEdges T π ℓ).card + (prefixQuotVerts π ℓ).card := by
  rw [loomQ]

/-- At $\ell = 0$, $q(\pi, 0) \le 0$. -/
theorem loomQ_zero_le {k L : ℕ} [NeZero L] (T : StarTestHypergraph k (Fin k × Fin L) (Fin L))
    (π : Finpartition (Finset.univ : Finset (Fin k × Fin L))) : loomQ T π 0 ≤ 0 := by
  rw [loomQ_def, prefixSkeletonEdges_zero, Finset.card_empty, Nat.cast_zero, mul_zero, sub_zero,
    prefixQuotVerts_def, prefixVerts_zero]
  have hcard : ((Finset.univ.image (fun r : Fin k ↦ (r, (0 : Fin L)))).image
      (fun p ↦ (⟨π.part p, π.part_mem.2 (Finset.mem_univ _)⟩ : π.parts))).card ≤ k :=
    Finset.card_image_le.trans (Finset.card_image_le.trans (by simp))
  omega

/-- Equality $q(\pi, 0) = 0$ holds iff $\pi$ does not merge distinct vertices in column $0$. -/
theorem loomQ_zero_eq_zero_iff {k L : ℕ} [NeZero L]
    (T : StarTestHypergraph k (Fin k × Fin L) (Fin L))
    (π : Finpartition (Finset.univ : Finset (Fin k × Fin L))) :
    loomQ T π 0 = 0 ↔ Function.Injective (fun r : Fin k ↦ π.part (r, (0 : Fin L))) := by
  rw [loomQ_def, prefixSkeletonEdges_zero, Finset.card_empty, Nat.cast_zero, mul_zero, sub_zero,
    prefixQuotVerts_def, prefixVerts_zero, Finset.image_image]
  have hiff : (Finset.univ.image (fun r : Fin k ↦
      (⟨π.part (r, (0 : Fin L)), π.part_mem.2 (Finset.mem_univ _)⟩ : π.parts))).card = k ↔
      Function.Injective (fun r : Fin k ↦ π.part (r, (0 : Fin L))) :=
    ⟨fun h r₁ r₂ hr ↦ (Finset.card_image_iff.1 (h.trans (Fintype.card_fin k).symm))
        (mem_univ r₁) (mem_univ r₂) (Subtype.ext hr),
     fun hinj ↦ by
       rw [Finset.card_image_of_injective _ (fun _ _ h ↦ hinj (congrArg Subtype.val h)),
         Finset.card_univ, Fintype.card_fin]⟩
  change (-(k : ℤ) + ((Finset.univ.image (fun r : Fin k ↦
    (⟨π.part (r, (0 : Fin L)), π.part_mem.2 (Finset.mem_univ _)⟩ : π.parts))).card : ℤ) = 0) ↔ _
  rw [← hiff]; omega

theorem prefixVerts_succ_eq {k L ℓ : ℕ} (hℓ : ℓ + 1 < L) :
    prefixVerts k L (ℓ + 1) =
      prefixVerts k L ℓ ∪ Finset.univ.image (fun r : Fin k ↦ (r, ⟨ℓ + 1, hℓ⟩)) := by
  ext ⟨r, c⟩
  simp only [mem_prefixVerts_iff, Finset.mem_union, Finset.mem_image, mem_univ, true_and,
    Prod.mk.injEq]
  exact ⟨fun hc ↦ (Nat.lt_or_eq_of_le hc).imp Nat.le_of_lt_succ (fun h ↦ ⟨r, rfl, Fin.ext h.symm⟩),
    fun h ↦ h.elim (fun hc ↦ by omega) (fun ⟨_, _, h⟩ ↦ by subst h; simp)⟩

theorem prefixSkeletonEdges_succ_eq_insert {k L ℓ : ℕ}
    (T : StarTestHypergraph k (Fin k × Fin L) (Fin L))
    (π : Finpartition (Finset.univ : Finset (Fin k × Fin L))) (hℓ : ℓ < L) :
    prefixSkeletonEdges T π (ℓ + 1) =
      insert (edgeSupport (T.quotient π) ⟨ℓ, hℓ⟩) (prefixSkeletonEdges T π ℓ) := by
  have hf : Finset.univ.filter (fun e : Fin L ↦ e.val < ℓ + 1) =
      insert (⟨ℓ, hℓ⟩ : Fin L) (Finset.univ.filter (fun e : Fin L ↦ e.val < ℓ)) := by
    ext e; simp only [Finset.mem_filter, mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
  rw [prefixSkeletonEdges_def, hf, Finset.image_insert, ← prefixSkeletonEdges_def]

theorem strip_input_mem_edgeSupport {k L : ℕ} [NeZero L]
    (σ : Fin L → Equiv.Perm (Fin (2 * k))) (ε : Fin L → Bool)
    (π : Finpartition (Finset.univ : Finset (Fin k × Fin L)))
    {e : Fin L} (he : e.val + 1 < L) (r : Fin k) :
    (⟨π.part (r, ⟨e.val + 1, he⟩), π.part_mem.2 (Finset.mem_univ _)⟩ : π.parts) ∈
      edgeSupport ((stripHypergraph k L σ ε).quotient π) e := by
  rw [edgeSupport_eq_image_output_union_input]
  refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨r, mem_univ r, ?_⟩)
  simp [Nat.mod_eq_of_lt he]

theorem strip_output_mem_edgeSupport {k L : ℕ} [NeZero L]
    (σ : Fin L → Equiv.Perm (Fin (2 * k))) (ε : Fin L → Bool)
    (π : Finpartition (Finset.univ : Finset (Fin k × Fin L))) (e : Fin L) (r : Fin k) :
    (⟨π.part (r, e), π.part_mem.2 (Finset.mem_univ _)⟩ : π.parts) ∈
      edgeSupport ((stripHypergraph k L σ ε).quotient π) e := by
  rw [edgeSupport_eq_image_output_union_input]
  exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨r, mem_univ r, by simp⟩)

/-- One-step Loom monotonicity: $q(\pi, \ell + 1) \le q(\pi, \ell)$ for
all $\ell < L$. -/
theorem loomQ_step_le {k L ℓ : ℕ} [NeZero L] (σ : Fin L → Equiv.Perm (Fin (2 * k)))
    (ε : Fin L → Bool) (π : Finpartition (Finset.univ : Finset (Fin k × Fin L))) (hℓ : ℓ < L) :
    loomQ (stripHypergraph k L σ ε) π (ℓ + 1) ≤ loomQ (stripHypergraph k L σ ε) π ℓ := by
  set T := stripHypergraph k L σ ε
  rw [loomQ_def, loomQ_def, prefixSkeletonEdges_succ_eq_insert T π hℓ]
  by_cases hmem : edgeSupport (T.quotient π) ⟨ℓ, hℓ⟩ ∈ prefixSkeletonEdges T π ℓ
  · rw [Finset.insert_eq_of_mem hmem]
    have hV : prefixQuotVerts π (ℓ + 1) = prefixQuotVerts π ℓ := by
      by_cases hlast : ℓ + 1 = L
      · simp [hlast, show L - 1 ≤ ℓ by omega]
      · have hlt : ℓ + 1 < L := lt_of_le_of_ne hℓ hlast
        rw [prefixQuotVerts_def, prefixVerts_succ_eq hlt, Finset.image_union,
          ← prefixQuotVerts_def, Finset.union_eq_left, Finset.image_image]
        intro B hB; obtain ⟨r, _, rfl⟩ := Finset.mem_image.1 hB
        obtain ⟨e₀, he₀, he₀_eq⟩ := Finset.mem_image.1 hmem
        have he₀_lt := (Finset.mem_filter.1 he₀).2
        have hB' := he₀_eq ▸ strip_input_mem_edgeSupport σ ε π (e := ⟨ℓ, hℓ⟩) hlt r
        rw [edgeSupport_eq_image_output_union_input, Finset.mem_union] at hB'
        rcases hB' with hB' | hB' <;> obtain ⟨s, _, hs⟩ := Finset.mem_image.1 hB'
        · simp only [T, quotient_output, stripHypergraph_output] at hs
          exact Finset.mem_image.2 ⟨(s, e₀), (mem_prefixVerts_iff _).2 (Nat.le_of_lt he₀_lt), hs⟩
        · simp only [T, quotient_input, stripHypergraph_input] at hs
          exact Finset.mem_image.2 ⟨(s, ⟨(e₀.val + 1) % L, Nat.mod_lt _ (NeZero.pos L)⟩),
            (mem_prefixVerts_iff _).2 ((Nat.mod_le _ _).trans (by omega)), hs⟩
    rw [hV]
  · rw [Finset.card_insert_of_notMem hmem, Nat.cast_add, Nat.cast_one]
    have hVn : (prefixQuotVerts π (ℓ + 1)).card ≤ (prefixQuotVerts π ℓ).card + k := by
      by_cases hb : ℓ + 1 < L
      · rw [prefixQuotVerts_def, prefixVerts_succ_eq hb, Finset.image_union, ← prefixQuotVerts_def]
        exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left
          (Finset.card_image_le.trans (Finset.card_image_le.trans (by simp))) _)
      · simp [show L - 1 ≤ ℓ + 1 by omega, show L - 1 ≤ ℓ by omega]
    have hV : ((prefixQuotVerts π (ℓ + 1)).card : ℤ) ≤ (prefixQuotVerts π ℓ).card + k := by
      exact_mod_cast hVn
    nlinarith

/-- Monotonicity of the Loom invariant: for any
$0 \le \ell_1 \le \ell_2 \le L$, $q(\pi, \ell_2) \le q(\pi, \ell_1)$. -/
theorem loomQ_antitone {k L : ℕ} [NeZero L] (σ : Fin L → Equiv.Perm (Fin (2 * k)))
    (ε : Fin L → Bool) (π : Finpartition (Finset.univ : Finset (Fin k × Fin L)))
    {ℓ₁ ℓ₂ : ℕ} (h12 : ℓ₁ ≤ ℓ₂) (h2L : ℓ₂ ≤ L) :
    loomQ (stripHypergraph k L σ ε) π ℓ₂ ≤ loomQ (stripHypergraph k L σ ε) π ℓ₁ := by
  induction ℓ₂ with
  | zero =>
    obtain rfl : ℓ₁ = 0 := by omega
    exact le_rfl
  | succ m ih =>
    rcases Nat.lt_or_eq_of_le h12 with hlt | rfl
    · exact (loomQ_step_le σ ε π (by omega)).trans (ih (by omega) (by omega))
    · exact le_rfl

/-- Final Loom value at $\ell = L$: $q(\pi, L) = -k - k|\bar{E}^\pi| + |V^\pi|$. -/
theorem loomQ_final {k L : ℕ} [NeZero L] (σ : Fin L → Equiv.Perm (Fin (2 * k))) (ε : Fin L → Bool)
    (π : Finpartition (Finset.univ : Finset (Fin k × Fin L))) :
    loomQ (stripHypergraph k L σ ε) π L =
      -(k : ℤ) - (k : ℤ) * (skeletonEdges ((stripHypergraph k L σ ε).quotient π)).card +
        π.parts.card := by
  rw [loomQ_def, prefixSkeletonEdges_of_le _ _ le_rfl,
    prefixQuotVerts_eq_univ_of_sub_one_le π (Nat.sub_le L 1), Finset.card_univ, Fintype.card_coe]

/-- Dependence exponent bound (`\label{LoomBound}`, Section 5.3):
$-k - k |\hat{E}^\pi| + |V^\pi| \le 0$. -/
theorem depExponent_le_zero {k L : ℕ} [NeZero L] (σ : Fin L → Equiv.Perm (Fin (2 * k)))
    (ε : Fin L → Bool) (π : Finpartition (Finset.univ : Finset (Fin k × Fin L))) :
    -(k : ℤ) - (k : ℤ) * (depClasses ((stripHypergraph k L σ ε).quotient π)).card +
      π.parts.card ≤ 0 := by
  have hskel := card_skeletonEdges_le_card_depClasses ((stripHypergraph k L σ ε).quotient π)
  have hq := (loomQ_antitone σ ε π (Nat.zero_le L) le_rfl).trans
    (loomQ_zero_le (stripHypergraph k L σ ε) π)
  rw [loomQ_final] at hq
  have hk : (0 : ℤ) ≤ k := Nat.cast_nonneg k
  nlinarith

end LoomBound

section ContributingAndBacktrack

/-- A vertex partition $\pi \in \mathcal{P}(\mathrm{Fin}\,k \times \mathrm{Fin}\,L)$ is
*contributing* for a $^*$-test hypergraph $T$ if $-k - k|\hat{E}^\pi| + |V^\pi| = 0$ and every
dependence class has cardinality $2$. -/
def IsContributingPartition {k L : ℕ}
    (T : StarTestHypergraph k (Fin k × Fin L) (Fin L))
    (π : Finpartition (Finset.univ : Finset (Fin k × Fin L))) : Prop :=
  -(k : ℤ) - (k : ℤ) * (depClasses (T.quotient π)).card + π.parts.card = 0 ∧
    ∀ c ∈ depClasses (T.quotient π), (depClassEdges (T.quotient π) c).card = 2

theorem isContributingPartition_iff {k L : ℕ}
    (T : StarTestHypergraph k (Fin k × Fin L) (Fin L))
    (π : Finpartition (Finset.univ : Finset (Fin k × Fin L))) :
    IsContributingPartition T π ↔
      -(k : ℤ) - (k : ℤ) * (depClasses (T.quotient π)).card + π.parts.card = 0 ∧
        ∀ c ∈ depClasses (T.quotient π), (depClassEdges (T.quotient π) c).card = 2 := by
  rw [IsContributingPartition]

/-- Algebraic twisting condition for two consecutive strip hyperedges $e_{b-1}, e_b$ to lie in
the same dependence class when $(r, b+1) \sim (\eta(r), b-1)$. -/
def pairTwistMatch (k : ℕ) (σ₁ : Equiv.Perm (Fin (2 * k))) (ε₁ : Bool)
    (σ₂ : Equiv.Perm (Fin (2 * k))) (ε₂ : Bool) (η : Equiv.Perm (Fin k)) : Prop :=
  (if ε₁ then swapPerm k else 1) * σ₁ =
    permGluing η 1 * (if ε₂ then 1 else swapPerm k) * σ₂

theorem pairTwistMatch_iff (k : ℕ) (σ₁ : Equiv.Perm (Fin (2 * k))) (ε₁ : Bool)
    (σ₂ : Equiv.Perm (Fin (2 * k))) (ε₂ : Bool) (η : Equiv.Perm (Fin k)) :
    pairTwistMatch k σ₁ ε₁ σ₂ ε₂ η ↔
      (if ε₁ then swapPerm k else 1) * σ₁ =
        permGluing η 1 * (if ε₂ then 1 else swapPerm k) * σ₂ := by
  rw [pairTwistMatch]

/-- A contributing partition has even length $L \ge 2$, $2|\hat{E}^\pi| = L$, and
$|V^\pi| = k(1 + L/2)$. -/
theorem even_length_of_isContributingPartition {k L : ℕ} [NeZero L]
    {σ : Fin L → Equiv.Perm (Fin (2 * k))} {ε : Fin L → Bool}
    {π : Finpartition (Finset.univ : Finset (Fin k × Fin L))}
    (hπ : IsContributingPartition (stripHypergraph k L σ ε) π) :
    Even L ∧ 2 ≤ L ∧ 2 * (depClasses ((stripHypergraph k L σ ε).quotient π)).card = L ∧
      π.parts.card = k * (1 + L / 2) := by
  set T := stripHypergraph k L σ ε
  have hπ' := (isContributingPartition_iff T π).mp hπ
  have hcard : L = 2 * (depClasses (T.quotient π)).card := by
    simpa [card_parts_inducedEdgePartition] using
      ((isPairing_inducedEdgePartition_iff (T.quotient π)).2 hπ'.2).card_eq_two_mul
  have hLpos : 0 < L := NeZero.pos L
  have hVnat : π.parts.card = k * (1 + (depClasses (T.quotient π)).card) := by
    have h1 := hπ'.1
    exact_mod_cast (show (π.parts.card : ℤ) =
      (k : ℤ) * (1 + (depClasses (T.quotient π)).card) by linarith)
  exact ⟨⟨(depClasses (T.quotient π)).card, by omega⟩, by omega, hcard.symm,
    by rw [hVnat, show (depClasses (T.quotient π)).card = L / 2 by omega]⟩

/-- For $k \ge 1$ and a contributing partition $\pi$, $q(\pi, \ell) = 0$ for all $\ell \le L$ and
$|\bar{E}^\pi| = |\hat{E}^\pi|$. -/
theorem loomQ_eq_zero_of_isContributingPartition {k L : ℕ} [NeZero L] (hk : 1 ≤ k)
    {σ : Fin L → Equiv.Perm (Fin (2 * k))} {ε : Fin L → Bool}
    {π : Finpartition (Finset.univ : Finset (Fin k × Fin L))}
    (hπ : IsContributingPartition (stripHypergraph k L σ ε) π) :
    (∀ ℓ ≤ L, loomQ (stripHypergraph k L σ ε) π ℓ = 0) ∧
      (skeletonEdges ((stripHypergraph k L σ ε).quotient π)).card =
        (depClasses ((stripHypergraph k L σ ε).quotient π)).card := by
  set T := stripHypergraph k L σ ε
  have hπ' := (isContributingPartition_iff T π).mp hπ
  have hqL_le := (loomQ_antitone σ ε π (Nat.zero_le L) le_rfl).trans (loomQ_zero_le T π)
  rw [loomQ_final] at hqL_le
  have hskel_eq : (skeletonEdges (T.quotient π)).card = (depClasses (T.quotient π)).card := by
    have h0 := hπ'.1
    have hge : (depClasses (T.quotient π)).card ≤ (skeletonEdges (T.quotient π)).card := by
      exact_mod_cast le_of_mul_le_mul_left (show (k : ℤ) * (depClasses (T.quotient π)).card ≤
        (k : ℤ) * (skeletonEdges (T.quotient π)).card by linarith) (by exact_mod_cast hk)
    exact le_antisymm (card_skeletonEdges_le_card_depClasses _) hge
  have hqL : loomQ T π L = 0 := by rw [loomQ_final, hskel_eq]; exact hπ'.1
  exact ⟨fun ℓ hℓ ↦ le_antisymm
    ((loomQ_antitone σ ε π (Nat.zero_le ℓ) hℓ).trans (loomQ_zero_le T π))
    (hqL ▸ loomQ_antitone σ ε π hℓ le_rfl), hskel_eq⟩

/-- Growth-step structure: if $q(\pi, \ell + 1) = q(\pi, \ell)$ and edge $\ell$ introduces a
fresh skeleton edge, then column $\ell + 1$ consists of $k$ distinct fresh quotient vertices. -/
theorem growth_step_props {k L ℓ : ℕ} [NeZero L] (hk : 1 ≤ k)
    {σ : Fin L → Equiv.Perm (Fin (2 * k))} {ε : Fin L → Bool}
    {π : Finpartition (Finset.univ : Finset (Fin k × Fin L))}
    (hℓ : ℓ < L) (hq : loomQ (stripHypergraph k L σ ε) π (ℓ + 1) =
      loomQ (stripHypergraph k L σ ε) π ℓ)
    (hnot : edgeSupport ((stripHypergraph k L σ ε).quotient π) ⟨ℓ, hℓ⟩ ∉
      prefixSkeletonEdges (stripHypergraph k L σ ε) π ℓ) :
    ∃ hlt : ℓ + 1 < L,
      Function.Injective (fun r : Fin k ↦ π.part (r, ⟨ℓ + 1, hlt⟩)) ∧
      ∀ r : Fin k, (⟨π.part (r, ⟨ℓ + 1, hlt⟩), π.part_mem.2 (Finset.mem_univ _)⟩ : π.parts) ∉
        prefixQuotVerts π ℓ := by
  set T := stripHypergraph k L σ ε
  rw [loomQ_def, loomQ_def, prefixSkeletonEdges_succ_eq_insert T π hℓ,
    Finset.card_insert_of_notMem hnot, Nat.cast_add, Nat.cast_one] at hq
  have hVcard : (prefixQuotVerts π (ℓ + 1)).card = (prefixQuotVerts π ℓ).card + k := by
    exact_mod_cast (show ((prefixQuotVerts π (ℓ + 1)).card : ℤ) =
      (prefixQuotVerts π ℓ).card + k by nlinarith)
  have hlt : ℓ + 1 < L := by
    by_contra hge
    rw [prefixQuotVerts_eq_univ_of_sub_one_le π (ℓ := ℓ + 1) (by omega),
      prefixQuotVerts_eq_univ_of_sub_one_le π (ℓ := ℓ) (by omega)] at hVcard; omega
  let col : Finset π.parts :=
    Finset.univ.image (fun r : Fin k ↦ ⟨π.part (r, ⟨ℓ + 1, hlt⟩), π.part_mem.2 (Finset.mem_univ _)⟩)
  have hunion : prefixQuotVerts π (ℓ + 1) = prefixQuotVerts π ℓ ∪ col := by
    rw [prefixQuotVerts_def, prefixVerts_succ_eq hlt, Finset.image_union, ← prefixQuotVerts_def,
      Finset.image_image]; rfl
  have hcol_le : col.card ≤ k := Finset.card_image_le.trans (by simp)
  have hu_le := Finset.card_union_add_card_inter (prefixQuotVerts π ℓ) col
  rw [← hunion, hVcard] at hu_le
  have hcol_eq : col.card = k := by omega
  have hdisj : Disjoint (prefixQuotVerts π ℓ) col :=
    Finset.disjoint_iff_inter_eq_empty.2 (Finset.card_eq_zero.1 (by omega))
  exact ⟨hlt, fun r₁ r₂ hr ↦ (Finset.card_image_iff.1 (hcol_eq.trans (Fintype.card_fin k).symm))
      (mem_univ r₁) (mem_univ r₂) (Subtype.ext hr),
    fun r hr ↦ Finset.disjoint_left.1 hdisj hr (Finset.mem_image.2 ⟨r, mem_univ r, rfl⟩)⟩

/-- Every contributing partition ($k \ge 1$) has a backtrack step $b \in \mathrm{Fin}\,L$ with
$0 < b$ whose skeleton edge already appeared strictly earlier. -/
theorem exists_backtrack_of_isContributingPartition {k L : ℕ} [NeZero L] (hk : 1 ≤ k)
    {σ : Fin L → Equiv.Perm (Fin (2 * k))} {ε : Fin L → Bool}
    {π : Finpartition (Finset.univ : Finset (Fin k × Fin L))}
    (hπ : IsContributingPartition (stripHypergraph k L σ ε) π) :
    ∃ b : Fin L, 0 < b.val ∧
      edgeSupport ((stripHypergraph k L σ ε).quotient π) b ∈
        prefixSkeletonEdges (stripHypergraph k L σ ε) π b.val := by
  have ⟨_, h2L, _, _⟩ := even_length_of_isContributingPartition hπ
  have ⟨hq, _⟩ := loomQ_eq_zero_of_isContributingPartition hk hπ
  refine ⟨⟨L - 1, by omega⟩, by simp; omega, ?_⟩
  by_contra hnot
  obtain ⟨hlt, _, _⟩ := growth_step_props hk (ℓ := L - 1) (by omega)
    (by rw [show L - 1 + 1 = L by omega, hq L le_rfl, hq (L - 1) (by omega)]) hnot
  omega

/-- Minimal backtrack index $b \in \mathrm{Fin}\,L$ ($b \ge 1$) of a contributing partition. -/
noncomputable def firstBacktrack {k L : ℕ} [NeZero L] (hk : 1 ≤ k)
    (σ : Fin L → Equiv.Perm (Fin (2 * k))) (ε : Fin L → Bool)
    (π : Finpartition (Finset.univ : Finset (Fin k × Fin L)))
    (hπ : IsContributingPartition (stripHypergraph k L σ ε) π) : Fin L := by
  classical
  exact ((Finset.univ : Finset (Fin L)).filter fun b ↦
    0 < b.val ∧ edgeSupport ((stripHypergraph k L σ ε).quotient π) b ∈
      prefixSkeletonEdges (stripHypergraph k L σ ε) π b.val).min'
    (by obtain ⟨b, h1, h2⟩ := exists_backtrack_of_isContributingPartition hk hπ
        exact ⟨b, Finset.mem_filter.2 ⟨mem_univ b, h1, h2⟩⟩)

/-- Specification of `firstBacktrack`: $0 < b$, edge $b$ is a backtrack step, and every earlier
edge $c < b$ is a growth step. -/
theorem firstBacktrack_spec {k L : ℕ} [NeZero L] (hk : 1 ≤ k)
    {σ : Fin L → Equiv.Perm (Fin (2 * k))} {ε : Fin L → Bool}
    {π : Finpartition (Finset.univ : Finset (Fin k × Fin L))}
    (hπ : IsContributingPartition (stripHypergraph k L σ ε) π) :
    let b := firstBacktrack hk σ ε π hπ
    0 < b.val ∧
      edgeSupport ((stripHypergraph k L σ ε).quotient π) b ∈
        prefixSkeletonEdges (stripHypergraph k L σ ε) π b.val ∧
      ∀ c : Fin L, c.val < b.val →
        edgeSupport ((stripHypergraph k L σ ε).quotient π) c ∉
          prefixSkeletonEdges (stripHypergraph k L σ ε) π c.val := by
  classical
  let S := (Finset.univ : Finset (Fin L)).filter fun b ↦
    0 < b.val ∧ edgeSupport ((stripHypergraph k L σ ε).quotient π) b ∈
      prefixSkeletonEdges (stripHypergraph k L σ ε) π b.val
  have hmem := Finset.mem_filter.1 (S.min'_mem
    (by obtain ⟨b, h1, h2⟩ := exists_backtrack_of_isContributingPartition hk hπ
        exact ⟨b, Finset.mem_filter.2 ⟨mem_univ b, h1, h2⟩⟩))
  change 0 < (S.min' _).val ∧
      edgeSupport ((stripHypergraph k L σ ε).quotient π) (S.min' _) ∈
        prefixSkeletonEdges (stripHypergraph k L σ ε) π (S.min' _).val ∧
      ∀ c : Fin L, c.val < (S.min' _).val →
        edgeSupport ((stripHypergraph k L σ ε).quotient π) c ∉
          prefixSkeletonEdges (stripHypergraph k L σ ε) π c.val
  refine ⟨hmem.2.1, hmem.2.2, fun c hc hcmem ↦ ?_⟩
  by_cases hc0 : c.val = 0
  · rw [hc0, prefixSkeletonEdges_zero] at hcmem; exact Finset.notMem_empty _ hcmem
  · exact not_lt_of_ge (Finset.min'_le S c
      (Finset.mem_filter.2 ⟨mem_univ c, Nat.pos_of_ne_zero hc0, hcmem⟩)) hc

end ContributingAndBacktrack

end Papers.arxiv_2307_11439
