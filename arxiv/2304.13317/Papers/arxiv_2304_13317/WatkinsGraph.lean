module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Agelos Georgakopoulos, Alex Wendland, "A
   study of 2-ended graphs via harmonic functions", arXiv:2304.13317,
   https://arxiv.org/abs/2304.13317v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Agelos Georgakopoulos and Alex Wendland, "A study of 2-ended graphs via harmonic functions",
arXiv:2304.13317 (v1), https://arxiv.org/abs/2304.13317v1. Original paper copyright (c) 2023
Agelos Georgakopoulos and Alex Wendland, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2304_13317/README.md.
-/

public import PaperLib.GroupTheory.AsymptoticRigidity.Trofimov.HarmonicSpace
public import PaperLib.GroupTheory.FiniteSimpleGroup.PrimitiveSocle
public import PaperLib.GroupTheory.GeometricGroupTheory.GraphBicombing

/-!
# A Cubic Two-Ended Vertex-Transitive Graph, Harmonic Coordinates, and Bi-Cayley Action

Construction and structural analysis of the cubic $2$-ended vertex-transitive graph `watkinsGraph`
on $\mathbb{Z} \times \mathbb{Z}/10\mathbb{Z}$, its explicit Lipschitz
harmonic coordinate separating intra-layer and inter-layer edges, its generating automorphisms
$\sigma, \tau$ and layer-rigidity properties, Sabidussi's regularity characterization of Cayley
graphs, and $n$-Cayley / bi-Cayley graphs.

## Main declarations

- `SimpleGraph.watkinsGraph`, `SimpleGraph.watkinsGraph_adj`,
  `SimpleGraph.instLocallyFiniteWatkinsGraph`, `SimpleGraph.isRegularOfDegree_three_watkinsGraph`,
  `SimpleGraph.connected_watkinsGraph`, `SimpleGraph.watkinsLayer`,
  `SimpleGraph.watkinsLayerPartition`, `SimpleGraph.isQuasiIsometric_watkinsGraph_real`,
  `SimpleGraph.endCount_watkinsGraph`, `SimpleGraph.watkinsHarmonic`,
  `SimpleGraph.isHarmonic_watkinsHarmonic`,
  `SimpleGraph.abs_sub_watkinsHarmonic_eq_third_or_two_thirds`,
  `SimpleGraph.fst_eq_iff_abs_sub_watkinsHarmonic_eq_third`,
  `SimpleGraph.isLipschitzFunc_watkinsHarmonic`,
  `SimpleGraph.watkinsHarmonic_mem_lipschitzHarmonic`.
- `SimpleGraph.watkinsSigma`, `SimpleGraph.watkinsTau`, `SimpleGraph.watkinsSubgroup`,
  `SimpleGraph.isPretransitive_watkinsSubgroup`, `SimpleGraph.isVertexTransitive_watkinsGraph`,
  `SimpleGraph.watkinsReflection_zero_apply`, `SimpleGraph.not_isRegular_watkinsSubgroup`,
  `SimpleGraph.eq_of_eqOn_watkinsLayer`, `SimpleGraph.mem_watkinsSubgroup_of_map_layer`,
  `SimpleGraph.preserves_watkinsLayer_of_map_layer`,
  `SimpleGraph.image_mem_watkinsLayerPartition_of_map_layer`.
- `SimpleGraph.IsCayleyGraph`, `SimpleGraph.exists_isRegular_of_mulCayley_iso`,
  `SimpleGraph.isCayleyGraph_iff_exists_isRegular`, `SimpleGraph.IsNCayley`,
  `SimpleGraph.IsBiCayley`, `SimpleGraph.isCayleyGraph_iff_isNCayley_one`,
  `SimpleGraph.isBiCayley_watkinsGraph`.

## Source correspondence

- `2-ended.tex`: `\label{sec Watkins}` (`2-ended.tex:401-427`),
  Sabidussi's criterion (`2-ended.tex:429`), `\label{not-regular}` (`2-ended.tex:431-442`),
  `\label{fix-one-cycle}` (`2-ended.tex:447-453`), and `\label{sec open}` (`2-ended.tex:576`).

## Formalization Notes

None.
-/

public section

open Set Finset BigOperators

namespace Papers.arxiv_2304_13317
open SimpleGraph

/-! ### 1. Construction, Cubic Regularity, Quasi-Isometry to $\mathbb{R}$, and Two Ends -/

section Construction

private lemma zmod10_add_one_ne_self : ∀ k : ZMod 10, k + 1 ≠ k := by decide
private lemma zmod10_sub_one_ne_add_one : ∀ k : ZMod 10, k - 1 ≠ k + 1 := by decide
private lemma zmod10_two_ne_zero : (2 : ZMod 10) ≠ 0 := by decide
private lemma zmod10_odd_add_one : ∀ k : ZMod 10, Odd (k + 1).val ↔ ¬ Odd k.val := by decide
private lemma zmod10_odd_sub_one : ∀ k : ZMod 10, Odd (k - 1).val ↔ ¬ Odd k.val := by decide
private lemma zmod10_odd_iff_not_odd_add_one : ∀ k : ZMod 10, Odd k.val ↔ ¬ Odd (k + 1).val := by
  decide
private lemma zmod10_odd_iff_not_odd_sub_one : ∀ k : ZMod 10, Odd k.val ↔ ¬ Odd (k - 1).val := by
  decide
private lemma zmod10_not_odd_two_mul : ∀ k : ZMod 10, ¬ Odd (2 * k).val := by decide
private lemma zmod10_odd_three_mul_add_five : ∀ {k : ZMod 10}, ¬ Odd k.val →
    Odd (3 * k + 5).val := by decide
private lemma zmod10_six_mul_add_five_of_odd : ∀ {k : ZMod 10}, Odd k.val → 6 * k + 5 = k := by
  decide
private lemma zmod10_two_mul_three_add_five_of_not_odd : ∀ {k : ZMod 10}, ¬ Odd k.val →
    2 * (3 * k + 5) = k := by decide
private lemma exists_interLayer_iff_odd (k₁ k₂ : ZMod 10) :
    (∃ m : ZMod 10, k₁ = 2 * m + 1 ∧ k₂ = 4 * m + 2) ↔ Odd k₁.val ∧ k₂ = 2 * k₁ :=
  ⟨fun ⟨m, hm₁, hm₂⟩ ↦ hm₁ ▸ hm₂ ▸ ⟨(by decide : ∀ m : ZMod 10, Odd (2 * m + 1).val) m, by ring⟩,
    fun ⟨hk₁, hk₂⟩ ↦ hk₂ ▸ (by decide : ∀ k : ZMod 10, Odd k.val →
      ∃ m : ZMod 10, k = 2 * m + 1 ∧ 2 * k = 4 * m + 2) k₁ hk₁⟩
private lemma exists_interLayer_iff_not_odd (k₁ k₂ : ZMod 10) :
    (∃ m : ZMod 10, k₁ = 2 * m + 1 ∧ k₂ = 4 * m + 2) ↔ ¬ Odd k₂.val ∧ k₁ = 3 * k₂ + 5 := by
  rw [exists_interLayer_iff_odd]
  exact ⟨fun ⟨hk₁, hk₂⟩ ↦ hk₂ ▸
      ⟨zmod10_not_odd_two_mul k₁, (zmod10_six_mul_add_five_of_odd hk₁).symm.trans (by ring)⟩,
    fun ⟨hk₂, hk₁⟩ ↦ hk₁ ▸
      ⟨zmod10_odd_three_mul_add_five hk₂, (zmod10_two_mul_three_add_five_of_not_odd hk₂).symm⟩⟩

/-- The cubic $2$-ended vertex-transitive graph $\Gamma$ on
$\mathbb{Z} \times \mathbb{Z}/10\mathbb{Z}$ whose intra-layer edges form $10$-cycles
$(n, k) \sim (n, k + 1)$ and whose inter-layer edges join $(n, 2m + 1)$ to $(n + 1, 4m + 2)$ for
$n \in \mathbb{Z}$ and $m \in \mathbb{Z}/10\mathbb{Z}$. -/
@[expose] def watkinsGraph : SimpleGraph (ℤ × ZMod 10) where
  Adj u v :=
    (u.1 = v.1 ∧ (v.2 = u.2 + 1 ∨ u.2 = v.2 + 1)) ∨
      (v.1 = u.1 + 1 ∧ ∃ m : ZMod 10, u.2 = 2 * m + 1 ∧ v.2 = 4 * m + 2) ∨
      (u.1 = v.1 + 1 ∧ ∃ m : ZMod 10, v.2 = 2 * m + 1 ∧ u.2 = 4 * m + 2)
  symm := ⟨fun
    | _, _, .inl ⟨h1, .inl h2⟩ => .inl ⟨h1.symm, .inr h2⟩
    | _, _, .inl ⟨h1, .inr h2⟩ => .inl ⟨h1.symm, .inl h2⟩
    | _, _, .inr (.inl h2) => .inr (.inr h2)
    | _, _, .inr (.inr h3) => .inr (.inl h3)⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨_, h2 | h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
    · exact zmod10_add_one_ne_self u.2 h2.symm
    · exact zmod10_add_one_ne_self u.2 h2.symm
    · omega
    · omega⟩
theorem watkinsGraph_def : watkinsGraph =
    { Adj := fun u v ↦ (u.1 = v.1 ∧ (v.2 = u.2 + 1 ∨ u.2 = v.2 + 1)) ∨
        (v.1 = u.1 + 1 ∧ ∃ m : ZMod 10, u.2 = 2 * m + 1 ∧ v.2 = 4 * m + 2) ∨
        (u.1 = v.1 + 1 ∧ ∃ m : ZMod 10, v.2 = 2 * m + 1 ∧ u.2 = 4 * m + 2)
      symm := watkinsGraph.symm, loopless := watkinsGraph.loopless } := rfl
@[simp, grind =] theorem watkinsGraph_adj (u v : ℤ × ZMod 10) : watkinsGraph.Adj u v ↔
    (u.1 = v.1 ∧ (v.2 = u.2 + 1 ∨ u.2 = v.2 + 1)) ∨
      (v.1 = u.1 + 1 ∧ ∃ m : ZMod 10, u.2 = 2 * m + 1 ∧ v.2 = 4 * m + 2) ∨
      (u.1 = v.1 + 1 ∧ ∃ m : ZMod 10, v.2 = 2 * m + 1 ∧ u.2 = 4 * m + 2) := Iff.rfl
private def watkinsCross (v : ℤ × ZMod 10) : ℤ × ZMod 10 :=
  if Odd v.2.val then (v.1 + 1, 2 * v.2) else (v.1 - 1, 3 * v.2 + 5)
private lemma watkinsCross_involutive (v : ℤ × ZMod 10) : watkinsCross (watkinsCross v) = v := by
  rcases v with ⟨n, k⟩; by_cases hk : Odd k.val
  · rw [show watkinsCross (n, k) = (n + 1, 2 * k) by simp [watkinsCross, hk]]
    simp only [watkinsCross, zmod10_not_odd_two_mul k, ↓reduceIte]
    exact Prod.ext (by omega) ((by ring : 3 * (2 * k) + 5 = 6 * k + 5).trans
      (zmod10_six_mul_add_five_of_odd hk))
  · rw [show watkinsCross (n, k) = (n - 1, 3 * k + 5) by simp [watkinsCross, hk]]
    simp only [watkinsCross, zmod10_odd_three_mul_add_five hk, ↓reduceIte]
    exact Prod.ext (by omega) (zmod10_two_mul_three_add_five_of_not_odd hk)
private lemma watkinsCross_injective : Function.Injective watkinsCross :=
  Function.Involutive.injective watkinsCross_involutive
private lemma watkinsCross_fst_ne (v : ℤ × ZMod 10) : (watkinsCross v).1 ≠ v.1 := by
  dsimp only [watkinsCross]; split_ifs <;> omega
private lemma watkinsGraph_adj_iff_neighbors (u v : ℤ × ZMod 10) :
    watkinsGraph.Adj u v ↔ v = (u.1, u.2 - 1) ∨ v = (u.1, u.2 + 1) ∨ v = watkinsCross u := by
  rw [watkinsGraph_adj, exists_interLayer_iff_odd, exists_interLayer_iff_not_odd]
  rcases u with ⟨n₁, k₁⟩; rcases v with ⟨n₂, k₂⟩; dsimp only
  constructor
  · rintro (⟨rfl, rfl | rfl⟩ | ⟨rfl, hk₁, rfl⟩ | ⟨h1, hk₁, rfl⟩)
    · exact .inr (.inl rfl)
    · exact .inl (Prod.ext rfl (by ring))
    · exact .inr (.inr (by simp [watkinsCross, hk₁]))
    · refine .inr (.inr ?_)
      simp only [watkinsCross, hk₁, ↓reduceIte]; exact Prod.ext (by omega) rfl
  · rintro (h | h | h)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact .inl ⟨rfl, .inr (by ring)⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact .inl ⟨rfl, .inl rfl⟩
    · dsimp only [watkinsCross] at h; split_ifs at h with hk₁ <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      · exact .inr (.inl ⟨rfl, hk₁, rfl⟩)
      · exact .inr (.inr ⟨by omega, hk₁, rfl⟩)

/-- Decidable adjacency relation on `SimpleGraph.watkinsGraph`. -/
instance instDecidableRelWatkinsGraphAdj : DecidableRel watkinsGraph.Adj := fun u v ↦
  decidable_of_iff
    (v = (u.1, u.2 - 1) ∨ v = (u.1, u.2 + 1) ∨
      v = if Odd u.2.val then (u.1 + 1, 2 * u.2) else (u.1 - 1, 3 * u.2 + 5))
    (by exact (watkinsGraph_adj_iff_neighbors u v).symm)
/-- Local finiteness of `SimpleGraph.watkinsGraph`, with explicit $3$-element neighbor finsets. -/
instance instLocallyFiniteWatkinsGraph : watkinsGraph.LocallyFinite := fun u ↦
  Fintype.ofFinset
    {(u.1, u.2 - 1), (u.1, u.2 + 1),
      if Odd u.2.val then (u.1 + 1, 2 * u.2) else (u.1 - 1, 3 * u.2 + 5)}
    (by intro v; rw [mem_neighborSet, watkinsGraph_adj_iff_neighbors]; simp [watkinsCross])
private lemma neighborFinset_watkinsGraph (u : ℤ × ZMod 10) :
    watkinsGraph.neighborFinset u = {(u.1, u.2 - 1), (u.1, u.2 + 1), watkinsCross u} := by
  ext v; rw [mem_neighborFinset, watkinsGraph_adj_iff_neighbors]; simp
/-- `SimpleGraph.watkinsGraph` is cubic ($3$-regular). -/
theorem isRegularOfDegree_three_watkinsGraph : watkinsGraph.IsRegularOfDegree 3 := fun u ↦ by
  rw [← card_neighborFinset_eq_degree, neighborFinset_watkinsGraph]
  have h12 : (u.1, u.2 - 1) ≠ (u.1, u.2 + 1) := fun h ↦
    zmod10_sub_one_ne_add_one u.2 (Prod.mk.inj h).2
  have hne : ∀ c : ZMod 10, (u.1, c) ≠ watkinsCross u := fun _ h ↦
    watkinsCross_fst_ne u (congrArg Prod.fst h).symm
  rw [Finset.card_insert_of_notMem (by simp [h12, hne]),
    Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton]

private lemma exists_walk_add_nat (n : ℤ) (k : ZMod 10) :
    ∀ m : ℕ, ∃ p : watkinsGraph.Walk (n, k) (n, k + m), p.length = m
  | 0 => ⟨Walk.nil.copy rfl (by simp), by simp⟩
  | m + 1 => by
    obtain ⟨p, hp⟩ := exists_walk_add_nat n (k + 1) m
    have hadj : watkinsGraph.Adj (n, k) (n, k + 1) :=
      (watkinsGraph_adj _ _).mpr (.inl ⟨rfl, .inl rfl⟩)
    exact ⟨(Walk.cons hadj p).copy rfl (Prod.ext rfl (by push_cast; ring)), by simp [hp]⟩
private lemma exists_intraLayer_walk_le_five (n : ℤ) (k₁ k₂ : ZMod 10) :
    ∃ p : watkinsGraph.Walk (n, k₁) (n, k₂), p.length ≤ 5 := by
  by_cases hle : (k₂ - k₁).val ≤ 5
  · obtain ⟨p, hp⟩ := exists_walk_add_nat n k₁ (k₂ - k₁).val
    exact ⟨p.copy rfl (Prod.ext rfl (by simp)), by rw [Walk.length_copy, hp]; exact hle⟩
  · obtain ⟨p, hp⟩ := exists_walk_add_nat n k₂ (k₁ - k₂).val
    refine ⟨p.reverse.copy (Prod.ext rfl (by simp)) rfl, ?_⟩
    rw [Walk.length_copy, Walk.length_reverse, hp]
    simpa only [neg_sub] using (by decide : ∀ d : ZMod 10, 5 < d.val → (-d).val ≤ 5)
      (k₂ - k₁) (Nat.lt_of_not_ge hle)
private lemma exists_step_up_walk (n : ℤ) :
    ∀ t : ℕ, ∃ p : watkinsGraph.Walk (n, 1) (n + t, 1), p.length = 2 * t
  | 0 => ⟨Walk.nil.copy rfl (by simp), by simp⟩
  | t + 1 => by
    obtain ⟨p, hp⟩ := exists_step_up_walk (n + 1) t
    have h1 : watkinsGraph.Adj (n, 1) (n + 1, 2) :=
      (watkinsGraph_adj (n, 1) (n + 1, 2)).mpr (.inr (.inl ⟨rfl, 0, rfl, rfl⟩))
    have h2 : watkinsGraph.Adj (n + 1, 2) (n + 1, 1) :=
      (watkinsGraph_adj (n + 1, 2) (n + 1, 1)).mpr (.inl ⟨rfl, .inr rfl⟩)
    exact ⟨(Walk.cons h1 (Walk.cons h2 p)).copy rfl (Prod.ext (by omega) rfl),
      by rw [Walk.length_copy, Walk.length_cons, Walk.length_cons, hp]; omega⟩
private lemma exists_walk_le_linear (u v : ℤ × ZMod 10) :
    ∃ p : watkinsGraph.Walk u v, p.length ≤ 2 * (u.1 - v.1).natAbs + 10 := by
  have hup : ∀ (n₁ : ℤ) (t : ℕ) (k₁ k₂ : ZMod 10),
      ∃ p : watkinsGraph.Walk (n₁, k₁) (n₁ + t, k₂), p.length ≤ 2 * t + 10 := fun n₁ t k₁ k₂ ↦ by
    obtain ⟨p₁, hp₁⟩ := exists_intraLayer_walk_le_five n₁ k₁ 1
    obtain ⟨p₂, hp₂⟩ := exists_step_up_walk n₁ t
    obtain ⟨p₃, hp₃⟩ := exists_intraLayer_walk_le_five (n₁ + t) 1 k₂
    exact ⟨(p₁.append p₂).append p₃, by rw [Walk.length_append, Walk.length_append, hp₂]; omega⟩
  rcases u with ⟨n₁, k₁⟩; rcases v with ⟨n₂, k₂⟩; rcases le_total n₁ n₂ with hle | hle
  · obtain ⟨p, hp⟩ := hup n₁ (n₂ - n₁).toNat k₁ k₂
    exact ⟨p.copy rfl (Prod.ext (by omega) rfl), by rw [Walk.length_copy]; omega⟩
  · obtain ⟨p, hp⟩ := hup n₂ (n₁ - n₂).toNat k₂ k₁
    exact ⟨p.reverse.copy (Prod.ext (by omega) rfl) rfl,
      by rw [Walk.length_copy, Walk.length_reverse]; omega⟩

/-- `SimpleGraph.watkinsGraph` is connected. -/
theorem connected_watkinsGraph : watkinsGraph.Connected where
  preconnected u v := let ⟨p, _⟩ := exists_walk_le_linear u v; ⟨p⟩
  nonempty := ⟨(0, 0)⟩
/-- `Fact` instance recording connectedness of `SimpleGraph.watkinsGraph` for its edge-path metric
space `watkinsGraph.WithGraphDist`. -/
instance instFactConnectedWatkinsGraph : Fact watkinsGraph.Connected := ⟨connected_watkinsGraph⟩
private lemma natAbs_fst_sub_le_walk_length :
    ∀ {u v : ℤ × ZMod 10} (p : watkinsGraph.Walk u v), (u.1 - v.1).natAbs ≤ p.length
  | _, _, .nil => by simp
  | u, _, .cons (v := w) hadj q => by
    have hstep : (u.1 - w.1).natAbs ≤ 1 := by
      rcases (watkinsGraph_adj u w).mp hadj with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
    have ih := natAbs_fst_sub_le_walk_length q; rw [Walk.length_cons]; omega
private lemma real_abs_sub_eq_natAbs (a b : ℤ) :
    |(a : ℝ) - (b : ℝ)| = ((a - b).natAbs : ℝ) := by
  rcases le_total b a with h | h
  · have hz : (((a - b).natAbs : ℕ) : ℤ) = a - b := by omega
    have hr : ((a - b).natAbs : ℝ) = (a : ℝ) - (b : ℝ) := by
      simpa only [Int.cast_natCast, Int.cast_sub] using congrArg (Int.cast : ℤ → ℝ) hz
    rw [hr, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
  · have hz : (((a - b).natAbs : ℕ) : ℤ) = b - a := by omega
    have hr : ((a - b).natAbs : ℝ) = (b : ℝ) - (a : ℝ) := by
      simpa only [Int.cast_natCast, Int.cast_sub] using congrArg (Int.cast : ℤ → ℝ) hz
    rw [_root_.abs_sub_comm, hr, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]

/-- The $n$-th horizontal $10$-cycle layer $L_n = \{(n, k) \mid k \in \mathbb{Z}/10\mathbb{Z}\}$ of
`SimpleGraph.watkinsGraph`. -/
@[expose] def watkinsLayer (n : ℤ) : Set (ℤ × ZMod 10) := {v | v.1 = n}
theorem watkinsLayer_def (n : ℤ) : watkinsLayer n = {v | v.1 = n} := rfl
@[simp, grind =] theorem mem_watkinsLayer_iff {n : ℤ} {v : ℤ × ZMod 10} :
    v ∈ watkinsLayer n ↔ v.1 = n := Iff.rfl
/-- The partition $\mathcal{C} = \{L_n \mid n \in \mathbb{Z}\}$ of the vertex set of
`SimpleGraph.watkinsGraph` into horizontal $10$-cycles. -/
@[expose] def watkinsLayerPartition : Set (Set (ℤ × ZMod 10)) := Set.range watkinsLayer
theorem watkinsLayerPartition_def : watkinsLayerPartition = Set.range watkinsLayer := rfl
@[simp, grind =] theorem mem_watkinsLayerPartition_iff {C : Set (ℤ × ZMod 10)} :
    C ∈ watkinsLayerPartition ↔ ∃ n : ℤ, watkinsLayer n = C := Iff.rfl
/-- The edge-path metric space `watkinsGraph.WithGraphDist` is quasi-isometric to $\mathbb{R}$ via
the layer projection $(n, k) \mapsto (n : \mathbb{R})$. -/
theorem isQuasiIsometric_watkinsGraph_real :
    Metric.IsQuasiIsometric watkinsGraph.WithGraphDist ℝ := by
  let f : watkinsGraph.WithGraphDist → ℝ := fun x ↦ (x.toVert.1 : ℝ)
  have hf : Metric.IsQuasiIsometry 2 10 f := by
    rw [Metric.isQuasiIsometry_iff, Metric.isQuasiIsometricEmbedding_iff]
    refine ⟨⟨by norm_num, by norm_num, fun x y ↦ ?_⟩, fun r ↦ ⟨.ofVert (⌊r⌋, 0), ?_⟩⟩
    · rw [dist_withGraphDist, realDist_def, Real.dist_eq,
        real_abs_sub_eq_natAbs x.toVert.1 y.toVert.1]
      obtain ⟨p₁, hp₁⟩ := connected_watkinsGraph.exists_walk_length_eq_dist x.toVert y.toVert
      obtain ⟨p₂, hp₂⟩ := exists_walk_le_linear x.toVert y.toVert
      have hlo : ((x.toVert.1 - y.toVert.1).natAbs : ℝ) ≤
          (watkinsGraph.dist x.toVert y.toVert : ℝ) :=
        Nat.cast_le.mpr (hp₁ ▸ natAbs_fst_sub_le_walk_length p₁)
      have hhi : (watkinsGraph.dist x.toVert y.toVert : ℝ) ≤
          2 * ((x.toVert.1 - y.toVert.1).natAbs : ℝ) + 10 := by
        exact_mod_cast (watkinsGraph.dist_le p₂).trans hp₂
      constructor <;> linarith
    · dsimp only [f]; rw [Real.dist_eq, abs_sub_le_iff]
      have h1 : (⌊r⌋ : ℝ) ≤ r := Int.floor_le r
      have h2 : r ≤ (⌊r⌋ : ℝ) + 1 := (Int.lt_floor_add_one r).le
      constructor <;> linarith
  exact hf.isQuasiIsometric
/-- `SimpleGraph.watkinsGraph` is $2$-ended (`watkinsGraph.endCount = 2`). -/
theorem endCount_watkinsGraph : watkinsGraph.endCount = 2 := by
  have : Fact (hasse ℤ).Connected := ⟨isTree_hasse_int.connected⟩
  let e : (hasse ℤ).WithGraphDist ≃ᵢ ℤ :=
    { toFun := WithGraphDist.toVert, invFun := WithGraphDist.ofVert
      left_inv := WithGraphDist.ofVert_toVert, right_inv := WithGraphDist.toVert_ofVert
      isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
        rw [dist_withGraphDist, realDist_def, dist_hasse_int, Int.dist_eq, real_abs_sub_eq_natAbs] }
  exact (endCount_eq_of_isQuasiIsometric (isQuasiIsometric_watkinsGraph_real.trans
    (e.isQuasiIsometric.trans Metric.isQuasiIsometric_int_real).symm)).trans endCount_hasse_int

end Construction

/-! ### 2. Explicit Lipschitz Harmonic Function Separating Intra-Layer and Inter-Layer Edges -/

section Harmonic

/-- Explicit Lipschitz harmonic coordinate on `SimpleGraph.watkinsGraph` taking value $n + 1/6$ at
odd cycle residues and $n - 1/6$ at even cycle residues in layer $L_n$. -/
@[expose] noncomputable def watkinsHarmonic (v : ℤ × ZMod 10) : ℝ :=
  (v.1 : ℝ) + if Odd v.2.val then (1 / 6 : ℝ) else -(1 / 6 : ℝ)
theorem watkinsHarmonic_def (v : ℤ × ZMod 10) :
    watkinsHarmonic v = (v.1 : ℝ) + if Odd v.2.val then (1 / 6 : ℝ) else -(1 / 6 : ℝ) := rfl
@[simp, grind =] theorem watkinsHarmonic_apply (n : ℤ) (k : ZMod 10) :
    watkinsHarmonic (n, k) = (n : ℝ) + if Odd k.val then (1 / 6 : ℝ) else -(1 / 6 : ℝ) := rfl

/-- `SimpleGraph.watkinsHarmonic` is harmonic on `SimpleGraph.watkinsGraph`. -/
theorem isHarmonic_watkinsHarmonic : watkinsGraph.IsHarmonic watkinsHarmonic := by
  rintro ⟨n, k⟩
  rw [isRegularOfDegree_three_watkinsGraph (n, k), neighborFinset_watkinsGraph]
  have h12 : (n, k - 1) ≠ (n, k + 1) := fun h ↦ zmod10_sub_one_ne_add_one k (Prod.mk.inj h).2
  have hne : ∀ c : ZMod 10, (n, c) ≠ watkinsCross (n, k) := fun _ h ↦
    watkinsCross_fst_ne (n, k) (congrArg Prod.fst h).symm
  rw [Finset.sum_insert (by simp [h12, hne]),
    Finset.sum_insert (by simp [hne]), Finset.sum_singleton]
  dsimp only [watkinsCross]; by_cases hk : Odd k.val
  · simp only [watkinsHarmonic_apply, hk, (zmod10_odd_iff_not_odd_sub_one k).mp hk,
      (zmod10_odd_iff_not_odd_add_one k).mp hk, zmod10_not_odd_two_mul k, ↓reduceIte,
      Int.cast_add, Int.cast_one, Nat.cast_ofNat]; ring
  · simp only [watkinsHarmonic_apply, hk, (zmod10_odd_sub_one k).mpr hk,
      (zmod10_odd_add_one k).mpr hk, zmod10_odd_three_mul_add_five hk, ↓reduceIte,
      Int.cast_sub, Int.cast_one, Nat.cast_ofNat]; ring

/-- Dichotomy of edge differences of `SimpleGraph.watkinsHarmonic`: every edge of
`SimpleGraph.watkinsGraph` has `|watkinsHarmonic u - watkinsHarmonic v| = 1 / 3` when intra-layer
(`u.1 = v.1`) and `2 / 3` when inter-layer (`u.1 ≠ v.1`). -/
theorem abs_sub_watkinsHarmonic_eq_third_or_two_thirds {u v : ℤ × ZMod 10}
    (hadj : watkinsGraph.Adj u v) :
    (u.1 = v.1 ∧ |watkinsHarmonic u - watkinsHarmonic v| = 1 / 3) ∨
      (u.1 ≠ v.1 ∧ |watkinsHarmonic u - watkinsHarmonic v| = 2 / 3) := by
  have hopp : ∀ (n : ℤ) (k₁ k₂ : ZMod 10), (Odd k₁.val ↔ ¬ Odd k₂.val) →
      |watkinsHarmonic (n, k₁) - watkinsHarmonic (n, k₂)| = 1 / 3 := fun n k₁ k₂ hiff ↦ by
    by_cases hk : Odd k₁.val
    · simp only [watkinsHarmonic_apply, hk, hiff.mp hk, ↓reduceIte]; norm_num
    · have hk₂ : Odd k₂.val := Classical.byContradiction fun hnk₂ ↦ hk (hiff.mpr hnk₂)
      simp only [watkinsHarmonic_apply, hk, hk₂, ↓reduceIte]; norm_num
  rcases u with ⟨n, k₁⟩
  rcases (watkinsGraph_adj_iff_neighbors (n, k₁) v).mp hadj with rfl | rfl | rfl
  · exact .inl ⟨rfl, hopp n k₁ (k₁ - 1) (zmod10_odd_iff_not_odd_sub_one k₁)⟩
  · exact .inl ⟨rfl, hopp n k₁ (k₁ + 1) (zmod10_odd_iff_not_odd_add_one k₁)⟩
  · refine .inr ⟨(watkinsCross_fst_ne (n, k₁)).symm, ?_⟩
    dsimp only [watkinsCross]; split_ifs with hk
    · simp only [watkinsHarmonic_apply, hk, zmod10_not_odd_two_mul k₁, ↓reduceIte,
        Int.cast_add, Int.cast_one]
      rw [show (n : ℝ) + 1 / 6 - (↑n + 1 + -(1 / 6)) = -(2 / 3) by ring]; norm_num
    · simp only [watkinsHarmonic_apply, hk, zmod10_odd_three_mul_add_five hk, ↓reduceIte,
        Int.cast_sub, Int.cast_one]
      rw [show (n : ℝ) + -(1 / 6) - (↑n - 1 + 1 / 6) = 2 / 3 by ring]; norm_num

/-- Along any intra-layer edge (`u.1 = v.1`) of `SimpleGraph.watkinsGraph`,
`|watkinsHarmonic u - watkinsHarmonic v| = 1 / 3`. -/
theorem abs_sub_watkinsHarmonic_of_adj_of_fst_eq {u v : ℤ × ZMod 10}
    (hadj : watkinsGraph.Adj u v) (h : u.1 = v.1) :
    |watkinsHarmonic u - watkinsHarmonic v| = 1 / 3 :=
  (abs_sub_watkinsHarmonic_eq_third_or_two_thirds hadj).elim And.right fun ⟨hne, _⟩ ↦ absurd h hne
/-- Along any inter-layer edge (`u.1 ≠ v.1`) of `SimpleGraph.watkinsGraph`,
`|watkinsHarmonic u - watkinsHarmonic v| = 2 / 3`. -/
theorem abs_sub_watkinsHarmonic_of_adj_of_fst_ne {u v : ℤ × ZMod 10}
    (hadj : watkinsGraph.Adj u v) (h : u.1 ≠ v.1) :
    |watkinsHarmonic u - watkinsHarmonic v| = 2 / 3 :=
  (abs_sub_watkinsHarmonic_eq_third_or_two_thirds hadj).elim (fun ⟨heq, _⟩ ↦ absurd heq h) And.right
/-- For adjacent vertices `u, v` in `SimpleGraph.watkinsGraph`, `u` and `v` lie in the same layer
if and only if `|watkinsHarmonic u - watkinsHarmonic v| = 1 / 3`. -/
theorem fst_eq_iff_abs_sub_watkinsHarmonic_eq_third {u v : ℤ × ZMod 10}
    (hadj : watkinsGraph.Adj u v) :
    u.1 = v.1 ↔ |watkinsHarmonic u - watkinsHarmonic v| = 1 / 3 := by
  rcases abs_sub_watkinsHarmonic_eq_third_or_two_thirds hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨fun _ ↦ h2, fun _ ↦ h1⟩
  · exact ⟨fun h ↦ absurd h h1, fun h ↦ by rw [h2] at h; norm_num at h⟩
/-- `SimpleGraph.watkinsHarmonic` is Lipschitz on `SimpleGraph.watkinsGraph` (with edge constant
$2 / 3$). -/
theorem isLipschitzFunc_watkinsHarmonic : watkinsGraph.IsLipschitzFunc watkinsHarmonic := by
  refine ⟨2 / 3, by norm_num, fun u v hadj ↦ ?_⟩
  rcases abs_sub_watkinsHarmonic_eq_third_or_two_thirds hadj with ⟨_, h⟩ | ⟨_, h⟩
  · rw [h]; norm_num
  · exact h.le
/-- `SimpleGraph.watkinsHarmonic` belongs to `SimpleGraph.LipschitzHarmonic watkinsGraph`. -/
theorem watkinsHarmonic_mem_lipschitzHarmonic :
    watkinsHarmonic ∈ LipschitzHarmonic watkinsGraph :=
  ⟨isHarmonic_watkinsHarmonic, isLipschitzFunc_watkinsHarmonic⟩

end Harmonic

/-! ### 3. Automorphisms $\sigma, \tau$, Vertex-Transitivity, Non-Regularity, and Layer Rigidity -/

section AutomorphismsAndClaims

/-- The vertical shift automorphism $\sigma(n, k) = (n + 1, k)$ of `SimpleGraph.watkinsGraph`. -/
@[expose] def watkinsSigma : watkinsGraph ≃g watkinsGraph where
  toFun v := (v.1 + 1, v.2)
  invFun v := (v.1 - 1, v.2)
  left_inv v := by ext <;> simp
  right_inv v := by ext <;> simp
  map_rel_iff' {u v} := by
    simp only [Equiv.coe_fn_mk, watkinsGraph_adj]
    constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
      [exact .inl ⟨by omega, h2⟩; exact .inr (.inl ⟨by omega, h2⟩);
       exact .inr (.inr ⟨by omega, h2⟩); exact .inl ⟨by omega, h2⟩;
       exact .inr (.inl ⟨by omega, h2⟩); exact .inr (.inr ⟨by omega, h2⟩)]
theorem watkinsSigma_def : watkinsSigma.toEquiv =
    { toFun := fun v ↦ (v.1 + 1, v.2), invFun := fun v ↦ (v.1 - 1, v.2)
      left_inv := watkinsSigma.left_inv, right_inv := watkinsSigma.right_inv } := rfl
@[simp, grind =] theorem watkinsSigma_apply (n : ℤ) (k : ZMod 10) :
    watkinsSigma (n, k) = (n + 1, k) := rfl
@[simp, grind =] theorem watkinsSigma_symm_apply (n : ℤ) (k : ZMod 10) :
    watkinsSigma.symm (n, k) = (n - 1, k) := rfl
@[simp] theorem watkinsSigma_inv_apply (n : ℤ) (k : ZMod 10) :
    (watkinsSigma⁻¹ : watkinsGraph ≃g watkinsGraph) (n, k) = (n - 1, k) := rfl
/-- Integer powers of `SimpleGraph.watkinsSigma` shift the layer index by $m$. -/
@[simp, grind =] theorem watkinsSigma_zpow_apply (m n : ℤ) (k : ZMod 10) :
    (watkinsSigma ^ m) (n, k) = (n + m, k) := by
  induction m using Int.induction_on generalizing n with
  | zero => simp
  | succ i ih =>
    rw [zpow_add_one, RelIso.mul_apply, watkinsSigma_apply, ih]; exact Prod.ext (by omega) rfl
  | pred i ih =>
    rw [zpow_sub_one, RelIso.mul_apply, watkinsSigma_inv_apply, ih]; exact Prod.ext (by omega) rfl

private def mod4Fin (n : ℤ) : Fin 4 := ⟨(n % 4).toNat, by omega⟩
private lemma mod4Fin_add_one (n : ℤ) : mod4Fin (n + 1) = mod4Fin n + 1 :=
  Fin.ext (by change ((n + 1) % 4).toNat = ((n % 4).toNat + 1) % 4; omega)
private lemma mod4Fin_neg (n : ℤ) : mod4Fin (-n) = -mod4Fin n := by
  refine Fin.ext (Eq.trans ?_
    ((by decide : ∀ i : Fin 4, (4 - i.val) % 4 = (-i).val) (mod4Fin n)))
  change ((-n) % 4).toNat = (4 - (n % 4).toNat) % 4; omega
private lemma mod4If_eq {α : Type*} (n : ℤ) (a₀ a₁ a₂ a₃ : α) :
    (if n % 4 = 0 then a₀ else if n % 4 = 1 then a₁ else if n % 4 = 2 then a₂ else a₃) =
      match mod4Fin n with | ⟨0, _⟩ => a₀ | ⟨1, _⟩ => a₁ | ⟨2, _⟩ => a₂ | ⟨3, _⟩ => a₃ := by
  rcases (show n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 by omega) with h | h | h | h
  · rw [show mod4Fin n = ⟨0, by omega⟩ from Fin.ext (by simp [mod4Fin, h])]; simp [h]
  · rw [show mod4Fin n = ⟨1, by omega⟩ from Fin.ext (by simp [mod4Fin, h])]; simp [h]
  · rw [show mod4Fin n = ⟨2, by omega⟩ from Fin.ext (by simp [mod4Fin, h])]; simp [h]
  · have h0 : n % 4 ≠ 0 := by omega
    have h1 : n % 4 ≠ 1 := by omega
    have h2 : n % 4 ≠ 2 := by omega
    rw [show mod4Fin n = ⟨3, by omega⟩ from Fin.ext (by simp [mod4Fin, h])]; simp [h0, h1, h2]
private def tauCoord (i : Fin 4) (k : ZMod 10) : ZMod 10 :=
  match i with | ⟨0, _⟩ => k + 1 | ⟨1, _⟩ => 3 - k | ⟨2, _⟩ => k + 9 | ⟨3, _⟩ => 7 - k
private def tauInvCoord (i : Fin 4) (k : ZMod 10) : ZMod 10 :=
  match i with | ⟨0, _⟩ => k - 1 | ⟨1, _⟩ => 7 - k | ⟨2, _⟩ => k + 1 | ⟨3, _⟩ => 3 - k
private lemma tauInvCoord_neg_tauCoord :
    ∀ (i : Fin 4) (k : ZMod 10), tauInvCoord (-i) (tauCoord i k) = k := by decide
private lemma tauCoord_neg_tauInvCoord :
    ∀ (i : Fin 4) (k : ZMod 10), tauCoord (-i) (tauInvCoord i k) = k := by decide
private lemma tauCoord_neg_tauCoord :
    ∀ (i : Fin 4) (k : ZMod 10), tauCoord (-i) (tauCoord i k) = k + 2 * 2 ^ i.val := by decide
private lemma tauCoord_adj_intra : ∀ (i : Fin 4) (k : ZMod 10),
    tauCoord i (k + 1) = tauCoord i k + 1 ∨ tauCoord i k = tauCoord i (k + 1) + 1 := by decide
private lemma tauCoord_adj_inter : ∀ (i : Fin 4) {k : ZMod 10}, Odd k.val →
    Odd (tauCoord (i + 1) (2 * k)).val ∧ tauCoord i k = 2 * tauCoord (i + 1) (2 * k) := by decide
private lemma tauInvCoord_adj_intra : ∀ (i : Fin 4) (k : ZMod 10),
    tauInvCoord i (k + 1) = tauInvCoord i k + 1 ∨
      tauInvCoord i k = tauInvCoord i (k + 1) + 1 := by decide
private lemma tauInvCoord_adj_inter : ∀ (i : Fin 4) {k : ZMod 10}, Odd k.val →
    Odd (tauInvCoord (i + 1) (2 * k)).val ∧
      tauInvCoord i k = 2 * tauInvCoord (i + 1) (2 * k) := by decide
private def watkinsTauFun (v : ℤ × ZMod 10) : ℤ × ZMod 10 :=
  if v.1 % 4 = 0 then (-v.1, v.2 + 1) else if v.1 % 4 = 1 then (-v.1, 3 - v.2)
  else if v.1 % 4 = 2 then (-v.1, v.2 + 9) else (-v.1, 7 - v.2)
private def watkinsTauInvFun (v : ℤ × ZMod 10) : ℤ × ZMod 10 :=
  if v.1 % 4 = 0 then (-v.1, v.2 - 1) else if v.1 % 4 = 1 then (-v.1, 7 - v.2)
  else if v.1 % 4 = 2 then (-v.1, v.2 + 1) else (-v.1, 3 - v.2)
private lemma watkinsTauFun_eq_tauCoord (n : ℤ) (k : ZMod 10) :
    watkinsTauFun (n, k) = (-n, tauCoord (mod4Fin n) k) := by
  dsimp only [watkinsTauFun, tauCoord]; rw [mod4If_eq]; generalize mod4Fin n = i
  match i with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
private lemma watkinsTauInvFun_eq_tauInvCoord (n : ℤ) (k : ZMod 10) :
    watkinsTauInvFun (n, k) = (-n, tauInvCoord (mod4Fin n) k) := by
  dsimp only [watkinsTauInvFun, tauInvCoord]; rw [mod4If_eq]; generalize mod4Fin n = i
  match i with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
private lemma watkinsTauInvFun_watkinsTauFun (v : ℤ × ZMod 10) :
    watkinsTauInvFun (watkinsTauFun v) = v := by
  rcases v with ⟨n, k⟩
  rw [watkinsTauFun_eq_tauCoord, watkinsTauInvFun_eq_tauInvCoord, neg_neg, mod4Fin_neg,
    tauInvCoord_neg_tauCoord]
private lemma watkinsTauFun_watkinsTauInvFun (v : ℤ × ZMod 10) :
    watkinsTauFun (watkinsTauInvFun v) = v := by
  rcases v with ⟨n, k⟩
  rw [watkinsTauInvFun_eq_tauInvCoord, watkinsTauFun_eq_tauCoord, neg_neg, mod4Fin_neg,
    tauCoord_neg_tauInvCoord]
private lemma map_adj_of_mod4Coord {c : Fin 4 → ZMod 10 → ZMod 10}
    (hintra : ∀ (i : Fin 4) (k : ZMod 10), c i (k + 1) = c i k + 1 ∨ c i k = c i (k + 1) + 1)
    (hinter : ∀ (i : Fin 4) {k : ZMod 10}, Odd k.val →
      Odd (c (i + 1) (2 * k)).val ∧ c i k = 2 * c (i + 1) (2 * k))
    {u v : ℤ × ZMod 10} (hadj : watkinsGraph.Adj u v) :
    watkinsGraph.Adj (-u.1, c (mod4Fin u.1) u.2) (-v.1, c (mod4Fin v.1) v.2) := by
  have hcross : ∀ (n : ℤ) (k₁ k₂ : ZMod 10), (∃ m : ZMod 10, k₁ = 2 * m + 1 ∧ k₂ = 4 * m + 2) →
      watkinsGraph.Adj (-n, c (mod4Fin n) k₁) (-(n + 1), c (mod4Fin (n + 1)) k₂) := by
    intro n k₁ k₂ h; obtain ⟨hk₁, rfl⟩ := (exists_interLayer_iff_odd k₁ k₂).mp h
    rw [mod4Fin_add_one, watkinsGraph_adj]
    exact .inr (.inr ⟨by omega, (exists_interLayer_iff_odd _ _).mpr (hinter (mod4Fin n) hk₁)⟩)
  rcases u with ⟨n₁, k₁⟩; rcases v with ⟨n₂, k₂⟩
  rw [watkinsGraph_adj] at hadj; dsimp only at hadj ⊢
  rcases hadj with ⟨rfl, rfl | rfl⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · exact (watkinsGraph_adj _ _).mpr (.inl ⟨rfl, hintra (mod4Fin n₁) k₁⟩)
  · exact (watkinsGraph_adj _ _).mpr (.inl ⟨rfl, (hintra (mod4Fin n₁) k₂).symm⟩)
  · exact hcross n₁ k₁ k₂ h
  · exact (hcross n₂ k₂ k₁ h).symm

/-- The layer-flipping automorphism $\tau$ of `SimpleGraph.watkinsGraph` sending $(n, k)$ to
$(-n, k + 1)$, $(-n, 3 - k)$, $(-n, k + 9)$, or $(-n, 7 - k)$ according as $n \equiv 0, 1, 2, 3
\pmod 4$. -/
@[expose] def watkinsTau : watkinsGraph ≃g watkinsGraph where
  toFun v :=
    if v.1 % 4 = 0 then (-v.1, v.2 + 1) else if v.1 % 4 = 1 then (-v.1, 3 - v.2)
    else if v.1 % 4 = 2 then (-v.1, v.2 + 9) else (-v.1, 7 - v.2)
  invFun v :=
    if v.1 % 4 = 0 then (-v.1, v.2 - 1) else if v.1 % 4 = 1 then (-v.1, 7 - v.2)
    else if v.1 % 4 = 2 then (-v.1, v.2 + 1) else (-v.1, 3 - v.2)
  left_inv v := by exact watkinsTauInvFun_watkinsTauFun v
  right_inv v := by exact watkinsTauFun_watkinsTauInvFun v
  map_rel_iff' {u v} := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h' : watkinsGraph.Adj (watkinsTauInvFun (watkinsTauFun u))
          (watkinsTauInvFun (watkinsTauFun v)) := by
        rw [watkinsTauInvFun_eq_tauInvCoord, watkinsTauInvFun_eq_tauInvCoord]
        exact map_adj_of_mod4Coord tauInvCoord_adj_intra tauInvCoord_adj_inter h
      rwa [watkinsTauInvFun_watkinsTauFun, watkinsTauInvFun_watkinsTauFun] at h'
    · change watkinsGraph.Adj (watkinsTauFun u) (watkinsTauFun v)
      rw [watkinsTauFun_eq_tauCoord, watkinsTauFun_eq_tauCoord]
      exact map_adj_of_mod4Coord tauCoord_adj_intra tauCoord_adj_inter h
theorem watkinsTau_def (v : ℤ × ZMod 10) : watkinsTau v =
    if v.1 % 4 = 0 then (-v.1, v.2 + 1) else if v.1 % 4 = 1 then (-v.1, 3 - v.2)
    else if v.1 % 4 = 2 then (-v.1, v.2 + 9) else (-v.1, 7 - v.2) := rfl
@[simp, grind =] theorem watkinsTau_apply (n : ℤ) (k : ZMod 10) : watkinsTau (n, k) =
    if n % 4 = 0 then (-n, k + 1) else if n % 4 = 1 then (-n, 3 - k)
    else if n % 4 = 2 then (-n, k + 9) else (-n, 7 - k) := rfl
@[simp, grind =] theorem watkinsTau_symm_apply (n : ℤ) (k : ZMod 10) : watkinsTau.symm (n, k) =
    if n % 4 = 0 then (-n, k - 1) else if n % 4 = 1 then (-n, 7 - k)
    else if n % 4 = 2 then (-n, k + 1) else (-n, 3 - k) := rfl
private lemma watkinsTau_zero_apply (k : ZMod 10) : watkinsTau (0, k) = (0, k + 1) := rfl
@[simp] theorem watkinsTau_inv_zero_apply (k : ZMod 10) :
    (watkinsTau⁻¹ : watkinsGraph ≃g watkinsGraph) (0, k) = (0, k - 1) := rfl
/-- Integer powers of `SimpleGraph.watkinsTau` rotate the $0$-th layer $L_0$ by $m$ positions. -/
@[simp, grind =] theorem watkinsTau_zpow_zero_apply (m : ℤ) (k : ZMod 10) :
    (watkinsTau ^ m) (0, k) = (0, k + m) := by
  induction m using Int.induction_on generalizing k with
  | zero => simp
  | succ i ih =>
    rw [zpow_add_one, RelIso.mul_apply, watkinsTau_zero_apply, ih]
    exact Prod.ext rfl (by simp only [Int.cast_add, Int.cast_one]; ring)
  | pred i ih =>
    rw [zpow_sub_one, RelIso.mul_apply, watkinsTau_inv_zero_apply, ih]
    exact Prod.ext rfl (by simp only [Int.cast_sub, Int.cast_one]; ring)

/-- The subgroup $G = \langle \sigma, \tau \rangle \le \mathrm{Aut}(\Gamma)$ generated by
`SimpleGraph.watkinsSigma` and `SimpleGraph.watkinsTau`. -/
@[expose] def watkinsSubgroup : Subgroup (watkinsGraph ≃g watkinsGraph) :=
  Subgroup.closure {watkinsSigma, watkinsTau}
theorem watkinsSubgroup_def :
    watkinsSubgroup = Subgroup.closure {watkinsSigma, watkinsTau} := rfl
/-- `SimpleGraph.watkinsSigma` belongs to `SimpleGraph.watkinsSubgroup`. -/
theorem watkinsSigma_mem_watkinsSubgroup : watkinsSigma ∈ watkinsSubgroup :=
  Subgroup.subset_closure (by simp)
/-- `SimpleGraph.watkinsTau` belongs to `SimpleGraph.watkinsSubgroup`. -/
theorem watkinsTau_mem_watkinsSubgroup : watkinsTau ∈ watkinsSubgroup :=
  Subgroup.subset_closure (by simp)

/-- `SimpleGraph.watkinsSubgroup` acts transitively on the vertex set of
`SimpleGraph.watkinsGraph`. -/
theorem isPretransitive_watkinsSubgroup :
    MulAction.IsPretransitive watkinsSubgroup (ℤ × ZMod 10) where
  exists_smul_eq := by
    rintro ⟨n, k⟩ ⟨n', k'⟩
    let m : ℤ := ((k' - k).val : ℤ)
    let g : watkinsGraph ≃g watkinsGraph :=
      watkinsSigma ^ n' * watkinsTau ^ m * watkinsSigma ^ (-n)
    refine ⟨⟨g, mul_mem (mul_mem (zpow_mem watkinsSigma_mem_watkinsSubgroup n')
      (zpow_mem watkinsTau_mem_watkinsSubgroup m))
      (zpow_mem watkinsSigma_mem_watkinsSubgroup (-n))⟩, ?_⟩
    change g (n, k) = (n', k')
    simp only [g, m, RelIso.mul_apply, watkinsSigma_zpow_apply, add_neg_cancel,
      watkinsTau_zpow_zero_apply, zero_add, Int.cast_natCast, ZMod.natCast_zmod_val, add_sub_cancel]
/-- `SimpleGraph.watkinsGraph` is vertex-transitive. -/
theorem isVertexTransitive_watkinsGraph : watkinsGraph.IsVertexTransitive := fun u v ↦ by
  have := isPretransitive_watkinsSubgroup
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq watkinsSubgroup u v; exact ⟨g.1, hg⟩
/-- The word $\tau^{-3} \sigma \tau \sigma$ reflects the $0$-th layer via
$(0, k) \mapsto (0, -k)$. -/
theorem watkinsReflection_zero_apply (k : ZMod 10) :
    (watkinsTau⁻¹ ^ 3 * watkinsSigma * watkinsTau * watkinsSigma) (0, k) = (0, -k) := by
  have hpow : (watkinsTau⁻¹ : watkinsGraph ≃g watkinsGraph) ^ (3 : ℕ) =
      watkinsTau ^ (-3 : ℤ) := by rw [← zpow_natCast, inv_zpow, ← zpow_neg]; rfl
  have ht1 : watkinsTau (1, k) = (-1, 3 - k) := rfl
  rw [hpow]; simp only [RelIso.mul_apply, watkinsSigma_apply, zero_add, ht1, neg_add_cancel,
    watkinsTau_zpow_zero_apply]
  exact Prod.ext rfl (by dsimp only; ring)
/-- `SimpleGraph.watkinsSubgroup` does not act regularly on the vertex set of
`SimpleGraph.watkinsGraph` (the reflection $\tau^{-3}\sigma\tau\sigma$ fixes $(0, 0)$ while moving
$(0, 1)$ to $(0, 9)$). -/
theorem not_isRegular_watkinsSubgroup :
    ¬ MulAction.IsRegular watkinsSubgroup (ℤ × ZMod 10) := by
  intro hreg
  let ρ : watkinsGraph ≃g watkinsGraph :=
    watkinsTau⁻¹ ^ 3 * watkinsSigma * watkinsTau * watkinsSigma
  have hρ_mem : ρ ∈ watkinsSubgroup :=
    mul_mem (mul_mem (mul_mem (pow_mem (inv_mem watkinsTau_mem_watkinsSubgroup) 3)
      watkinsSigma_mem_watkinsSubgroup) watkinsTau_mem_watkinsSubgroup)
      watkinsSigma_mem_watkinsSubgroup
  have hfix : (⟨ρ, hρ_mem⟩ : watkinsSubgroup) • ((0 : ℤ), (0 : ZMod 10)) = (0, 0) := by
    change ρ (0, 0) = (0, 0); simpa [ρ] using watkinsReflection_zero_apply 0
  have heq1 : (⟨ρ, hρ_mem⟩ : watkinsSubgroup) = 1 :=
    (MulAction.isSemiregular_iff_eq_one_of_smul_eq watkinsSubgroup _).mp
      hreg.isSemiregular _ (0, 0) hfix
  have hmove : ρ (0, 1) = (0, 9) :=
    (watkinsReflection_zero_apply 1).trans (Prod.ext rfl (by decide))
  have hid : ρ (0, 1) = (0, 1) := congrArg (fun g : watkinsSubgroup ↦ g.1 (0, 1)) heq1
  rw [hmove] at hid; exact absurd (Prod.mk.inj hid).2 (by decide)

private lemma eq_of_adj_sub_one_and_adj_add_one {n : ℤ} {k : ZMod 10} {w : ℤ × ZMod 10}
    (h1 : watkinsGraph.Adj (n, k - 1) w) (h2 : watkinsGraph.Adj (n, k + 1) w) : w = (n, k) := by
  rcases (watkinsGraph_adj_iff_neighbors (n, k - 1) w).mp h1 with rfl | h1' | rfl
  · rcases (watkinsGraph_adj_iff_neighbors (n, k + 1) (n, k - 1 - 1)).mp h2 with h2' | h2' | h2'
    · exact absurd (by linear_combination -(Prod.mk.inj h2').2) zmod10_two_ne_zero
    · exact absurd (show (4 : ZMod 10) = 0 by linear_combination -(Prod.mk.inj h2').2) (by decide)
    · exact absurd (congrArg Prod.fst h2').symm (watkinsCross_fst_ne _)
  · exact h1'.trans (Prod.ext rfl (by ring))
  · rcases (watkinsGraph_adj_iff_neighbors (n, k + 1) (watkinsCross (n, k - 1))).mp h2 with
      h2' | h2' | h2'
    · exact absurd (congrArg Prod.fst h2') (watkinsCross_fst_ne _)
    · exact absurd (congrArg Prod.fst h2') (watkinsCross_fst_ne _)
    · exact absurd (Prod.mk.inj (watkinsCross_injective h2')).2 (zmod10_sub_one_ne_add_one k)
private lemma fixes_cross_of_fixes_layer {ψ : watkinsGraph ≃g watkinsGraph} {n : ℤ}
    (hψ : ∀ k : ZMod 10, ψ (n, k) = (n, k)) (k : ZMod 10) :
    ψ (watkinsCross (n, k)) = watkinsCross (n, k) := by
  have hadj : watkinsGraph.Adj (ψ (n, k)) (ψ (watkinsCross (n, k))) :=
    ψ.map_rel_iff.mpr ((watkinsGraph_adj_iff_neighbors (n, k) _).mpr (.inr (.inr rfl)))
  rw [hψ k] at hadj
  rcases (watkinsGraph_adj_iff_neighbors (n, k) (ψ (watkinsCross (n, k)))).mp hadj with
    h1 | h2 | h3
  · rw [← hψ (k - 1)] at h1
    exact absurd (congrArg Prod.fst (ψ.injective h1)) (watkinsCross_fst_ne (n, k))
  · rw [← hψ (k + 1)] at h2
    exact absurd (congrArg Prod.fst (ψ.injective h2)) (watkinsCross_fst_ne (n, k))
  · exact h3
private lemma fixes_of_neighbors_fixed {ψ : watkinsGraph ≃g watkinsGraph} {m : ℤ} {k : ZMod 10}
    (hsub : ψ (m, k - 1) = (m, k - 1)) (hadd : ψ (m, k + 1) = (m, k + 1)) : ψ (m, k) = (m, k) := by
  have h1 := ψ.map_rel_iff.mpr
    ((watkinsGraph_adj (m, k - 1) (m, k)).mpr (.inl ⟨rfl, .inl (by ring)⟩))
  have h2 := ψ.map_rel_iff.mpr
    ((watkinsGraph_adj (m, k + 1) (m, k)).mpr (.inl ⟨rfl, .inr (by ring)⟩))
  rw [hsub] at h1; rw [hadd] at h2; exact eq_of_adj_sub_one_and_adj_add_one h1 h2
private lemma fixes_succ_of_fixes_layer {ψ : watkinsGraph ≃g watkinsGraph} {n : ℤ}
    (hψ : ∀ k : ZMod 10, ψ (n, k) = (n, k)) (k : ZMod 10) : ψ (n + 1, k) = (n + 1, k) := by
  have heven : ∀ x : ZMod 10, ¬ Odd x.val → ψ (n + 1, x) = (n + 1, x) := fun x hx ↦ by
    have hinv := watkinsCross_involutive (n + 1, x)
    dsimp only [watkinsCross] at hinv; simp only [hx, ↓reduceIte, add_sub_cancel_right] at hinv
    exact hinv ▸ fixes_cross_of_fixes_layer hψ (3 * x + 5)
  by_cases hk : Odd k.val
  · exact fixes_of_neighbors_fixed (heven (k - 1) ((zmod10_odd_iff_not_odd_sub_one k).mp hk))
      (heven (k + 1) ((zmod10_odd_iff_not_odd_add_one k).mp hk))
  · exact heven k hk
private lemma fixes_pred_of_fixes_layer {ψ : watkinsGraph ≃g watkinsGraph} {n : ℤ}
    (hψ : ∀ k : ZMod 10, ψ (n, k) = (n, k)) (k : ZMod 10) : ψ (n - 1, k) = (n - 1, k) := by
  have hodd : ∀ x : ZMod 10, Odd x.val → ψ (n - 1, x) = (n - 1, x) := fun x hx ↦ by
    have hinv := watkinsCross_involutive (n - 1, x)
    dsimp only [watkinsCross] at hinv; simp only [hx, ↓reduceIte, sub_add_cancel] at hinv
    exact hinv ▸ fixes_cross_of_fixes_layer hψ (2 * x)
  by_cases hk : Odd k.val
  · exact hodd k hk
  · exact fixes_of_neighbors_fixed (hodd (k - 1) ((zmod10_odd_sub_one k).mpr hk))
      (hodd (k + 1) ((zmod10_odd_add_one k).mpr hk))

/-- If two automorphisms $\varphi, \chi \in \mathrm{Aut}(\Gamma)$ agree on every vertex of a single
layer `watkinsLayer a`, then $\varphi = \chi$. -/
theorem eq_of_eqOn_watkinsLayer {φ χ : watkinsGraph ≃g watkinsGraph} {a : ℤ}
    (h : ∀ x ∈ watkinsLayer a, φ x = χ x) : φ = χ := by
  let ψ : watkinsGraph ≃g watkinsGraph := χ⁻¹ * φ
  have hψ_a : ∀ k : ZMod 10, ψ (a, k) = (a, k) := fun k ↦ by
    change χ.symm (φ (a, k)) = (a, k); rw [h (a, k) rfl, χ.symm_apply_apply]
  have hψ_all : ∀ m : ℤ, ∀ k : ZMod 10, ψ (a + m, k) = (a + m, k) := fun m ↦ by
    induction m using Int.induction_on with
    | zero => simpa using hψ_a
    | succ i ih =>
      exact fun k ↦ (show a + ((i : ℤ) + 1) = (a + i) + 1 by omega) ▸ fixes_succ_of_fixes_layer ih k
    | pred i ih =>
      intro k
      exact (show a + (-(i : ℤ) - 1) = (a + -i) - 1 by omega) ▸ fixes_pred_of_fixes_layer ih k
  refine RelIso.ext fun ⟨n, k⟩ ↦ ?_
  have hn : ψ (n, k) = (n, k) := by simpa [add_sub_cancel] using hψ_all (n - a) k
  change χ.symm (φ (n, k)) = (n, k) at hn; simpa using congrArg χ hn

private lemma c10_aut_formula {g : ZMod 10 → ZMod 10} (hinj : Function.Injective g)
    (hadj : ∀ k : ZMod 10, g (k + 1) = g k + 1 ∨ g (k + 1) = g k - 1) :
    (∀ k : ZMod 10, g k = g 0 + k) ∨ (∀ k : ZMod 10, g k = g 0 - k) := by
  let step : ZMod 10 → ZMod 10 := fun k ↦ g (k + 1) - g k
  have hstep_val : ∀ k : ZMod 10, step k = 1 ∨ step k = -1 := fun k ↦
    (hadj k).imp (fun h ↦ by dsimp [step]; linear_combination h)
      (fun h ↦ by dsimp [step]; linear_combination h)
  have hstep_const : ∀ k : ZMod 10, step (k + 1) = step k := fun k ↦ by
    have hno_cancel : step k + step (k + 1) ≠ 0 := fun hsum ↦ by
      have heq : g (k + 1 + 1) = g k := by dsimp [step] at hsum; linear_combination hsum
      exact zmod10_two_ne_zero (by linear_combination hinj heq)
    rcases hstep_val k with hk | hk <;> rcases hstep_val (k + 1) with hk1 | hk1
    · rw [hk, hk1]
    · exact absurd (by rw [hk, hk1]; ring) hno_cancel
    · exact absurd (by rw [hk, hk1]; ring) hno_cancel
    · rw [hk, hk1]
  have hstep_nat : ∀ m : ℕ, step m = step 0 := fun m ↦ by
    induction m with | zero => simp | succ m ih => rw [Nat.cast_succ, hstep_const, ih]
  have hnat : ∀ m : ℕ, g m = g 0 + (m : ZMod 10) * step 0 := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have hs := hstep_nat m; dsimp only [step] at hs
      rw [Nat.cast_succ]; linear_combination hs + ih
  rcases hstep_val 0 with h1 | hneg1
  · exact .inl fun k ↦ by simpa [h1] using hnat k.val
  · refine .inr fun k ↦ ?_
    have hk := hnat k.val; rw [ZMod.natCast_zmod_val, hneg1] at hk; linear_combination hk

/-- Every automorphism $\varphi \in \mathrm{Aut}(\Gamma)$ mapping some layer `watkinsLayer a` onto
some layer `watkinsLayer b` belongs to `SimpleGraph.watkinsSubgroup`. -/
theorem mem_watkinsSubgroup_of_map_layer {φ : watkinsGraph ≃g watkinsGraph} {a b : ℤ}
    (hφ : φ '' watkinsLayer a = watkinsLayer b) : φ ∈ watkinsSubgroup := by
  let g : ZMod 10 → ZMod 10 := fun k ↦ (φ (a, k)).2
  have hfg : ∀ k : ZMod 10, φ (a, k) = (b, g k) := fun k ↦ by
    have hin : φ (a, k) ∈ φ '' watkinsLayer a := ⟨(a, k), rfl, rfl⟩
    rw [hφ, mem_watkinsLayer_iff] at hin; exact Prod.ext hin rfl
  have hinj : Function.Injective g := fun k₁ k₂ heq ↦
    (Prod.mk.inj (φ.injective ((hfg k₁).trans (heq ▸ (hfg k₂).symm)))).2
  have hadj : ∀ k : ZMod 10, g (k + 1) = g k + 1 ∨ g (k + 1) = g k - 1 := fun k ↦ by
    have ha := φ.map_rel_iff.mpr ((watkinsGraph_adj (a, k) (a, k + 1)).mpr (.inl ⟨rfl, .inl rfl⟩))
    rw [hfg k, hfg (k + 1)] at ha
    rcases (watkinsGraph_adj (b, g k) (b, g (k + 1))).mp ha with ⟨_, h1 | h1⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
    · exact .inl h1
    · exact .inr (by linear_combination -h1)
    · omega
    · omega
  let m₀ : ℤ := ((g 0).val : ℤ)
  have hσb := zpow_mem watkinsSigma_mem_watkinsSubgroup b
  have hτm := zpow_mem watkinsTau_mem_watkinsSubgroup m₀
  have hσa := zpow_mem watkinsSigma_mem_watkinsSubgroup (-a)
  rcases c10_aut_formula hinj hadj with hpos | hneg
  · let χ := watkinsSigma ^ b * watkinsTau ^ m₀ * watkinsSigma ^ (-a)
    have heq : φ = χ := eq_of_eqOn_watkinsLayer (a := a) fun ⟨n, k⟩ hn ↦ by
      rw [mem_watkinsLayer_iff] at hn; dsimp only at hn; subst hn; rw [hfg k, hpos k]
      simp only [χ, m₀, RelIso.mul_apply, watkinsSigma_zpow_apply, add_neg_cancel,
        watkinsTau_zpow_zero_apply, zero_add, Int.cast_natCast, ZMod.natCast_zmod_val]
      exact Prod.ext rfl (add_comm _ _)
    exact heq ▸ mul_mem (mul_mem hσb hτm) hσa
  · let ρ := watkinsTau⁻¹ ^ 3 * watkinsSigma * watkinsTau * watkinsSigma
    have hρ0 : ∀ k : ZMod 10, ρ (0, k) = (0, -k) := watkinsReflection_zero_apply
    let χ := watkinsSigma ^ b * watkinsTau ^ m₀ * ρ * watkinsSigma ^ (-a)
    have hρ_mem : ρ ∈ watkinsSubgroup := mul_mem (mul_mem (mul_mem
      (pow_mem (inv_mem watkinsTau_mem_watkinsSubgroup) 3) watkinsSigma_mem_watkinsSubgroup)
      watkinsTau_mem_watkinsSubgroup) watkinsSigma_mem_watkinsSubgroup
    have heq : φ = χ := eq_of_eqOn_watkinsLayer (a := a) fun ⟨n, k⟩ hn ↦ by
      rw [mem_watkinsLayer_iff] at hn; dsimp only at hn; subst hn; rw [hfg k, hneg k]
      simp only [χ, m₀, RelIso.mul_apply, watkinsSigma_zpow_apply, add_neg_cancel, hρ0,
        watkinsTau_zpow_zero_apply, zero_add, Int.cast_natCast, ZMod.natCast_zmod_val]
      exact Prod.ext rfl (by ring)
    exact heq ▸ mul_mem (mul_mem (mul_mem hσb hτm) hρ_mem) hσa
private lemma image_watkinsLayer_of_mem_watkinsSubgroup {φ : watkinsGraph ≃g watkinsGraph}
    (hφ : φ ∈ watkinsSubgroup) : ∀ n : ℤ, ∃ m : ℤ, φ '' watkinsLayer n = watkinsLayer m := by
  induction hφ using Subgroup.closure_induction with
  | mem g hg =>
    intro n; rcases Set.mem_insert_iff.mp hg with rfl | hg'
    · refine ⟨n + 1, Set.ext fun ⟨n', k'⟩ ↦ ?_⟩
      change (n', k') ∈ watkinsSigma.toEquiv '' watkinsLayer n ↔ _
      rw [watkinsSigma.toEquiv.image_eq_preimage_symm]
      simp only [Set.mem_preimage, mem_watkinsLayer_iff]
      change (watkinsSigma.symm (n', k')).1 = n ↔ _; rw [watkinsSigma_symm_apply]; dsimp only; omega
    · rw [Set.mem_singleton_iff] at hg'; subst hg'; refine ⟨-n, Set.ext fun ⟨n', k'⟩ ↦ ?_⟩
      change (n', k') ∈ watkinsTau.toEquiv '' watkinsLayer n ↔ _
      rw [watkinsTau.toEquiv.image_eq_preimage_symm]
      simp only [Set.mem_preimage, mem_watkinsLayer_iff]
      change (watkinsTau.symm (n', k')).1 = n ↔ _
      rw [watkinsTau_symm_apply]; split_ifs <;> (dsimp only; omega)
  | one => exact fun n ↦ ⟨n, by simp⟩
  | mul g₁ g₂ _ _ ih₁ ih₂ =>
    intro n; obtain ⟨m₁, hm₁⟩ := ih₂ n; obtain ⟨m₂, hm₂⟩ := ih₁ m₁
    exact ⟨m₂, by rw [show ⇑(g₁ * g₂) = ⇑g₁ ∘ ⇑g₂ from rfl, Set.image_comp, hm₁, hm₂]⟩
  | inv g _ ih =>
    intro n; let m : ℤ := (g.symm (n, 0)).1; obtain ⟨m', hm'⟩ := ih m
    have hn : n = m' := by
      have hmem : (n, (0 : ZMod 10)) ∈ g '' watkinsLayer m :=
        ⟨g.symm (n, 0), rfl, g.apply_symm_apply (n, 0)⟩
      rwa [hm', mem_watkinsLayer_iff] at hmem
    subst hn; exact ⟨m, hm' ▸ g.toEquiv.symm_image_image (watkinsLayer m)⟩
/-- If $\varphi \in \mathrm{Aut}(\Gamma)$ maps some layer `watkinsLayer a` onto some layer
`watkinsLayer b`, then $\varphi$ maps every horizontal layer `watkinsLayer n` onto some horizontal
layer `watkinsLayer m`. -/
theorem preserves_watkinsLayer_of_map_layer {φ : watkinsGraph ≃g watkinsGraph} {a b : ℤ}
    (hφ : φ '' watkinsLayer a = watkinsLayer b) (n : ℤ) :
    ∃ m : ℤ, φ '' watkinsLayer n = watkinsLayer m :=
  image_watkinsLayer_of_mem_watkinsSubgroup (mem_watkinsSubgroup_of_map_layer hφ) n
/-- Any automorphism $\varphi \in \mathrm{Aut}(\Gamma)$ mapping `watkinsLayer a` onto
`watkinsLayer b` preserves the layer partition `SimpleGraph.watkinsLayerPartition`. -/
theorem image_mem_watkinsLayerPartition_of_map_layer {φ : watkinsGraph ≃g watkinsGraph} {a b : ℤ}
    (hφ : φ '' watkinsLayer a = watkinsLayer b) {C : Set (ℤ × ZMod 10)}
    (hC : C ∈ watkinsLayerPartition) : φ '' C ∈ watkinsLayerPartition := by
  obtain ⟨n, rfl⟩ := mem_watkinsLayerPartition_iff.mp hC
  obtain ⟨m, hm⟩ := preserves_watkinsLayer_of_map_layer hφ n; exact ⟨m, hm.symm⟩
end AutomorphismsAndClaims

/-! ### 4. Sabidussi's Theorem, $n$-Cayley Graphs, and Bi-Cayley Realization of $\Gamma$ -/

section SabidussiAndBiCayley
universe u w

/-- A simple graph `G` on `V : Type u` is a **Cayley graph** if it is isomorphic to
`SimpleGraph.mulCayley S` for some group `M : Type u` and connection subset `S : Set M`. -/
@[expose] def IsCayleyGraph {V : Type u} (G : SimpleGraph V) : Prop :=
  ∃ (M : Type u) (_ : Group M) (S : Set M), Nonempty (mulCayley S ≃g G)
theorem isCayleyGraph_def {V : Type u} (G : SimpleGraph V) :
    (IsCayleyGraph G) = ∃ (M : Type u) (_ : Group M) (S : Set M), Nonempty (mulCayley S ≃g G) := rfl
@[simp, grind =] theorem isCayleyGraph_iff {V : Type u} {G : SimpleGraph V} :
    (IsCayleyGraph G) ↔ ∃ (M : Type u) (_ : Group M) (S : Set M), Nonempty (mulCayley S ≃g G) :=
  Iff.rfl
private def mulCayleyLeftMulIso {M : Type w} [Group M] (S : Set M) (m : M) :
    mulCayley S ≃g mulCayley S :=
  { toFun := (m * ·), invFun := (m⁻¹ * ·), left_inv := inv_mul_cancel_left m
    right_inv := mul_inv_cancel_left m, map_rel_iff' := mulCayley_adj_mul_iff_right }
/-- Any graph isomorphic to a Cayley graph `SimpleGraph.mulCayley S` (for a group `M` in any
universe) admits a regular subgroup of graph automorphisms. -/
theorem exists_isRegular_of_mulCayley_iso {V : Type u} {M : Type w} [Group M] {G : SimpleGraph V}
    {S : Set M} (e : mulCayley S ≃g G) :
    ∃ R : Subgroup (G ≃g G), MulAction.IsRegular R V := by
  let φ : M →* (G ≃g G) :=
    { toFun := fun m ↦ e.comp ((mulCayleyLeftMulIso S m).comp e.symm)
      map_one' := by ext v; simp [mulCayleyLeftMulIso]
      map_mul' := fun m₁ m₂ ↦ by ext v; simp [mulCayleyLeftMulIso, mul_assoc] }
  have hφ_apply : ∀ (m : M) (v : V), φ m v = e (m * e.symm v) := fun _ _ ↦ rfl
  refine ⟨φ.range, (MulAction.isRegular_iff_existsUnique_smul φ.range V).mpr ⟨⟨e 1⟩, fun x y ↦ ?_⟩⟩
  let m₀ : M := e.symm y * (e.symm x)⁻¹
  refine ⟨⟨φ m₀, m₀, rfl⟩, by change φ m₀ x = y; rw [hφ_apply]; simp [m₀], ?_⟩
  rintro ⟨g, m, rfl⟩ hgx; change φ m x = y at hgx; rw [hφ_apply] at hgx
  have hm_eq : m = m₀ := eq_mul_inv_of_mul_eq (by simpa using congrArg e.symm hgx)
  subst hm_eq; rfl
/-- **Sabidussi's Theorem**: a simple graph `G` is isomorphic to a Cayley graph if and only if
$\mathrm{Aut}(G)$ contains a subgroup acting regularly on the vertex set. -/
theorem isCayleyGraph_iff_exists_isRegular {V : Type u} {G : SimpleGraph V} :
    (IsCayleyGraph G) ↔ ∃ R : Subgroup (G ≃g G), MulAction.IsRegular R V := by
  refine ⟨fun ⟨_, _, _, ⟨e⟩⟩ ↦ exists_isRegular_of_mulCayley_iso e, ?_⟩
  rintro ⟨R, hReg⟩; obtain ⟨v₀⟩ := hReg.nonempty
  let S : Set R := {g : R | G.Adj v₀ (g • v₀)}
  have hshift : ∀ a b : R, G.Adj (a • v₀) (b • v₀) ↔ a⁻¹ * b ∈ S := fun a b ↦ by
    have h1 : G.Adj ((a⁻¹ : R) • (a • v₀)) ((a⁻¹ : R) • (b • v₀)) ↔ G.Adj (a • v₀) (b • v₀) :=
      (a⁻¹ : R).1.map_rel_iff
    rw [inv_smul_smul, ← mul_smul] at h1; exact h1.symm
  refine ⟨R, inferInstance, S, ⟨{ toEquiv := hReg.orbitEquiv v₀, map_rel_iff' := fun {a b} ↦ ?_ }⟩⟩
  simp only [MulAction.IsRegular.orbitEquiv_apply, mulCayley_adj]
  exact ⟨fun hadj ↦ ⟨fun heq ↦ hadj.ne (congrArg (· • v₀) heq), .inl ((hshift a b).mp hadj)⟩,
    fun ⟨_, hmem⟩ ↦ hmem.elim (hshift a b).mpr fun h2 ↦ ((hshift b a).mpr h2).symm⟩
/-- A simple graph `G` on `V` is **$n$-Cayley** if `G` is vertex-transitive and admits a subgroup
$\Gamma \le \mathrm{Aut}(G)$ acting freely on `V` with `n` vertex orbits. -/
@[expose] def IsNCayley {V : Type*} (G : SimpleGraph V) (n : ℕ) : Prop :=
  G.IsVertexTransitive ∧ ∃ Γ : Subgroup (G ≃g G),
    (∀ (g : Γ) (x : V), g • x = x → g = 1) ∧
      (Set.univ : Set (MulAction.orbitRel.Quotient Γ V)).encard = (n : ℕ∞)
theorem isNCayley_def {V : Type*} (G : SimpleGraph V) (n : ℕ) :
    (IsNCayley G) n = (G.IsVertexTransitive ∧ ∃ Γ : Subgroup (G ≃g G),
      (∀ (g : Γ) (x : V), g • x = x → g = 1) ∧
        (Set.univ : Set (MulAction.orbitRel.Quotient Γ V)).encard = (n : ℕ∞)) := rfl
@[simp, grind =] theorem isNCayley_iff {V : Type*} {G : SimpleGraph V} {n : ℕ} :
    (IsNCayley G) n ↔ G.IsVertexTransitive ∧ ∃ Γ : Subgroup (G ≃g G),
      (∀ (g : Γ) (x : V), g • x = x → g = 1) ∧
        (Set.univ : Set (MulAction.orbitRel.Quotient Γ V)).encard = (n : ℕ∞) := Iff.rfl
/-- A simple graph `G` is **bi-Cayley** if it is $2$-Cayley. -/
@[expose] def IsBiCayley {V : Type*} (G : SimpleGraph V) : Prop := (IsNCayley G) 2
theorem isBiCayley_def {V : Type*} (G : SimpleGraph V) : (IsBiCayley G) = (IsNCayley G) 2 := rfl
@[simp, grind =] theorem isBiCayley_iff {V : Type*} {G : SimpleGraph V} :
    (IsBiCayley G) ↔ (IsNCayley G) 2 := Iff.rfl
/-- A simple graph `G` is isomorphic to a Cayley graph if and only if it is $1$-Cayley. -/
theorem isCayleyGraph_iff_isNCayley_one {V : Type*} {G : SimpleGraph V} :
    (IsCayleyGraph G) ↔ (IsNCayley G) 1 := by
  rw [isCayleyGraph_iff_exists_isRegular, isNCayley_iff]
  constructor
  · rintro ⟨R, hReg⟩; obtain ⟨v₀⟩ := hReg.nonempty; have hpre := hReg.isPretransitive
    have hvt : G.IsVertexTransitive := fun u v ↦
      let ⟨g, hg⟩ := MulAction.exists_smul_eq R u v; ⟨g.1, hg⟩
    have huniv : (Set.univ : Set (MulAction.orbitRel.Quotient R V)) = {⟦v₀⟧} := by
      ext q; simp only [Set.mem_univ, Set.mem_singleton_iff, true_iff]
      exact Quotient.inductionOn q fun x ↦ Quotient.sound (MulAction.exists_smul_eq R v₀ x)
    refine ⟨hvt, R, (MulAction.isSemiregular_iff_eq_one_of_smul_eq R V).mp hReg.isSemiregular, ?_⟩
    rw [huniv, Set.encard_singleton, Nat.cast_one]
  · rintro ⟨_, Γ, hfree, hcard⟩
    rw [Nat.cast_one, Set.encard_eq_one] at hcard; obtain ⟨q₀, hq₀⟩ := hcard
    have hne : Nonempty V := Quotient.inductionOn q₀ fun v ↦ ⟨v⟩
    have hpre : MulAction.IsPretransitive Γ V :=
      { exists_smul_eq := fun x y ↦ Quotient.exact
          ((Set.mem_singleton_iff.mp (hq₀ ▸ Set.mem_univ _)).trans
            (Set.mem_singleton_iff.mp (hq₀ ▸ Set.mem_univ _)).symm) }
    exact ⟨Γ, hne, hpre, (MulAction.isSemiregular_iff_eq_one_of_smul_eq Γ V).mpr hfree⟩
private def watkinsTauSqStep (n : ℤ) : ZMod 10 := 2 * 2 ^ (mod4Fin n).val
private def watkinsTauSqScale (a : ℤ) : ℤ := (2 ^ (mod4Fin a).val : ℕ)
private lemma watkinsTauSqStep_add (n a : ℤ) :
    watkinsTauSqStep (n + a) = (watkinsTauSqScale a : ZMod 10) * watkinsTauSqStep n := by
  have hmod : (mod4Fin (n + a)).val = ((mod4Fin n).val + (mod4Fin a).val) % 4 := by
    change ((n + a) % 4).toNat = ((n % 4).toNat + (a % 4).toNat) % 4; omega
  dsimp only [watkinsTauSqStep, watkinsTauSqScale]; rw [hmod, Int.cast_natCast]
  exact (by decide : ∀ i j : Fin 4,
    (2 * 2 ^ ((i.val + j.val) % 4) : ZMod 10) = (2 ^ j.val : ℕ) * (2 * 2 ^ i.val))
    (mod4Fin n) (mod4Fin a)
private lemma watkinsTau_sq_apply (n : ℤ) (k : ZMod 10) :
    (watkinsTau ^ 2) (n, k) = (n, k + watkinsTauSqStep n) := by
  rw [sq, RelIso.mul_apply]; change watkinsTauFun (watkinsTauFun (n, k)) = _
  rw [watkinsTauFun_eq_tauCoord, watkinsTauFun_eq_tauCoord, neg_neg, mod4Fin_neg,
    tauCoord_neg_tauCoord]; rfl
private lemma watkinsTau_sq_zpow_apply (b n : ℤ) (k : ZMod 10) :
    ((watkinsTau ^ 2) ^ b) (n, k) = (n, k + (b : ZMod 10) * watkinsTauSqStep n) := by
  induction b using Int.induction_on generalizing k with
  | zero => simp
  | succ i ih =>
    rw [zpow_add_one, RelIso.mul_apply, watkinsTau_sq_apply, ih]
    exact Prod.ext rfl (by simp only [Int.cast_add, Int.cast_one]; ring)
  | pred i ih =>
    have hinv : ((watkinsTau ^ 2)⁻¹ : watkinsGraph ≃g watkinsGraph) (n, k) =
        (n, k - watkinsTauSqStep n) := (watkinsTau ^ 2).injective (by
      change ((watkinsTau ^ 2) * (watkinsTau ^ 2)⁻¹) (n, k) = _
      rw [mul_inv_cancel, RelIso.coe_one, id_eq, watkinsTau_sq_apply]; exact Prod.ext rfl (by ring))
    rw [zpow_sub_one, RelIso.mul_apply, hinv, ih]
    exact Prod.ext rfl (by simp only [Int.cast_sub, Int.cast_neg, Int.cast_one]; ring)
private def watkinsBiCayleyElem (a b : ℤ) : watkinsGraph ≃g watkinsGraph :=
  watkinsSigma ^ a * (watkinsTau ^ 2) ^ b
private lemma watkinsBiCayleyElem_apply (a b n : ℤ) (k : ZMod 10) :
    watkinsBiCayleyElem a b (n, k) = (n + a, k + (b : ZMod 10) * watkinsTauSqStep n) := by
  rw [watkinsBiCayleyElem, RelIso.mul_apply, watkinsTau_sq_zpow_apply, watkinsSigma_zpow_apply]
/-- `SimpleGraph.watkinsGraph` is bi-Cayley ($2$-Cayley), witnessed by
$\langle \sigma, \tau^2 \rangle \le \mathrm{Aut}(\Gamma)$. -/
theorem isBiCayley_watkinsGraph : (IsBiCayley watkinsGraph) := by
  rw [isBiCayley_iff, isNCayley_iff]; refine ⟨isVertexTransitive_watkinsGraph, ?_⟩
  let Γ : Subgroup (watkinsGraph ≃g watkinsGraph) := Subgroup.closure {watkinsSigma, watkinsTau ^ 2}
  have hform : ∀ g ∈ Γ, ∃ a b : ℤ, g = watkinsBiCayleyElem a b := fun g hg ↦ by
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      rcases Set.mem_insert_iff.mp hx with rfl | hx'
      · exact ⟨1, 0, by simp [watkinsBiCayleyElem]⟩
      · rw [Set.mem_singleton_iff] at hx'; subst hx'; exact ⟨0, 1, by simp [watkinsBiCayleyElem]⟩
    | one => exact ⟨0, 0, by simp [watkinsBiCayleyElem]⟩
    | mul g₁ g₂ _ _ ih₁ ih₂ =>
      obtain ⟨a₁, b₁, rfl⟩ := ih₁; obtain ⟨a₂, b₂, rfl⟩ := ih₂
      refine ⟨a₁ + a₂, b₂ + b₁ * watkinsTauSqScale a₂, RelIso.ext fun ⟨n, k⟩ ↦ ?_⟩
      simp only [RelIso.mul_apply, watkinsBiCayleyElem_apply, watkinsTauSqStep_add, Int.cast_add,
        Int.cast_mul]; exact Prod.ext (by omega) (by ring)
    | inv g₁ _ ih =>
      obtain ⟨a, b, rfl⟩ := ih
      refine ⟨-a, -b * watkinsTauSqScale (-a), inv_eq_of_mul_eq_one_left ?_⟩
      refine RelIso.ext fun ⟨n, k⟩ ↦ ?_
      simp only [RelIso.mul_apply, watkinsBiCayleyElem_apply, RelIso.coe_one, id_eq]
      have hscale : (watkinsTauSqScale (-a) : ZMod 10) * watkinsTauSqStep (n + a) =
          watkinsTauSqStep n := by
        simpa [add_neg_cancel_right] using (watkinsTauSqStep_add (n + a) (-a)).symm
      refine Prod.ext (by omega) ?_; dsimp only
      rw [Int.cast_mul, Int.cast_neg, mul_assoc, hscale]; ring
  refine ⟨Γ, ?_, ?_⟩
  · rintro ⟨g, hg⟩ ⟨n₀, k₀⟩ hfix; obtain ⟨a, b, rfl⟩ := hform g hg
    change watkinsBiCayleyElem a b (n₀, k₀) = (n₀, k₀) at hfix
    rw [watkinsBiCayleyElem_apply] at hfix; obtain ⟨ha, hb⟩ := Prod.mk.inj hfix
    have ha0 : a = 0 := by omega
    subst ha0; have hb0 : (b : ZMod 10) * watkinsTauSqStep n₀ = 0 := by linear_combination hb
    apply Subtype.ext; refine RelIso.ext fun ⟨n, k⟩ ↦ ?_
    change watkinsBiCayleyElem 0 b (n, k) = (n, k); rw [watkinsBiCayleyElem_apply, add_zero]
    have hn : watkinsTauSqStep n =
        (watkinsTauSqScale (n - n₀) : ZMod 10) * watkinsTauSqStep n₀ := by
      simpa [add_sub_cancel] using watkinsTauSqStep_add n₀ (n - n₀)
    have hbn : (b : ZMod 10) * watkinsTauSqStep n = 0 := by
      rw [hn]; linear_combination (watkinsTauSqScale (n - n₀) : ZMod 10) * hb0
    rw [hbn, add_zero]
  · let q₀ : MulAction.orbitRel.Quotient Γ (ℤ × ZMod 10) := ⟦(0, 0)⟧
    let q₁ : MulAction.orbitRel.Quotient Γ (ℤ × ZMod 10) := ⟦(0, 1)⟧
    have hne : q₀ ≠ q₁ := by
      intro heq; obtain ⟨⟨g, hg⟩, hsmul⟩ := Quotient.exact heq; obtain ⟨a, b, rfl⟩ := hform g hg
      change watkinsBiCayleyElem a b (0, 1) = (0, 0) at hsmul
      rw [watkinsBiCayleyElem_apply] at hsmul
      have hk : 1 + (b : ZMod 10) * 2 = 0 := (Prod.mk.inj hsmul).2
      exact (show ¬ Odd (1 + (b : ZMod 10) * 2).val by rw [hk]; decide)
        ((by decide : ∀ x : ZMod 10, Odd (1 + x * 2).val) (b : ZMod 10))
    have huniv : (Set.univ : Set (MulAction.orbitRel.Quotient Γ (ℤ × ZMod 10))) = {q₀, q₁} := by
      ext q; simp only [Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff, true_iff]
      refine Quotient.inductionOn q fun ⟨n, k⟩ ↦ ?_
      have hσ : watkinsSigma ∈ Γ := Subgroup.subset_closure (by simp)
      have hδ : watkinsTau ^ 2 ∈ Γ := Subgroup.subset_closure (by simp)
      obtain ⟨m, hm⟩ := (by decide : ∀ k : ZMod 10,
        ∃ m : Fin 5, (if Odd k.val then (1 : ZMod 10) else 0) + (m.val : ZMod 10) * 2 = k) k
      let γ : Γ := ⟨watkinsBiCayleyElem n (m.val : ℤ),
        mul_mem (zpow_mem hσ n) (zpow_mem hδ (m.val : ℤ))⟩
      have hact : ∀ r : ZMod 10, γ • ((0 : ℤ), r) = (n, r + (m.val : ZMod 10) * 2) := fun r ↦ by
        change watkinsBiCayleyElem n (m.val : ℤ) (0, r) = _
        rw [watkinsBiCayleyElem_apply, zero_add]; rfl
      by_cases hk : Odd k.val <;> simp only [hk, ↓reduceIte] at hm
      · exact .inr (Quotient.sound ⟨γ, hm ▸ hact 1⟩)
      · exact .inl (Quotient.sound ⟨γ, hm ▸ hact 0⟩)
    rw [huniv, Set.encard_pair hne]; rfl
end SabidussiAndBiCayley
end Papers.arxiv_2304_13317
