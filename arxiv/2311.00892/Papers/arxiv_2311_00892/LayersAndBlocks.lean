module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Cohen-Addad, Chenglin Fan, Suprovat
   Ghoshal, Euiwoong Lee, Arnaud de Mesmay, Alantha Newman, Tony Chang Wang, "A PTAS for
   $\ell_0$-Low Rank Approximation: Solving Dense CSPs over Reals", arXiv:2311.00892,
   https://arxiv.org/abs/2311.00892. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_00892.Defs
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Layer Decomposition, Superblocks, and Hyperblocks (`main.tex` §4.1–§4.3)

Formalizes the geometric layer decomposition, block/superblock/hyperblock hierarchy, clean
inner-product invariance (`claim:clean`), and half-clean hyperblock size bound (`claim:half-clean`)
from Section 4 of `arXiv:2311.00892`.

## Main definitions

* `LayerSystem`: projection-closed and prefix-closed layer structure satisfying geometric decay
  and fullness (`LayerDecomposition.toLayerSystem`, `LayerSystem.take`, `LayerSystem.projectOnto`).
* `SameSuperlayer`, `superlayerOf`, `SuperblockStatus`, `classifySuperblock`, `HalfCleanAdj`,
  `HalfCleanReach`, `SameRowHyper`, `SameColHyper`: superlayers, superblocks, and hyperblocks
  (`main.tex:991–1019`).
* `mRow`, `repRow`, `mCol`, `repCol`: clean-hyperblock frontier indices (`main.tex:1039–1043`).

## Main results

* `not_exists_layers_le_rank_with_zero`: explicit counterexample showing zero vectors can force
  `ℓ = k + 1 > k` layers (`main.tex:880`).
* `exists_layer_decomposition` & `exists_layer_decomposition_nonzero`: Layer Lemma
  (`main.tex:879–906`) giving `ℓ ≤ k + 1` unconditionally and `ℓ ≤ k` for nonzero vectors.
* `inner_eq_inner_proj_of_clean`: Claim `claim:clean` (`main.tex:1139–1172`).
* `halfCleanHyperblock_card_le`: Claim `claim:half-clean` (`main.tex:1023–1037`).
* `hyperblock_pure_of_no_halfClean`: under `δ₂ < ε₁²` (`\eqref{eq:delta_s_1}`), every hyperblock
  without half-clean superblocks is either entirely clean or entirely dirty.
-/

public section

namespace Papers.arxiv_2311_00892

open Finset
open scoped BigOperators InnerProductSpace RealInnerProductSpace

/-! ### Projection-closed layer systems (`main.tex:868–875, 1099–1100`) -/

/-- A layer system of `ℓ` disjoint nonempty subsets of `Fin n` with nested subspaces satisfying
geometric size decay and fullness (`main.tex:871–875`). Unlike `LayerDecomposition`, it does not
require `cover` or `notMem_prev`, making it closed under prefix restrictions `take m` and
orthogonal projections `projectOnto TI` (`main.tex:1099–1100`). -/
structure LayerSystem {n k : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin k))
    (δ₀ : ℝ) (ℓ : ℕ) where
  /-- Layer index sets `N_0, ..., N_{ℓ-1}`. -/
  layer : Fin ℓ → Finset (Fin n)
  /-- Nested subspaces `T_0 ≤ T_1 ≤ ... ≤ T_{ℓ-1}` of `ℝ^k`. -/
  subspace : Fin ℓ → Submodule ℝ (EuclideanSpace ℝ (Fin k))
  /-- Every layer is nonempty. -/
  nonempty : ∀ j, (layer j).Nonempty
  /-- Layers are pairwise disjoint. -/
  disjoint : Pairwise fun j₁ j₂ => Disjoint (layer j₁) (layer j₂)
  /-- Geometric size decay: `|N_{j+1}| ≤ (1 / 2) |N_j|`. -/
  decay : ∀ (j : Fin ℓ) (hj : j.val + 1 < ℓ),
    ((layer ⟨j.val + 1, hj⟩).card : ℝ) ≤ (1 / 2 : ℝ) * (layer j).card
  /-- Monotonicity of subspaces: `T_i ≤ T_j` for `i ≤ j`. -/
  subspace_mono : Monotone subspace
  /-- Containment: `v q ∈ T_j` for `q ∈ N_j`. -/
  mem_subspace : ∀ j, ∀ q ∈ layer j, v q ∈ subspace j
  /-- Fullness: no proper subspace `T' < T_j` containing `T_{j-1}` (when `j > 0`) contains strictly
  more than `(1 - δ₀) |N_j|` vectors of `layer j`. -/
  full : ∀ (j : Fin ℓ) (T' : Submodule ℝ (EuclideanSpace ℝ (Fin k))),
    T' < subspace j →
    (∀ (hj : 0 < j.val), subspace ⟨j.val - 1, by omega⟩ ≤ T') →
    (({q : Fin n | q ∈ layer j ∧ v q ∈ T'}.ncard : ℕ) : ℝ) ≤ (1 - δ₀) * (layer j).card

/-- Forget `cover` and `notMem_prev` to view a `LayerDecomposition` (with `2 k δ₀ ≤ 1/2`) as a
`LayerSystem`. -/
@[expose, simps] def LayerDecomposition.toLayerSystem {n k ℓ : ℕ}
    {v : Fin n → EuclideanSpace ℝ (Fin k)} {δ₀ : ℝ}
    (L : LayerDecomposition v δ₀ ℓ) (hdecay : 2 * (k : ℝ) * δ₀ ≤ 1 / 2) : LayerSystem v δ₀ ℓ where
  layer := L.layer
  subspace := L.subspace
  nonempty := L.nonempty
  disjoint := L.disjoint
  decay j hj := (L.decay j hj).trans (mul_le_mul_of_nonneg_right hdecay (Nat.cast_nonneg _))
  subspace_mono := L.subspace_mono
  mem_subspace := L.mem_subspace
  full := L.full

/-- Prefix restriction of a `LayerSystem` to its first `m ≤ ℓ` layers (`main.tex:1093`). -/
@[expose, simps] def LayerSystem.take {n k ℓ : ℕ} {v : Fin n → EuclideanSpace ℝ (Fin k)} {δ₀ : ℝ}
    (L : LayerSystem v δ₀ ℓ) (m : ℕ) (hm : m ≤ ℓ) : LayerSystem v δ₀ m where
  layer j := L.layer ⟨j.val, lt_of_lt_of_le j.isLt hm⟩
  subspace j := L.subspace ⟨j.val, lt_of_lt_of_le j.isLt hm⟩
  nonempty j := L.nonempty ⟨j.val, lt_of_lt_of_le j.isLt hm⟩
  disjoint _ _ hne := L.disjoint fun heq => hne (Fin.ext (Fin.mk.inj heq))
  decay j hj := L.decay ⟨j.val, lt_of_lt_of_le j.isLt hm⟩ (lt_of_lt_of_le hj hm)
  subspace_mono _ _ hle := L.subspace_mono hle
  mem_subspace j q hq := L.mem_subspace ⟨j.val, lt_of_lt_of_le j.isLt hm⟩ q hq
  full j T' hlt hprev := L.full ⟨j.val, lt_of_lt_of_le j.isLt hm⟩ T' hlt hprev

/-- Orthogonal projection of a `LayerSystem` onto a subspace `TI` (`main.tex:1099–1100`):
preserves geometric decay and fullness via the preimage subspace `T_j ⊓ P⁻¹(T')`. -/
@[expose, simps] noncomputable def LayerSystem.projectOnto {n k ℓ : ℕ}
    {v : Fin n → EuclideanSpace ℝ (Fin k)} {δ₀ : ℝ}
    (L : LayerSystem v δ₀ ℓ) (TI : Submodule ℝ (EuclideanSpace ℝ (Fin k))) :
    LayerSystem (fun q => TI.starProjection (v q)) δ₀ ℓ where
  layer := L.layer
  subspace j := projectedSubspace TI (L.subspace j)
  nonempty := L.nonempty
  disjoint := L.disjoint
  decay := L.decay
  subspace_mono _ _ hle x hx := by
    obtain ⟨y, hy, rfl⟩ := mem_projectedSubspace_iff.1 hx
    exact mem_projectedSubspace_iff.2 ⟨y, L.subspace_mono hle hy, rfl⟩
  mem_subspace j q hq := mem_projectedSubspace_iff.2 ⟨v q, L.mem_subspace j q hq, rfl⟩
  full j T' hlt hprev := by
    let P := TI.starProjection.toLinearMap
    let S' : Submodule ℝ (EuclideanSpace ℝ (Fin k)) := L.subspace j ⊓ T'.comap P
    have hSlt : S' < L.subspace j := by
      refine lt_of_le_of_ne inf_le_left fun heq => ?_
      have hle : projectedSubspace TI (L.subspace j) ≤ T' := by
        intro x hx
        obtain ⟨y, hy, rfl⟩ := mem_projectedSubspace_iff.1 hx
        have hyS : y ∈ S' := heq.symm ▸ hy
        exact hyS.2
      exact (not_le_of_gt hlt) hle
    have hSprev : ∀ hj : 0 < j.val, L.subspace ⟨j.val - 1, by omega⟩ ≤ S' := by
      intro hj y hy
      refine ⟨L.subspace_mono (show (⟨j.val - 1, by omega⟩ : Fin ℓ) ≤ j by
        change j.val - 1 ≤ j.val; omega) hy, ?_⟩
      exact hprev hj (mem_projectedSubspace_iff.2 ⟨y, hy, rfl⟩)
    have hEqSet : {q : Fin n | q ∈ L.layer j ∧ TI.starProjection (v q) ∈ T'} =
        {q : Fin n | q ∈ L.layer j ∧ v q ∈ S'} := by
      ext q
      simp only [Set.mem_ofPred_eq, S', Submodule.mem_inf, Submodule.mem_comap]
      exact ⟨fun ⟨hq, hPq⟩ => ⟨hq, L.mem_subspace j q hq, hPq⟩,
        fun ⟨hq, _, hPq⟩ => ⟨hq, hPq⟩⟩
    rw [hEqSet]
    exact L.full j S' hSlt hSprev

/-! ### Layer Lemma (`main.tex:879–906`) and zero-vector counterexample -/

/-- **Counterexample to `ℓ_C ≤ k` in the Layer Lemma (`main.tex:880`) when zero vectors occur**:
In `ℝ¹` (`k = 1`) with `δ₀ = 1 / 20`, 20 zero vectors and 1 nonzero vector admit no
`LayerDecomposition` with `ℓ ≤ 1`, because the 0-dimensional subspace `⊥ = {0}` contains a
`20 / 21 > 19 / 20 = 1 - δ₀` fraction of all vectors. -/
theorem not_exists_layers_le_rank_with_zero :
    ∃ (v : Fin 21 → EuclideanSpace ℝ (Fin 1)),
      ∀ (ℓ : ℕ), ℓ ≤ 1 → IsEmpty (LayerDecomposition v (1 / 20 : ℝ) ℓ) := by
  let e : EuclideanSpace ℝ (Fin 1) := (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ => 1)
  let v : Fin 21 → EuclideanSpace ℝ (Fin 1) := fun q => if q = 0 then e else 0
  refine ⟨v, fun ℓ hℓ => ⟨fun L => ?_⟩⟩
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓpos
  · have hcov := L.cover
    have h0 : (0 : Fin 21) ∈ Finset.univ.biUnion L.layer := hcov.symm ▸ Finset.mem_univ 0
    obtain ⟨j, _, _⟩ := Finset.mem_biUnion.1 h0
    exact Fin.elim0 j
  · have hℓ1 : ℓ = 1 := by omega
    subst hℓ1
    have hlay0 : L.layer 0 = Finset.univ := by
      have hcov := L.cover
      simpa using hcov
    have hene : e ≠ 0 := by
      intro h0
      have h1 : e.ofLp 0 = 0 := congrFun (congrArg WithLp.ofLp h0) 0
      simp [e] at h1
    have hbotLt : (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin 1))) < L.subspace 0 := by
      refine lt_of_le_of_ne bot_le fun hbot => hene ?_
      have hmem : v 0 ∈ L.subspace 0 := L.mem_subspace 0 0 (hlay0.symm ▸ Finset.mem_univ 0)
      rw [← hbot, Submodule.mem_bot] at hmem
      simpa [v] using hmem
    have hfull := L.full 0 ⊥ hbotLt (fun hj => (Nat.not_lt_zero _ hj).elim)
    have hset : ({q : Fin 21 | q ∈ L.layer 0 ∧ v q ∈ (⊥ : Submodule ℝ _)} : Set (Fin 21)) =
        ((Finset.univ.erase (0 : Fin 21) : Finset (Fin 21)) : Set (Fin 21)) := by
      ext q
      simp only [Set.mem_ofPred_eq, hlay0, Finset.mem_univ, true_and, Submodule.mem_bot,
        Finset.mem_coe, Finset.mem_erase, and_true, v]
      split_ifs with hq
      · simp [hq, hene]
      · simp [hq]
    rw [hset, Set.ncard_coe_finset, Finset.card_erase_of_mem (Finset.mem_univ _),
      hlay0, Finset.card_univ, Fintype.card_fin] at hfull
    norm_num at hfull

/-- Bernoulli inequality `(1 - δ₀) ^ k ≥ 1 - k * δ₀` for `δ₀ ≤ 1`. -/
private theorem one_sub_mul_le_one_sub_pow {δ₀ : ℝ} (hδ1 : δ₀ ≤ 1) (k : ℕ) :
    1 - (k : ℝ) * δ₀ ≤ (1 - δ₀) ^ k := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Nat.cast_succ]
    have h1 : 0 ≤ 1 - δ₀ := by linarith
    have h2 : (1 - (m : ℝ) * δ₀) * (1 - δ₀) ≤ (1 - δ₀) ^ m * (1 - δ₀) :=
      mul_le_mul_of_nonneg_right ih h1
    have h3 : 0 ≤ (m : ℝ) * δ₀ ^ 2 := by positivity
    nlinarith

/-- Recursive descent from any subspace `T` (with `finrank T ≤ d`) finds a full subspace `T* ≤ T`
retaining at least a `(1 - δ₀) ^ d` fraction of `T ∩ M` (`main.tex:898–899`). -/
private theorem exists_full_subspace_of_le {n k : ℕ}
    (v : Fin n → EuclideanSpace ℝ (Fin k)) (δ₀ : ℝ) (hδ0 : 0 ≤ δ₀) (hδ1 : δ₀ < 1)
    (M : Finset (Fin n)) (prev : Option (Submodule ℝ (EuclideanSpace ℝ (Fin k))))
    (hPrevDisj : ∀ T₀ ∈ prev, ∀ q ∈ M, v q ∉ T₀) :
    ∀ d : ℕ, ∀ T : Submodule ℝ (EuclideanSpace ℝ (Fin k)),
      Module.finrank ℝ T ≤ d →
      (∀ T₀ ∈ prev, T₀ < T) →
      ({q : Fin n | q ∈ M ∧ v q ∈ T} : Set (Fin n)).Nonempty →
      ∃ Tstar : Submodule ℝ (EuclideanSpace ℝ (Fin k)),
        Tstar ≤ T ∧
        (∀ T₀ ∈ prev, T₀ < Tstar) ∧
        (∀ T' < Tstar, (∀ T₀ ∈ prev, T₀ ≤ T') →
          (({q : Fin n | q ∈ M ∧ v q ∈ T'}.ncard : ℕ) : ℝ) ≤
            (1 - δ₀) * (({q : Fin n | q ∈ M ∧ v q ∈ Tstar}.ncard : ℕ) : ℝ)) ∧
        (1 - δ₀) ^ d * (({q : Fin n | q ∈ M ∧ v q ∈ T}.ncard : ℕ) : ℝ) ≤
          (({q : Fin n | q ∈ M ∧ v q ∈ Tstar}.ncard : ℕ) : ℝ) := by
  classical
  intro d
  induction d with
  | zero =>
    intro T hTd hTprev _
    refine ⟨T, le_rfl, hTprev, fun T' hlt _ => ?_, by simp⟩
    have hfr := Submodule.finrank_lt_finrank_of_lt hlt
    omega
  | succ m ih =>
    intro T hTd hTprev hTne
    by_cases hfull : ∀ T' < T, (∀ T₀ ∈ prev, T₀ ≤ T') →
        (({q : Fin n | q ∈ M ∧ v q ∈ T'}.ncard : ℕ) : ℝ) ≤
          (1 - δ₀) * (({q : Fin n | q ∈ M ∧ v q ∈ T}.ncard : ℕ) : ℝ)
    · refine ⟨T, le_rfl, hTprev, hfull, ?_⟩
      have hpow : (1 - δ₀) ^ (m + 1) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      have hnn : (0 : ℝ) ≤ (({q : Fin n | q ∈ M ∧ v q ∈ T}.ncard : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
    · push Not at hfull
      obtain ⟨T', hT'lt, hT'prev, hT'card⟩ := hfull
      have hTcardPos : 0 < ({q : Fin n | q ∈ M ∧ v q ∈ T} : Set (Fin n)).ncard :=
        (Set.ncard_pos (Set.toFinite _)).2 hTne
      have hT'ne : ({q : Fin n | q ∈ M ∧ v q ∈ T'} : Set (Fin n)).Nonempty := by
        refine (Set.ncard_pos (Set.toFinite _)).1 ?_
        have hpos : (0 : ℝ) < (({q : Fin n | q ∈ M ∧ v q ∈ T'}.ncard : ℕ) : ℝ) := by
          have h1 : (0 : ℝ) < 1 - δ₀ := by linarith
          have h2 : (0 : ℝ) < (({q : Fin n | q ∈ M ∧ v q ∈ T}.ncard : ℕ) : ℝ) :=
            Nat.cast_pos.2 hTcardPos
          nlinarith
        exact_mod_cast hpos
      have hT'strictPrev : ∀ T₀ ∈ prev, T₀ < T' := by
        intro T₀ hT₀
        refine lt_of_le_of_ne (hT'prev T₀ hT₀) fun heq => ?_
        obtain ⟨q, hqM, hqv⟩ := hT'ne
        exact hPrevDisj T₀ hT₀ q hqM (heq ▸ hqv)
      have hT'fr : Module.finrank ℝ T' ≤ m := by
        have := Submodule.finrank_lt_finrank_of_lt hT'lt
        omega
      obtain ⟨Tstar, hTstarLe, hTstarPrev, hTstarFull, hTstarCard⟩ :=
        ih T' hT'fr hT'strictPrev hT'ne
      refine ⟨Tstar, hTstarLe.trans hT'lt.le, hTstarPrev, hTstarFull, ?_⟩
      have hpowNN : (0 : ℝ) ≤ (1 - δ₀) ^ m := pow_nonneg (by linarith) m
      calc (1 - δ₀) ^ (m + 1) * (({q : Fin n | q ∈ M ∧ v q ∈ T}.ncard : ℕ) : ℝ)
          = (1 - δ₀) ^ m * ((1 - δ₀) * (({q : Fin n | q ∈ M ∧ v q ∈ T}.ncard : ℕ) : ℝ)) := by
            rw [pow_succ]; ring
        _ ≤ (1 - δ₀) ^ m * (({q : Fin n | q ∈ M ∧ v q ∈ T'}.ncard : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left hT'card.le hpowNN
        _ ≤ (({q : Fin n | q ∈ M ∧ v q ∈ Tstar}.ncard : ℕ) : ℝ) := hTstarCard

/-- Inductive list builder for the Layer Lemma (`main.tex:883–906`). -/
private theorem exists_layer_list {n k : ℕ} (hk : 1 ≤ k)
    (v : Fin n → EuclideanSpace ℝ (Fin k)) {δ₀ : ℝ} (hδ0 : 0 ≤ δ₀) (h2k : 2 * (k : ℝ) * δ₀ ≤ 1) :
    ∀ b : ℕ, ∀ (rem : Finset (Fin n)) (prev : Option (Submodule ℝ (EuclideanSpace ℝ (Fin k)))),
      (∀ T₀ ∈ prev, ∀ q ∈ rem, v q ∉ T₀) →
      (∀ T₀ ∈ prev, k - Module.finrank ℝ T₀ ≤ b) →
      (prev = none → k + 1 ≤ b) →
      ∃ L : List (Finset (Fin n) × Submodule ℝ (EuclideanSpace ℝ (Fin k))),
        L.length ≤ b ∧
        (L.length = 0 ↔ rem = ∅) ∧
        (∀ p ∈ L, p.1.Nonempty ∧ p.1 ⊆ rem ∧ ∀ q ∈ p.1, v q ∈ p.2) ∧
        (∀ T₀ ∈ prev, ∀ p ∈ L, T₀ < p.2) ∧
        (∀ i : Fin L.length, ∀ j : Fin L.length, i < j →
          Disjoint (L.get i).1 (L.get j).1 ∧ (L.get i).2 < (L.get j).2) ∧
        (∀ q ∈ rem, ∃ p ∈ L, q ∈ p.1) ∧
        (∀ i : Fin L.length, ∀ j : Fin L.length, i < j →
          ∀ q ∈ (L.get j).1, v q ∉ (L.get i).2) ∧
        (∀ (i : Fin L.length) (hi : i.val + 1 < L.length),
          ((L.get ⟨i.val + 1, hi⟩).1.card : ℝ) ≤ (2 * (k : ℝ) * δ₀) * (L.get i).1.card) ∧
        (∀ i : Fin L.length, ∀ T' < (L.get i).2,
          (i.val = 0 → ∀ T₀ ∈ prev, T₀ ≤ T') →
          (∀ hi : 0 < i.val, (L.get ⟨i.val - 1, by omega⟩).2 ≤ T') →
          (({q : Fin n | q ∈ (L.get i).1 ∧ v q ∈ T'}.ncard : ℕ) : ℝ) ≤
            (1 - δ₀) * (L.get i).1.card) ∧
        (rem.Nonempty → ∀ hpos : 0 < L.length,
          (1 - (k : ℝ) * δ₀) * (rem.card : ℝ) ≤ ((L.get ⟨0, hpos⟩).1.card : ℝ)) ∧
        (∀ hpos : 0 < L.length, (∀ q ∈ rem, v q ≠ 0) →
          1 ≤ Module.finrank ℝ (L.get ⟨0, hpos⟩).2) := by
  classical
  have hkR : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.2 hk
  have hδ1 : δ₀ < 1 := by nlinarith
  have hkδ : (k : ℝ) * δ₀ ≤ 1 / 2 := by linarith
  intro b
  induction b with
  | zero =>
    intro rem prev hPrevDisj hbd hnone
    rcases rem.eq_empty_or_nonempty with rfl | ⟨q₀, hq₀⟩
    · exact ⟨[], by simp, by simp, by simp, by simp, fun i => Fin.elim0 i, by simp,
        fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
        fun h => (Finset.not_nonempty_empty h).elim, fun h => (Nat.not_lt_zero _ h).elim⟩
    · cases prev with
      | none => specialize hnone rfl; omega
      | some T₀ =>
        have hfr : Module.finrank ℝ T₀ = k := by
          have h1 := hbd T₀ rfl
          have h2 : Module.finrank ℝ T₀ ≤ k := by
            have := Submodule.finrank_le T₀
            simpa [finrank_euclideanSpace_fin] using this
          omega
        have htop : T₀ = ⊤ := Submodule.eq_top_of_finrank_eq
          (by simpa [finrank_euclideanSpace_fin] using hfr)
        exact (hPrevDisj T₀ rfl q₀ hq₀ (htop.symm ▸ Submodule.mem_top)).elim
  | succ m ih =>
    intro rem prev hPrevDisj hbd hnone
    rcases rem.eq_empty_or_nonempty with rfl | hremNe
    · exact ⟨[], by simp, by simp, by simp, by simp, fun i => Fin.elim0 i, by simp,
        fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
        fun h => (Finset.not_nonempty_empty h).elim, fun h => (Nat.not_lt_zero _ h).elim⟩
    · have hTopPrev : ∀ T₀ ∈ prev, T₀ < (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin k))) := by
        intro T₀ hT₀
        refine lt_of_le_of_ne le_top fun htop => ?_
        obtain ⟨q₀, hq₀⟩ := hremNe
        exact hPrevDisj T₀ hT₀ q₀ hq₀ (htop.symm ▸ Submodule.mem_top)
      have hTopFr : Module.finrank ℝ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin k))) ≤ k := by
        simp
      have hTopNe : ({q : Fin n | q ∈ rem ∧ v q ∈ (⊤ : Submodule ℝ _)} : Set (Fin n)).Nonempty := by
        obtain ⟨q, hq⟩ := hremNe
        exact ⟨q, hq, Submodule.mem_top⟩
      obtain ⟨Tstar, _, hTstarPrev, hTstarFull, hTstarCard⟩ :=
        exists_full_subspace_of_le v δ₀ hδ0 hδ1 rem prev hPrevDisj k ⊤ hTopFr hTopPrev hTopNe
      let Nstar := rem.filter fun q => v q ∈ Tstar
      have hTopEq : ({q : Fin n | q ∈ rem ∧ v q ∈ (⊤ : Submodule ℝ _)} : Set (Fin n)).ncard =
          rem.card := by
        rw [← Set.ncard_coe_finset]; congr 1; ext q; simp
      have hNstarEq : ({q : Fin n | q ∈ rem ∧ v q ∈ Tstar} : Set (Fin n)).ncard = Nstar.card := by
        rw [← Set.ncard_coe_finset]; congr 1; ext q; simp [Nstar]
      rw [hTopEq, hNstarEq] at hTstarCard
      have hNstarGe : (1 - (k : ℝ) * δ₀) * (rem.card : ℝ) ≤ (Nstar.card : ℝ) :=
        (mul_le_mul_of_nonneg_right (one_sub_mul_le_one_sub_pow hδ1.le k)
          (Nat.cast_nonneg _)).trans hTstarCard
      have hNstarNe : Nstar.Nonempty := by
        rw [← Finset.card_pos]
        have hpos : (0 : ℝ) < (Nstar.card : ℝ) := by
          have hremPos : (0 : ℝ) < (rem.card : ℝ) := Nat.cast_pos.2 (Finset.card_pos.2 hremNe)
          nlinarith
        exact_mod_cast hpos
      let rem' := rem \ Nstar
      have hrem'Disj : ∀ T₀ ∈ some Tstar, ∀ q ∈ rem', v q ∉ T₀ := by
        intro T₀ hT₀ q hq
        rw [Option.mem_def, Option.some.injEq] at hT₀
        subst hT₀
        obtain ⟨hqrem, hqN⟩ := Finset.mem_sdiff.1 hq
        intro hmem
        exact hqN (Finset.mem_filter.2 ⟨hqrem, hmem⟩)
      have hrem'Bd : ∀ T₀ ∈ some Tstar, k - Module.finrank ℝ T₀ ≤ m := by
        intro T₀ hT₀
        rw [Option.mem_def, Option.some.injEq] at hT₀
        subst hT₀
        cases prev with
        | none => specialize hnone rfl; omega
        | some Tprev =>
          have hlt := Submodule.finrank_lt_finrank_of_lt (hTstarPrev Tprev rfl)
          have h1 := hbd Tprev rfl
          omega
      obtain ⟨L', hL'len, hL'empty, hL'mem, hL'prev, hL'ord, hL'cov, hL'notprev, hL'decay,
        hL'full, _, _⟩ := ih rem' (some Tstar) hrem'Disj hrem'Bd (fun h => by cases h)
      refine ⟨(Nstar, Tstar) :: L', by simpa using Nat.succ_le_succ hL'len,
        ⟨fun h => by simp at h, fun h => (hremNe.ne_empty h).elim⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.1 hp with rfl | hp'
        · exact ⟨hNstarNe, Finset.filter_subset _ rem, fun q hq => (Finset.mem_filter.1 hq).2⟩
        · obtain ⟨hne, hsub, hv⟩ := hL'mem p hp'
          exact ⟨hne, hsub.trans Finset.sdiff_subset, hv⟩
      · intro T₀ hT₀ p hp
        rcases List.mem_cons.1 hp with rfl | hp'
        · exact hTstarPrev T₀ hT₀
        · exact (hTstarPrev T₀ hT₀).trans (hL'prev Tstar rfl p hp')
      · intro i j hij
        cases i using Fin.cases with
        | zero =>
          cases j using Fin.cases with
          | zero => exact (lt_irrefl _ hij).elim
          | succ j' =>
            have hmem' := hL'mem (L'.get j') (List.get_mem L' j')
            have hprev' := hL'prev Tstar rfl (L'.get j') (List.get_mem L' j')
            refine ⟨Finset.disjoint_left.2 fun q hq1 hq2 => ?_, hprev'⟩
            exact (Finset.mem_sdiff.1 (hmem'.2.1 hq2)).2 hq1
        | succ i' =>
          cases j using Fin.cases with
          | zero => exact (Nat.not_lt_zero _ hij).elim
          | succ j' => exact hL'ord i' j' (Nat.lt_of_succ_lt_succ hij)
      · intro q hq
        by_cases hqN : q ∈ Nstar
        · exact ⟨(Nstar, Tstar), List.mem_cons_self, hqN⟩
        · obtain ⟨p, hp, hqp⟩ := hL'cov q (Finset.mem_sdiff.2 ⟨hq, hqN⟩)
          exact ⟨p, List.mem_cons_of_mem _ hp, hqp⟩
      · intro i j hij q hq
        cases i using Fin.cases with
        | zero =>
          cases j using Fin.cases with
          | zero => exact (lt_irrefl _ hij).elim
          | succ j' =>
            have hsub := (hL'mem (L'.get j') (List.get_mem L' j')).2.1
            exact hrem'Disj Tstar rfl q (hsub hq)
        | succ i' =>
          cases j using Fin.cases with
          | zero => exact (Nat.not_lt_zero _ hij).elim
          | succ j' => exact hL'notprev i' j' (Nat.lt_of_succ_lt_succ hij) q hq
      · intro i hi
        cases i using Fin.cases with
        | zero =>
          have h0lt : 0 < L'.length := Nat.lt_of_succ_lt_succ hi
          have hsub : (L'.get ⟨0, h0lt⟩).1 ⊆ rem' := (hL'mem _ (List.get_mem L' _)).2.1
          have hle1 : ((L'.get ⟨0, h0lt⟩).1.card : ℝ) ≤ (rem'.card : ℝ) :=
            Nat.cast_le.2 (Finset.card_le_card hsub)
          have hrem'Card : (rem'.card : ℝ) = (rem.card : ℝ) - (Nstar.card : ℝ) := by
            have hsubN : Nstar ⊆ rem := Finset.filter_subset _ rem
            have hsdiff : rem'.card = rem.card - Nstar.card := Finset.card_sdiff_of_subset hsubN
            have hleN : Nstar.card ≤ rem.card := Finset.card_le_card hsubN
            have hR : (rem'.card : ℝ) + (Nstar.card : ℝ) = (rem.card : ℝ) := by
              exact_mod_cast (by omega : rem'.card + Nstar.card = rem.card)
            linarith
          have hrem'Le : (rem'.card : ℝ) ≤ (k : ℝ) * δ₀ * (rem.card : ℝ) := by linarith
          have hFinal : (k : ℝ) * δ₀ * (rem.card : ℝ) ≤ (2 * (k : ℝ) * δ₀) * (Nstar.card : ℝ) := by
            have hkδNN : (0 : ℝ) ≤ (k : ℝ) * δ₀ := by positivity
            have hfac : (k : ℝ) * δ₀ ≤ (2 * (k : ℝ) * δ₀) * (1 - (k : ℝ) * δ₀) := by nlinarith
            have hremNN : (0 : ℝ) ≤ (rem.card : ℝ) := Nat.cast_nonneg _
            have h2kNN : (0 : ℝ) ≤ 2 * (k : ℝ) * δ₀ := by positivity
            calc (k : ℝ) * δ₀ * (rem.card : ℝ)
                ≤ (2 * (k : ℝ) * δ₀) * (1 - (k : ℝ) * δ₀) * (rem.card : ℝ) :=
                  mul_le_mul_of_nonneg_right hfac hremNN
              _ = (2 * (k : ℝ) * δ₀) * ((1 - (k : ℝ) * δ₀) * (rem.card : ℝ)) := by ring
              _ ≤ (2 * (k : ℝ) * δ₀) * (Nstar.card : ℝ) :=
                  mul_le_mul_of_nonneg_left hNstarGe h2kNN
          exact hle1.trans (hrem'Le.trans hFinal)
        | succ i' =>
          exact hL'decay i' (Nat.lt_of_succ_lt_succ hi)
      · intro i T' hT'lt h0 hprev'
        cases i using Fin.cases with
        | zero =>
          have hEq : {q : Fin n | q ∈ Nstar ∧ v q ∈ T'} = {q : Fin n | q ∈ rem ∧ v q ∈ T'} := by
            ext q
            simp only [Set.mem_ofPred_eq, Nstar, Finset.mem_filter]
            exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, hT'lt.le h2⟩, h2⟩⟩
          rw [show (((Nstar, Tstar) :: L').get 0).1 = Nstar from rfl, hEq, ← hNstarEq]
          exact hTstarFull T' hT'lt (h0 rfl)
        | succ i' =>
          cases hi' : i'.val with
          | zero =>
            have hTprev : Tstar ≤ T' := by
              have h1 := hprev' (Nat.succ_pos i'.val)
              simpa [hi'] using h1
            have h1 := hL'full i' T' hT'lt (fun _ T₀ hT₀ => by
              rw [Option.mem_def, Option.some.injEq] at hT₀; exact hT₀ ▸ hTprev)
              (fun h => by omega)
            exact h1
          | succ r =>
            have h1 := hL'full i' T' hT'lt (fun h => by omega)
              (fun _ => by
                have h2 := hprev' (Nat.succ_pos i'.val)
                simpa [hi'] using h2)
            exact h1
      · intro _ _
        exact hNstarGe
      · intro _ hnz
        obtain ⟨q, hq⟩ := hNstarNe
        obtain ⟨hqrem, hqv⟩ := Finset.mem_filter.1 hq
        have hne : Tstar ≠ ⊥ := fun hbot => hnz q hqrem ((Submodule.mem_bot ℝ).1 (hbot ▸ hqv))
        exact Nat.one_le_iff_ne_zero.2 fun h0 => hne (Submodule.finrank_eq_zero.1 h0)

/-- **Layer Lemma (`main.tex:879–906`, unconditional)**: For any `n ≥ 1`, `k ≥ 1`, `δ₀ > 0` with
`2 k δ₀ ≤ 1`, and vectors `v : Fin n → EuclideanSpace ℝ (Fin k)`, there exists a
`LayerDecomposition` into `0 < ℓ ≤ k + 1` layers. -/
theorem exists_layer_decomposition {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (v : Fin n → EuclideanSpace ℝ (Fin k)) {δ₀ : ℝ} (hδ0 : 0 ≤ δ₀) (h2k : 2 * (k : ℝ) * δ₀ ≤ 1) :
    ∃ (ℓ : ℕ) (_ : 0 < ℓ) (_ : ℓ ≤ k + 1), Nonempty (LayerDecomposition v δ₀ ℓ) := by
  classical
  obtain ⟨L, hlen, hempty, hmem, _, hord, hcov, hnotprev, hdecay, hfull, _, _⟩ :=
    exists_layer_list hk v hδ0 h2k (k + 1) Finset.univ none (fun _ h => by cases h)
      (fun _ h => by cases h) (fun _ => le_rfl)
  have hunivNe : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.card_pos.1 (by simpa using Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hpos : 0 < L.length := Nat.pos_of_ne_zero fun h0 => hunivNe.ne_empty (hempty.1 h0)
  refine ⟨L.length, hpos, hlen, ⟨{
    layer := fun j => (L.get j).1
    subspace := fun j => (L.get j).2
    nonempty := fun j => (hmem _ (List.get_mem L j)).1
    disjoint := fun i j hne => by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (hord i j hlt).1
      · exact (hord j i hgt).1.symm
    cover := by
      ext q
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
      obtain ⟨p, hp, hqp⟩ := hcov q (Finset.mem_univ q)
      obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hp
      exact ⟨j, hqp⟩
    decay := hdecay
    subspace_mono := fun i j hle => by
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact le_rfl
      · exact (hord i j hlt).2.le
    mem_subspace := fun j q hq => (hmem _ (List.get_mem L j)).2.2 q hq
    notMem_prev := fun j hj q hq =>
      hnotprev ⟨j.val - 1, by omega⟩ j (show (⟨j.val - 1, by omega⟩ : Fin L.length) < j by
        change j.val - 1 < j.val; omega) q hq
    full := fun j T' hlt hprev =>
      hfull j T' hlt (fun _ _ h => by cases h) hprev
  }⟩⟩

/-- **Layer Lemma for nonzero vectors (`main.tex:879–906`)**: When `v q ≠ 0` for every `q : Fin n`,
the first subspace has dimension at least `1`, so at most `ℓ ≤ k` layers are needed. -/
theorem exists_layer_decomposition_nonzero {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (v : Fin n → EuclideanSpace ℝ (Fin k)) (hnz : ∀ q, v q ≠ 0)
    {δ₀ : ℝ} (hδ0 : 0 ≤ δ₀) (h2k : 2 * (k : ℝ) * δ₀ ≤ 1) :
    ∃ (ℓ : ℕ) (_ : 0 < ℓ) (_ : ℓ ≤ k), Nonempty (LayerDecomposition v δ₀ ℓ) := by
  obtain ⟨ℓ, hpos, _, ⟨L⟩⟩ := exists_layer_decomposition hn hk v hδ0 h2k
  -- Show by induction on `j` that `j + 1 ≤ finrank (L.subspace j)`.
  have hdim : ∀ j : Fin ℓ, j.val + 1 ≤ Module.finrank ℝ (L.subspace j) := by
    intro ⟨j, hj⟩
    induction j with
    | zero =>
      obtain ⟨q, hq⟩ := L.nonempty ⟨0, hj⟩
      have hne : L.subspace ⟨0, hj⟩ ≠ ⊥ := fun hbot =>
        hnz q ((Submodule.mem_bot ℝ).1 (hbot ▸ L.mem_subspace ⟨0, hj⟩ q hq))
      exact Nat.one_le_iff_ne_zero.2 fun h0 => hne (Submodule.finrank_eq_zero.1 h0)
    | succ r ih =>
      have hr : r < ℓ := by omega
      have hlt : L.subspace ⟨r, hr⟩ < L.subspace ⟨r + 1, hj⟩ := by
        refine lt_of_le_of_ne (L.subspace_mono (show (⟨r, hr⟩ : Fin ℓ) ≤ ⟨r + 1, hj⟩ by
          change r ≤ r + 1; omega)) fun heq => ?_
        obtain ⟨q, hq⟩ := L.nonempty ⟨r + 1, hj⟩
        have hmem := L.mem_subspace ⟨r + 1, hj⟩ q hq
        have hnot := L.notMem_prev ⟨r + 1, hj⟩ (Nat.succ_pos r) q hq
        exact hnot (by simpa [heq] using hmem)
      have hfr := Submodule.finrank_lt_finrank_of_lt hlt
      have hih : r + 1 ≤ Module.finrank ℝ (L.subspace ⟨r, hr⟩) := ih hr
      dsimp only
      omega
  have hle : ℓ ≤ k := by
    have h1 : ℓ - 1 + 1 ≤ Module.finrank ℝ (L.subspace ⟨ℓ - 1, by omega⟩) := hdim ⟨ℓ - 1, by omega⟩
    have h2 : Module.finrank ℝ (L.subspace ⟨ℓ - 1, by omega⟩) ≤ k := by
      have := Submodule.finrank_le (L.subspace ⟨ℓ - 1, by omega⟩)
      simpa [finrank_euclideanSpace_fin] using this
    omega
  exact ⟨ℓ, hpos, hle, ⟨L⟩⟩

/-- When `v` spans `ℝ^k`, the final layer subspace of any `LayerDecomposition` equals `⊤`. -/
theorem layerDecomposition_last_subspace_eq_top {n k ℓ : ℕ} (hℓ : 0 < ℓ)
    {v : Fin n → EuclideanSpace ℝ (Fin k)} {δ₀ : ℝ}
    (L : LayerDecomposition v δ₀ ℓ) (hspan : Submodule.span ℝ (Set.range v) = ⊤) :
    L.subspace ⟨ℓ - 1, by omega⟩ = ⊤ := by
  rw [eq_top_iff, ← hspan, Submodule.span_le]
  rintro _ ⟨q, rfl⟩
  have hq : q ∈ Finset.univ.biUnion L.layer := L.cover.symm ▸ Finset.mem_univ q
  obtain ⟨j, _, hqj⟩ := Finset.mem_biUnion.1 hq
  exact L.subspace_mono (show j ≤ ⟨ℓ - 1, by omega⟩ by change j.val ≤ ℓ - 1; omega)
    (L.mem_subspace j q hqj)

/-! ### Clean-hyperblock inner-product invariance (`claim:clean`, `main.tex:1139–1172`) -/

/-- **Claim `claim:clean` (`main.tex:1139–1172`)**: If `u ∈ TI_i`, `w ∈ TJ_j`, `TI_i ≤ TI_mj`,
and `TJ_j ≤ TJ_mi`, then `⟪u, w⟫_ℝ = ⟪u|_{T_{[i], m(i)}}, w|_{T_{m(j), [j]}}⟫_ℝ`. -/
theorem inner_eq_inner_proj_of_clean {k : ℕ}
    {TI_i TI_mj TJ_j TJ_mi : Submodule ℝ (EuclideanSpace ℝ (Fin k))}
    (hTI : TI_i ≤ TI_mj) (hTJ : TJ_j ≤ TJ_mi)
    {u w : EuclideanSpace ℝ (Fin k)} (hu : u ∈ TI_i) (hw : w ∈ TJ_j) :
    ⟪u, w⟫_ℝ =
      ⟪(projectedSubspace TI_i TJ_mi).starProjection u,
        (projectedSubspace TI_mj TJ_j).starProjection w⟫_ℝ := by
  let Tu := projectedSubspace TI_i TJ_mi
  let Tw := projectedSubspace TI_mj TJ_j
  -- Step 1: `u - Tu.starProjection u` is orthogonal to `w`.
  have h1 : ⟪u - Tu.starProjection u, w⟫_ℝ = 0 := by
    have huDiffMem : u - Tu.starProjection u ∈ TI_i :=
      TI_i.sub_mem hu
        (projectedSubspace_le_left TI_i TJ_mi (Submodule.starProjection_apply_mem Tu u))
    have huDiffOrth : u - Tu.starProjection u ∈ Tuᗮ :=
      Submodule.sub_starProjection_mem_orthogonal u
    have hwProjMem : TI_i.starProjection w ∈ Tu := mem_projectedSubspace_iff.2 ⟨w, hTJ hw, rfl⟩
    have hwOrth : w - TI_i.starProjection w ∈ TI_iᗮ :=
      Submodule.sub_starProjection_mem_orthogonal w
    have ha : ⟪u - Tu.starProjection u, TI_i.starProjection w⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal' _ _).1 huDiffOrth _ hwProjMem
    have hb : ⟪u - Tu.starProjection u, w - TI_i.starProjection w⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal' _ _).1 hwOrth _ huDiffMem
    have hsplit : w = TI_i.starProjection w + (w - TI_i.starProjection w) := by abel
    conv_lhs => rw [hsplit]
    rw [inner_add_right, ha, hb, add_zero]
  have hstep1 : ⟪u, w⟫_ℝ = ⟪Tu.starProjection u, w⟫_ℝ := by
    have hsplit : u = Tu.starProjection u + (u - Tu.starProjection u) := by abel
    conv_lhs => rw [hsplit]
    rw [inner_add_left, h1, add_zero]
  -- Step 2: `Tw.starProjection w = TI_mj.starProjection w`, so `w - Tw.starProjection w ⊥ Tu`.
  have hTwEq : Tw.starProjection w = TI_mj.starProjection w := by
    have hmem : TI_mj.starProjection w ∈ Tw := mem_projectedSubspace_iff.2 ⟨w, hw, rfl⟩
    have horth : w - TI_mj.starProjection w ∈ Twᗮ :=
      Submodule.orthogonal_le (projectedSubspace_le_left TI_mj TJ_j)
        (Submodule.sub_starProjection_mem_orthogonal w)
    have hzero : Tw.starProjection (w - TI_mj.starProjection w) = 0 := by
      set z := w - TI_mj.starProjection w
      have h1 : ⟪z, Tw.starProjection z⟫_ℝ = 0 :=
        (Submodule.mem_orthogonal' _ _).1 horth _ (Submodule.starProjection_apply_mem Tw z)
      have h2 : ⟪z - Tw.starProjection z, Tw.starProjection z⟫_ℝ = 0 :=
        (Submodule.mem_orthogonal' _ _).1 (Submodule.sub_starProjection_mem_orthogonal z) _
          (Submodule.starProjection_apply_mem Tw z)
      rw [inner_sub_left, h1, zero_sub, neg_eq_zero] at h2
      exact inner_self_eq_zero.1 h2
    have hsplit : w = TI_mj.starProjection w + (w - TI_mj.starProjection w) := by abel
    conv_lhs => rw [hsplit]
    rw [map_add, Submodule.starProjection_eq_self_iff.2 hmem, hzero, add_zero]
  have h2 : ⟪Tu.starProjection u, w - Tw.starProjection w⟫_ℝ = 0 := by
    rw [hTwEq, real_inner_comm]
    have huMem : Tu.starProjection u ∈ TI_mj :=
      hTI (projectedSubspace_le_left TI_i TJ_mi (Submodule.starProjection_apply_mem Tu u))
    exact (Submodule.mem_orthogonal' _ _).1 (Submodule.sub_starProjection_mem_orthogonal w) _ huMem
  rw [hstep1]
  have hsplit : w = Tw.starProjection w + (w - Tw.starProjection w) := by abel
  conv_lhs => rw [hsplit]
  rw [inner_add_right, h2, add_zero]

/-! ### Superlayers, Superblocks, Hyperblocks & `claim:half-clean` (`main.tex:991–1043`) -/

/-- Two layer indices belong to the same superlayer when no super-separation
(`sz (r + 1) < δ₂ * sz r`) occurs strictly between them (`main.tex:992–997`). -/
@[expose] def SameSuperlayer {ℓ : ℕ} (sz : Fin ℓ → ℕ) (δ₂ : ℝ) (i₁ i₂ : Fin ℓ) : Prop :=
  ∀ (r : ℕ) (hr1 : r + 1 < ℓ),
    min i₁.val i₂.val ≤ r → r < max i₁.val i₂.val →
    δ₂ * (sz ⟨r, by omega⟩ : ℝ) ≤ (sz ⟨r + 1, hr1⟩ : ℝ)

/-- Reflexivity of `SameSuperlayer`. -/
theorem SameSuperlayer.refl {ℓ : ℕ} {sz : Fin ℓ → ℕ} {δ₂ : ℝ} (i : Fin ℓ) :
    SameSuperlayer sz δ₂ i i := fun _ _ h1 h2 => by simp at h1 h2; omega

/-- Symmetry of `SameSuperlayer`. -/
theorem SameSuperlayer.symm {ℓ : ℕ} {sz : Fin ℓ → ℕ} {δ₂ : ℝ} {i₁ i₂ : Fin ℓ}
    (h : SameSuperlayer sz δ₂ i₁ i₂) : SameSuperlayer sz δ₂ i₂ i₁ := fun r hr h1 h2 =>
  h r hr (by rwa [min_comm]) (by rwa [max_comm])

/-- Transitivity of `SameSuperlayer`. -/
theorem SameSuperlayer.trans {ℓ : ℕ} {sz : Fin ℓ → ℕ} {δ₂ : ℝ} {i₁ i₂ i₃ : Fin ℓ}
    (h12 : SameSuperlayer sz δ₂ i₁ i₂) (h23 : SameSuperlayer sz δ₂ i₂ i₃) :
    SameSuperlayer sz δ₂ i₁ i₃ := by
  intro r hr hlo hhi
  by_cases hmid : r < i₂.val
  · by_cases h1 : i₁.val ≤ r
    · exact h12 r hr (le_trans (min_le_left _ _) h1) (lt_of_lt_of_le hmid (le_max_right _ _))
    · have h3 : i₃.val ≤ r := by omega
      exact h23 r hr (le_trans (min_le_right _ _) h3) (lt_of_lt_of_le hmid (le_max_left _ _))
  · by_cases h1 : r < i₁.val
    · exact h12 r hr (le_trans (min_le_right _ _) (not_lt.1 hmid))
        (lt_of_lt_of_le h1 (le_max_left _ _))
    · have h3 : r < i₃.val := by omega
      exact h23 r hr (le_trans (min_le_left _ _) (not_lt.1 hmid))
        (lt_of_lt_of_le h3 (le_max_right _ _))

/-- The superlayer containing `i` as a `Finset (Fin ℓ)`. -/
noncomputable def superlayerOf {ℓ : ℕ} (sz : Fin ℓ → ℕ) (δ₂ : ℝ) (i : Fin ℓ) : Finset (Fin ℓ) := by
  classical
  exact Finset.univ.filter fun i' => SameSuperlayer sz δ₂ i i'

/-- Membership in `superlayerOf`. -/
theorem mem_superlayerOf {ℓ : ℕ} {sz : Fin ℓ → ℕ} {δ₂ : ℝ} {i i' : Fin ℓ} :
    i' ∈ superlayerOf sz δ₂ i ↔ SameSuperlayer sz δ₂ i i' := by
  classical
  simp [superlayerOf]

/-- Within a superlayer, sizes of non-increasing layers differ by at most a factor `δ₂ ^ ℓ`. -/
theorem superlayer_size_ratio {ℓ : ℕ} {sz : Fin ℓ → ℕ} {δ₂ : ℝ}
    (hδ₂ : 0 ≤ δ₂) (hδ₂le : δ₂ ≤ 1)
    (hanti : Antitone sz) {i₁ i₂ : Fin ℓ} (hsame : SameSuperlayer sz δ₂ i₁ i₂) :
    δ₂ ^ ℓ * (sz i₁ : ℝ) ≤ (sz i₂ : ℝ) := by
  rcases le_total i₁.val i₂.val with hle | hge
  · have hstep : ∀ d : ℕ, ∀ (a : ℕ) (ha : a + d < ℓ),
        i₁.val ≤ a → a + d ≤ i₂.val →
        δ₂ ^ d * (sz ⟨a, by omega⟩ : ℝ) ≤ (sz ⟨a + d, ha⟩ : ℝ) := by
      intro d
      induction d with
      | zero => intro a _ _ _; simp
      | succ m ih =>
        intro a ha hlo hhi
        have h1 := ih a (by omega) hlo (by omega)
        have h2 := hsame (a + m) ha (by omega) (by omega)
        calc δ₂ ^ (m + 1) * (sz ⟨a, by omega⟩ : ℝ)
            = δ₂ * (δ₂ ^ m * (sz ⟨a, by omega⟩ : ℝ)) := by rw [pow_succ']; ring
          _ ≤ δ₂ * (sz ⟨a + m, by omega⟩ : ℝ) := mul_le_mul_of_nonneg_left h1 hδ₂
          _ ≤ (sz ⟨a + m + 1, ha⟩ : ℝ) := h2
    have hmain := hstep (i₂.val - i₁.val) i₁.val (by omega) le_rfl (by omega)
    have hpow : δ₂ ^ ℓ ≤ δ₂ ^ (i₂.val - i₁.val) :=
      pow_le_pow_of_le_one hδ₂ hδ₂le (by omega)
    have hfin : (⟨i₁.val + (i₂.val - i₁.val), by omega⟩ : Fin ℓ) = i₂ :=
      Fin.ext (by dsimp only; omega)
    rw [hfin] at hmain
    exact (mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _)).trans hmain
  · have hleSz : (sz i₁ : ℝ) ≤ (sz i₂ : ℝ) := Nat.cast_le.2 (hanti hge)
    have hpow : δ₂ ^ ℓ ≤ 1 := pow_le_one₀ hδ₂ hδ₂le
    nlinarith [Nat.cast_nonneg (α := ℝ) (sz i₁)]

/-- Across a super-separation boundary (`i₁ < i₂` in distinct superlayers), `sz i₂ < δ₂ * sz i₁`. -/
theorem lt_mul_of_not_sameSuperlayer {ℓ : ℕ} {sz : Fin ℓ → ℕ} {δ₂ : ℝ} (hδ₂ : 0 ≤ δ₂)
    (hanti : Antitone sz) {i₁ i₂ : Fin ℓ} (hlt : i₁ < i₂) (hnot : ¬ SameSuperlayer sz δ₂ i₁ i₂) :
    (sz i₂ : ℝ) < δ₂ * (sz i₁ : ℝ) := by
  unfold SameSuperlayer at hnot
  push Not at hnot
  obtain ⟨r, hr, hlo, hhi, hsep⟩ := hnot
  have hmin : min i₁.val i₂.val = i₁.val := min_eq_left hlt.le
  have hmax : max i₁.val i₂.val = i₂.val := max_eq_right hlt.le
  have hr1 : i₁.val ≤ r := by omega
  have hr2 : r + 1 ≤ i₂.val := by omega
  have hle1 : (sz i₂ : ℝ) ≤ (sz ⟨r + 1, hr⟩ : ℝ) := Nat.cast_le.2 (hanti hr2)
  have hle2 : (sz ⟨r, by omega⟩ : ℝ) ≤ (sz i₁ : ℝ) := Nat.cast_le.2 (hanti hr1)
  exact lt_of_le_of_lt hle1 (lt_of_lt_of_le hsep (mul_le_mul_of_nonneg_left hle2 hδ₂))

/-- Classification of the superblock containing block `(i, j)` (`main.tex:1000`):
`.clean` if every block in the superblock is clean, `.dirty` if every block is dirty,
`.halfClean` otherwise. -/
noncomputable def classifySuperblock {ℓR ℓC : ℕ} (szR : Fin ℓR → ℕ) (szC : Fin ℓC → ℕ)
    (opt ε₁ δ₂ : ℝ) (i : Fin ℓR) (j : Fin ℓC) : BlockStatus := by
  classical
  exact if ∀ i' ∈ superlayerOf szR δ₂ i, ∀ j' ∈ superlayerOf szC δ₂ j,
      classifyBlock opt ε₁ (szR i' * szC j') = .clean then .clean
    else if ∀ i' ∈ superlayerOf szR δ₂ i, ∀ j' ∈ superlayerOf szC δ₂ j,
      classifyBlock opt ε₁ (szR i' * szC j') = .dirty then .dirty
    else .halfClean

/-- `classifySuperblock` depends only on the row and column superlayers. -/
theorem classifySuperblock_congr {ℓR ℓC : ℕ} {szR : Fin ℓR → ℕ} {szC : Fin ℓC → ℕ}
    {opt ε₁ δ₂ : ℝ} {i₁ i₂ : Fin ℓR} {j₁ j₂ : Fin ℓC}
    (hi : SameSuperlayer szR δ₂ i₁ i₂) (hj : SameSuperlayer szC δ₂ j₁ j₂) :
    classifySuperblock szR szC opt ε₁ δ₂ i₁ j₁ =
      classifySuperblock szR szC opt ε₁ δ₂ i₂ j₂ := by
  classical
  have hR : superlayerOf szR δ₂ i₁ = superlayerOf szR δ₂ i₂ := by
    ext x; simp only [mem_superlayerOf]; exact ⟨fun h => hi.symm.trans h, fun h => hi.trans h⟩
  have hC : superlayerOf szC δ₂ j₁ = superlayerOf szC δ₂ j₂ := by
    ext y; simp only [mem_superlayerOf]; exact ⟨fun h => hj.symm.trans h, fun h => hj.trans h⟩
  simp only [classifySuperblock, hR, hC]

/-- Characterization of clean superblocks. -/
theorem classifySuperblock_eq_clean_iff {ℓR ℓC : ℕ} {szR : Fin ℓR → ℕ} {szC : Fin ℓC → ℕ}
    {opt ε₁ δ₂ : ℝ} {i : Fin ℓR} {j : Fin ℓC} :
    classifySuperblock szR szC opt ε₁ δ₂ i j = .clean ↔
      ∀ i' ∈ superlayerOf szR δ₂ i, ∀ j' ∈ superlayerOf szC δ₂ j,
        classifyBlock opt ε₁ (szR i' * szC j') = .clean := by
  classical
  unfold classifySuperblock
  split_ifs <;> simp_all

/-- Characterization of dirty superblocks. -/
theorem classifySuperblock_eq_dirty_iff {ℓR ℓC : ℕ} {szR : Fin ℓR → ℕ} {szC : Fin ℓC → ℕ}
    {opt ε₁ δ₂ : ℝ} {i : Fin ℓR} {j : Fin ℓC} :
    classifySuperblock szR szC opt ε₁ δ₂ i j = .dirty ↔
      ∀ i' ∈ superlayerOf szR δ₂ i, ∀ j' ∈ superlayerOf szC δ₂ j,
        classifyBlock opt ε₁ (szR i' * szC j') = .dirty := by
  classical
  unfold classifySuperblock
  split_ifs with hC hD
  · constructor
    · intro h; cases h
    · intro hD'
      have h1 := hC i (mem_superlayerOf.2 (SameSuperlayer.refl i))
        j (mem_superlayerOf.2 (SameSuperlayer.refl j))
      have h2 := hD' i (mem_superlayerOf.2 (SameSuperlayer.refl i))
        j (mem_superlayerOf.2 (SameSuperlayer.refl j))
      rw [h1] at h2; cases h2
  · exact ⟨fun _ => hD, fun _ => rfl⟩
  · exact ⟨fun h => (by cases h), fun h => absurd h hD⟩

/-- Characterization of half-clean superblocks: contains at least one non-clean block and at least
one non-dirty block. -/
theorem halfClean_superblock_witnesses {ℓR ℓC : ℕ} {szR : Fin ℓR → ℕ} {szC : Fin ℓC → ℕ}
    {opt ε₁ δ₂ : ℝ} (hε₁ : 0 < ε₁) (hε₁le : ε₁ ≤ 1) (hopt : 0 ≤ opt)
    {i : Fin ℓR} {j : Fin ℓC}
    (hhc : classifySuperblock szR szC opt ε₁ δ₂ i j = .halfClean) :
    (∃ i₁ ∈ superlayerOf szR δ₂ i, ∃ j₁ ∈ superlayerOf szC δ₂ j,
      ε₁ * opt ≤ (szR i₁ : ℝ) * (szC j₁ : ℝ)) ∧
    (∃ i₂ ∈ superlayerOf szR δ₂ i, ∃ j₂ ∈ superlayerOf szC δ₂ j,
      (szR i₂ : ℝ) * (szC j₂ : ℝ) ≤ opt / ε₁) := by
  classical
  unfold classifySuperblock at hhc
  split_ifs at hhc with hC hD
  push Not at hC hD
  refine ⟨?_, ?_⟩
  · obtain ⟨i₁, hi₁, j₁, hj₁, hnd⟩ := hD
    refine ⟨i₁, hi₁, j₁, hj₁, ?_⟩
    rw [ne_eq, classifyBlock_eq_dirty_iff] at hnd
    push Not at hnd
    by_cases hgt : opt / ε₁ < ((szR i₁ * szC j₁ : ℕ) : ℝ)
    · have hle : ε₁ * opt ≤ opt / ε₁ := by
        rw [le_div_iff₀ hε₁]
        have hsq : ε₁ ^ 2 ≤ 1 := pow_le_one₀ hε₁.le hε₁le
        nlinarith
      have hgt' : opt / ε₁ < (szR i₁ : ℝ) * (szC j₁ : ℝ) := by simpa [Nat.cast_mul] using hgt
      linarith
    · have := hnd (not_lt.1 hgt)
      simpa [Nat.cast_mul] using this
  · obtain ⟨i₂, hi₂, j₂, hj₂, hnc⟩ := hC
    refine ⟨i₂, hi₂, j₂, hj₂, ?_⟩
    rw [ne_eq, classifyBlock_eq_clean_iff] at hnc
    have := not_lt.1 hnc
    simpa [Nat.cast_mul] using this

/-- Every block `(i, j)` in a half-clean superblock has size within
`[δ₂^{ℓR + ℓC} ε₁ opt, opt / (δ₂^{ℓR + ℓC} ε₁)]`. -/
theorem halfClean_superblock_entry_bounds {ℓR ℓC : ℕ} {szR : Fin ℓR → ℕ} {szC : Fin ℓC → ℕ}
    {opt ε₁ δ₂ : ℝ} (hε₁ : 0 < ε₁) (hε₁le : ε₁ ≤ 1) (hδ₂ : 0 < δ₂) (hδ₂le : δ₂ ≤ 1)
    (hopt : 0 ≤ opt) (hantiR : Antitone szR) (hantiC : Antitone szC)
    {i : Fin ℓR} {j : Fin ℓC}
    (hhc : classifySuperblock szR szC opt ε₁ δ₂ i j = .halfClean) :
    δ₂ ^ (ℓR + ℓC) * ε₁ * opt ≤ (szR i : ℝ) * (szC j : ℝ) ∧
    (szR i : ℝ) * (szC j : ℝ) ≤ opt / (δ₂ ^ (ℓR + ℓC) * ε₁) := by
  obtain ⟨⟨i₁, hi₁, j₁, hj₁, hge⟩, ⟨i₂, hi₂, j₂, hj₂, hle⟩⟩ :=
    halfClean_superblock_witnesses hε₁ hε₁le hopt hhc
  have h1R := superlayer_size_ratio hδ₂.le hδ₂le hantiR (mem_superlayerOf.1 hi₁).symm
  have h1C := superlayer_size_ratio hδ₂.le hδ₂le hantiC (mem_superlayerOf.1 hj₁).symm
  have h2R := superlayer_size_ratio hδ₂.le hδ₂le hantiR (mem_superlayerOf.1 hi₂)
  have h2C := superlayer_size_ratio hδ₂.le hδ₂le hantiC (mem_superlayerOf.1 hj₂)
  refine ⟨?_, ?_⟩
  · calc δ₂ ^ (ℓR + ℓC) * ε₁ * opt
        = (δ₂ ^ ℓR * δ₂ ^ ℓC) * (ε₁ * opt) := by rw [pow_add]; ring
      _ ≤ (δ₂ ^ ℓR * δ₂ ^ ℓC) * ((szR i₁ : ℝ) * (szC j₁ : ℝ)) := by gcongr
      _ = (δ₂ ^ ℓR * (szR i₁ : ℝ)) * (δ₂ ^ ℓC * (szC j₁ : ℝ)) := by ring
      _ ≤ (szR i : ℝ) * (szC j : ℝ) := mul_le_mul h1R h1C (by positivity) (Nat.cast_nonneg _)
  · rw [le_div_iff₀ (by positivity)]
    calc (szR i : ℝ) * (szC j : ℝ) * (δ₂ ^ (ℓR + ℓC) * ε₁)
        = ((δ₂ ^ ℓR * (szR i : ℝ)) * (δ₂ ^ ℓC * (szC j : ℝ))) * ε₁ := by rw [pow_add]; ring
      _ ≤ ((szR i₂ : ℝ) * (szC j₂ : ℝ)) * ε₁ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul h2R h2C (by positivity) (Nat.cast_nonneg _)) hε₁.le
      _ ≤ (opt / ε₁) * ε₁ := mul_le_mul_of_nonneg_right hle hε₁.le
      _ = opt := div_mul_cancel₀ opt hε₁.ne'

/-- Adjacency of half-clean superblocks sharing either a row superlayer or a column superlayer
(`main.tex:1008`). -/
def HalfCleanAdj {ℓR ℓC : ℕ} (szR : Fin ℓR → ℕ) (szC : Fin ℓC → ℕ) (opt ε₁ δ₂ : ℝ)
    (p q : Fin ℓR × Fin ℓC) : Prop :=
  classifySuperblock szR szC opt ε₁ δ₂ p.1 p.2 = .halfClean ∧
  classifySuperblock szR szC opt ε₁ δ₂ q.1 q.2 = .halfClean ∧
  (SameSuperlayer szR δ₂ p.1 q.1 ∨ SameSuperlayer szC δ₂ p.2 q.2)

/-- Connected-component reachability among half-clean superblocks (`main.tex:1009`). -/
def HalfCleanReach {ℓR ℓC : ℕ} (szR : Fin ℓR → ℕ) (szC : Fin ℓC → ℕ) (opt ε₁ δ₂ : ℝ)
    (p q : Fin ℓR × Fin ℓC) : Prop :=
  Relation.ReflTransGen (HalfCleanAdj szR szC opt ε₁ δ₂) p q

/-- Symmetry of `HalfCleanAdj`. -/
theorem HalfCleanAdj.symm {ℓR ℓC : ℕ} {szR : Fin ℓR → ℕ} {szC : Fin ℓC → ℕ} {opt ε₁ δ₂ : ℝ}
    {p q : Fin ℓR × Fin ℓC} (h : HalfCleanAdj szR szC opt ε₁ δ₂ p q) :
    HalfCleanAdj szR szC opt ε₁ δ₂ q p :=
  ⟨h.2.1, h.1, h.2.2.imp SameSuperlayer.symm SameSuperlayer.symm⟩

/-- Symmetry of `HalfCleanReach`. -/
theorem HalfCleanReach.symm {ℓR ℓC : ℕ} {szR : Fin ℓR → ℕ} {szC : Fin ℓC → ℕ} {opt ε₁ δ₂ : ℝ}
    {p q : Fin ℓR × Fin ℓC} (h : HalfCleanReach szR szC opt ε₁ δ₂ p q) :
    HalfCleanReach szR szC opt ε₁ δ₂ q p := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head hbc.symm ih

/-- Across a single `HalfCleanAdj` step, both row and column sizes change by a factor at most
`1 / (δ₂^{3(ℓR + ℓC)} ε₁²)`. -/
private theorem halfCleanAdj_size_ratio {ℓR ℓC : ℕ} {szR : Fin ℓR → ℕ} {szC : Fin ℓC → ℕ}
    {opt ε₁ δ₂ : ℝ} (hε₁ : 0 < ε₁) (hε₁le : ε₁ ≤ 1) (hδ₂ : 0 < δ₂) (hδ₂le : δ₂ ≤ 1)
    (hopt : 0 < opt) (hposR : ∀ i, 0 < szR i) (hposC : ∀ j, 0 < szC j)
    (hantiR : Antitone szR) (hantiC : Antitone szC)
    {p q : Fin ℓR × Fin ℓC} (hadj : HalfCleanAdj szR szC opt ε₁ δ₂ p q) :
    (szR q.1 : ℝ) ≤ (szR p.1 : ℝ) / (δ₂ ^ (3 * (ℓR + ℓC)) * ε₁ ^ 2) ∧
    (szC q.2 : ℝ) ≤ (szC p.2 : ℝ) / (δ₂ ^ (3 * (ℓR + ℓC)) * ε₁ ^ 2) := by
  have hp := halfClean_superblock_entry_bounds hε₁ hε₁le hδ₂ hδ₂le hopt.le hantiR hantiC hadj.1
  have hq := halfClean_superblock_entry_bounds hε₁ hε₁le hδ₂ hδ₂le hopt.le hantiR hantiC hadj.2.1
  have hpRpos : (0 : ℝ) < (szR p.1 : ℝ) := Nat.cast_pos.2 (hposR p.1)
  have hpCpos : (0 : ℝ) < (szC p.2 : ℝ) := Nat.cast_pos.2 (hposC p.2)
  have hqRpos : (0 : ℝ) < (szR q.1 : ℝ) := Nat.cast_pos.2 (hposR q.1)
  have hqCpos : (0 : ℝ) < (szC q.2 : ℝ) := Nat.cast_pos.2 (hposC q.2)
  have hM : (szR q.1 : ℝ) * (szC q.2 : ℝ) * (δ₂ ^ (2 * (ℓR + ℓC)) * ε₁ ^ 2) ≤
      (szR p.1 : ℝ) * (szC p.2 : ℝ) := by
    have h1 : (szR q.1 : ℝ) * (szC q.2 : ℝ) * (δ₂ ^ (ℓR + ℓC) * ε₁) ≤ opt :=
      (le_div_iff₀ (by positivity)).1 hq.2
    have h2 : opt * (δ₂ ^ (ℓR + ℓC) * ε₁) ≤ (szR p.1 : ℝ) * (szC p.2 : ℝ) := by
      linarith [hp.1]
    calc (szR q.1 : ℝ) * (szC q.2 : ℝ) * (δ₂ ^ (2 * (ℓR + ℓC)) * ε₁ ^ 2)
        = ((szR q.1 : ℝ) * (szC q.2 : ℝ) * (δ₂ ^ (ℓR + ℓC) * ε₁)) * (δ₂ ^ (ℓR + ℓC) * ε₁) := by
          rw [two_mul, pow_add]; ring
      _ ≤ opt * (δ₂ ^ (ℓR + ℓC) * ε₁) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ (szR p.1 : ℝ) * (szC p.2 : ℝ) := h2
  have hpowR : δ₂ ^ (3 * (ℓR + ℓC)) ≤ δ₂ ^ (2 * (ℓR + ℓC)) * δ₂ ^ ℓR := by
    rw [← pow_add]; exact pow_le_pow_of_le_one hδ₂.le hδ₂le (by omega)
  have hpowC : δ₂ ^ (3 * (ℓR + ℓC)) ≤ δ₂ ^ (2 * (ℓR + ℓC)) * δ₂ ^ ℓC := by
    rw [← pow_add]; exact pow_le_pow_of_le_one hδ₂.le hδ₂le (by omega)
  have hpowR' : δ₂ ^ (3 * (ℓR + ℓC)) * ε₁ ^ 2 ≤ δ₂ ^ ℓR := by
    have h1 : δ₂ ^ (3 * (ℓR + ℓC)) ≤ δ₂ ^ ℓR := pow_le_pow_of_le_one hδ₂.le hδ₂le (by omega)
    have h2 : ε₁ ^ 2 ≤ 1 := pow_le_one₀ hε₁.le hε₁le
    nlinarith [pow_nonneg hδ₂.le ℓR, sq_nonneg ε₁]
  have hpowC' : δ₂ ^ (3 * (ℓR + ℓC)) * ε₁ ^ 2 ≤ δ₂ ^ ℓC := by
    have h1 : δ₂ ^ (3 * (ℓR + ℓC)) ≤ δ₂ ^ ℓC := pow_le_pow_of_le_one hδ₂.le hδ₂le (by omega)
    have h2 : ε₁ ^ 2 ≤ 1 := pow_le_one₀ hε₁.le hε₁le
    nlinarith [pow_nonneg hδ₂.le ℓC, sq_nonneg ε₁]
  rcases hadj.2.2 with hsameR | hsameC
  · have hR1 := superlayer_size_ratio hδ₂.le hδ₂le hantiR hsameR.symm
    have hR2 := superlayer_size_ratio hδ₂.le hδ₂le hantiR hsameR
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_left hpowR' hqRpos.le).trans (by linarith)
    · rw [le_div_iff₀ (by positivity)]
      have hprod : (szR p.1 : ℝ) * ((szC q.2 : ℝ) * (δ₂ ^ (3 * (ℓR + ℓC)) * ε₁ ^ 2)) ≤
          (szR p.1 : ℝ) * (szC p.2 : ℝ) := by
        calc (szR p.1 : ℝ) * ((szC q.2 : ℝ) * (δ₂ ^ (3 * (ℓR + ℓC)) * ε₁ ^ 2))
            ≤ (szR p.1 : ℝ) * ((szC q.2 : ℝ) * ((δ₂ ^ (2 * (ℓR + ℓC)) * δ₂ ^ ℓR) * ε₁ ^ 2)) := by
              gcongr
          _ = (δ₂ ^ ℓR * (szR p.1 : ℝ)) * ((szC q.2 : ℝ) * (δ₂ ^ (2 * (ℓR + ℓC)) * ε₁ ^ 2)) := by
              ring
          _ ≤ (szR q.1 : ℝ) * ((szC q.2 : ℝ) * (δ₂ ^ (2 * (ℓR + ℓC)) * ε₁ ^ 2)) :=
              mul_le_mul_of_nonneg_right hR2 (by positivity)
          _ = (szR q.1 : ℝ) * (szC q.2 : ℝ) * (δ₂ ^ (2 * (ℓR + ℓC)) * ε₁ ^ 2) := by ring
          _ ≤ (szR p.1 : ℝ) * (szC p.2 : ℝ) := hM
      exact le_of_mul_le_mul_left hprod hpRpos
  · have hC1 := superlayer_size_ratio hδ₂.le hδ₂le hantiC hsameC.symm
    have hC2 := superlayer_size_ratio hδ₂.le hδ₂le hantiC hsameC
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ (by positivity)]
      have hprod : (szC p.2 : ℝ) * ((szR q.1 : ℝ) * (δ₂ ^ (3 * (ℓR + ℓC)) * ε₁ ^ 2)) ≤
          (szC p.2 : ℝ) * (szR p.1 : ℝ) := by
        calc (szC p.2 : ℝ) * ((szR q.1 : ℝ) * (δ₂ ^ (3 * (ℓR + ℓC)) * ε₁ ^ 2))
            ≤ (szC p.2 : ℝ) * ((szR q.1 : ℝ) * ((δ₂ ^ (2 * (ℓR + ℓC)) * δ₂ ^ ℓC) * ε₁ ^ 2)) := by
              gcongr
          _ = (δ₂ ^ ℓC * (szC p.2 : ℝ)) * ((szR q.1 : ℝ) * (δ₂ ^ (2 * (ℓR + ℓC)) * ε₁ ^ 2)) := by
              ring
          _ ≤ (szC q.2 : ℝ) * ((szR q.1 : ℝ) * (δ₂ ^ (2 * (ℓR + ℓC)) * ε₁ ^ 2)) :=
              mul_le_mul_of_nonneg_right hC2 (by positivity)
          _ = (szR q.1 : ℝ) * (szC q.2 : ℝ) * (δ₂ ^ (2 * (ℓR + ℓC)) * ε₁ ^ 2) := by ring
          _ ≤ (szR p.1 : ℝ) * (szC p.2 : ℝ) := hM
          _ = (szC p.2 : ℝ) * (szR p.1 : ℝ) := mul_comm _ _
      exact le_of_mul_le_mul_left hprod hpCpos
    · rw [le_div_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_left hpowC' hqCpos.le).trans (by linarith)

/-- Any pair reachable in `HalfCleanAdj` is connected by a chain of length at most `2 * ℓR`
(and at most `2 * ℓC`, hence at most `ℓR + ℓC`), because visiting any row index 3 times allows
shortcutting directly across the shared row. -/
private theorem exists_short_halfClean_path {ℓR ℓC : ℕ} {szR : Fin ℓR → ℕ} {szC : Fin ℓC → ℕ}
    {opt ε₁ δ₂ : ℝ} {p q : Fin ℓR × Fin ℓC}
    (h : HalfCleanReach szR szC opt ε₁ δ₂ p q) :
    ∃ L : List (Fin ℓR × Fin ℓC),
      L.length ≤ ℓR + ℓC ∧ L.head? = some p ∧ L.getLast? = some q ∧
      L.IsChain (HalfCleanAdj szR szC opt ε₁ δ₂) := by
  classical
  let R := HalfCleanAdj szR szC opt ε₁ δ₂
  have hex : ∃ n : ℕ, ∃ L : List (Fin ℓR × Fin ℓC),
      L.length = n ∧ L.head? = some p ∧ L.getLast? = some q ∧ L.IsChain R := by
    induction h with
    | refl => exact ⟨1, [p], rfl, rfl, rfl, List.isChain_singleton p⟩
    | @tail b c _ hbc ih =>
      obtain ⟨_, L, rfl, hhead, hlast, hch⟩ := ih
      refine ⟨L.length + 1, L ++ [c], by simp, ?_, by simp, ?_⟩
      · cases L with
        | nil => simp at hhead
        | cons x xs => simpa using hhead
      · exact List.isChain_append.2 ⟨hch, List.isChain_singleton c, fun x hx y hy => by
          rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
          rw [hlast, Option.mem_def, Option.some.injEq] at hx
          exact hy ▸ hx ▸ hbc⟩
  let nMin := Nat.find hex
  obtain ⟨L, hLlen, hhead, hlast, hch⟩ := Nat.find_spec hex
  have hShortcut : ∀ (a c : Fin L.length), a.val + 1 < c.val →
      R (L.get a) (L.get c) → False := by
    intro a c hgap hRac
    let L' := L.take (a.val + 1) ++ L.drop c.val
    have hL'lt : L'.length < nMin := by
      simp only [L', List.length_append, List.length_take, List.length_drop, hLlen]
      omega
    have hL'head : L'.head? = some p := by
      cases L with
      | nil => exact (Nat.not_lt_zero _ a.isLt).elim
      | cons x xs => simpa [L'] using hhead
    have hL'last : L'.getLast? = some q := by
      have hneDrop : L.drop c.val ≠ [] := by simp [List.drop_eq_nil_iff, not_le.2 c.isLt]
      rw [List.getLast?_append_of_ne_nil _ hneDrop]
      simpa [List.getLast?_drop, hneDrop] using hlast
    have hL'ch : L'.IsChain R := by
      refine List.isChain_append.2 ⟨hch.take (a.val + 1), hch.drop c.val, fun x hx y hy => ?_⟩
      have hgl : (L.take (a.val + 1)).getLast? = some (L.get a) := by
        rw [List.getLast?_eq_getElem?]
        simp [List.length_take]
      have hhd : (L.drop c.val).head? = some (L.get c) := by
        rw [List.head?_drop, List.getElem?_eq_getElem c.isLt]; rfl
      rw [hgl, Option.mem_def, Option.some.injEq] at hx
      rw [hhd, Option.mem_def, Option.some.injEq] at hy
      rw [← hx, ← hy]
      exact hRac
    exact Nat.find_min hex hL'lt ⟨L', rfl, hL'head, hL'last, hL'ch⟩
  have hAllHC : ∀ (h2 : 2 ≤ L.length) (i : Fin L.length),
      classifySuperblock szR szC opt ε₁ δ₂ (L.get i).1 (L.get i).2 = .halfClean := by
    intro h2 i
    by_cases hi : i.val + 1 < L.length
    · exact (List.isChain_iff_getElem.1 hch i.val hi).1
    · have hi1 : 0 < i.val := by omega
      have hstep := List.isChain_iff_getElem.1 hch (i.val - 1) (by omega)
      have heq : L[i.val - 1 + 1]'(by omega) = L.get i := by
        simp only [List.get_eq_getElem]; congr 1; omega
      simpa [heq] using hstep.2.1
  have hLe2R : L.length ≤ 2 * ℓR := by
    by_contra hgt
    push Not at hgt
    have h2 : 2 ≤ L.length := by
      rcases Nat.eq_zero_or_pos ℓR with rfl | hRpos
      · exact Fin.elim0 p.1
      · omega
    have hsum : ∑ r : Fin ℓR, (Finset.univ.filter fun i : Fin L.length => (L.get i).1 = r).card =
        L.length := by
      simpa [Finset.card_univ, Fintype.card_fin] using
        (Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin L.length)))
          (t := (Finset.univ : Finset (Fin ℓR))) (f := fun i => (L.get i).1)
          (fun _ _ => Finset.mem_univ _)).symm
    have hex3 : ∃ r : Fin ℓR,
        3 ≤ (Finset.univ.filter fun i : Fin L.length => (L.get i).1 = r).card := by
      by_contra hall
      push Not at hall
      have hle : ∑ r : Fin ℓR,
          (Finset.univ.filter fun i : Fin L.length => (L.get i).1 = r).card ≤ 2 * ℓR := by
        calc _ ≤ ∑ _r : Fin ℓR, 2 := Finset.sum_le_sum fun r _ => Nat.le_of_lt_succ (hall r)
          _ = 2 * ℓR := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
              mul_comm]
      omega
    obtain ⟨r, hr3⟩ := hex3
    set F := Finset.univ.filter fun i : Fin L.length => (L.get i).1 = r
    have hFne : F.Nonempty := Finset.card_pos.1 (by omega)
    let a := F.min' hFne
    let c := F.max' hFne
    have haF : a ∈ F := Finset.min'_mem F hFne
    have hcF : c ∈ F := Finset.max'_mem F hFne
    have hgap : a.val + 1 < c.val := by
      have hsub : F ⊆ Finset.Icc a c := fun x hx =>
        Finset.mem_Icc.2 ⟨Finset.min'_le F x hx, Finset.le_max' F x hx⟩
      have hle : F.card ≤ (Finset.Icc a c).card := Finset.card_le_card hsub
      rw [Fin.card_Icc] at hle
      have hac : a ≤ c := Finset.min'_le F c hcF
      have hacv : a.val ≤ c.val := hac
      omega
    have haEq : (L.get a).1 = r := (Finset.mem_filter.1 haF).2
    have hcEq : (L.get c).1 = r := (Finset.mem_filter.1 hcF).2
    have hRac : R (L.get a) (L.get c) :=
      ⟨hAllHC h2 a, hAllHC h2 c, Or.inl (by rw [haEq, hcEq]; exact SameSuperlayer.refl r)⟩
    exact hShortcut a c hgap hRac
  have hLe2C : L.length ≤ 2 * ℓC := by
    by_contra hgt
    push Not at hgt
    have h2 : 2 ≤ L.length := by
      rcases Nat.eq_zero_or_pos ℓC with rfl | hCpos
      · exact Fin.elim0 p.2
      · omega
    have hsum : ∑ c : Fin ℓC, (Finset.univ.filter fun i : Fin L.length => (L.get i).2 = c).card =
        L.length := by
      simpa [Finset.card_univ, Fintype.card_fin] using
        (Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin L.length)))
          (t := (Finset.univ : Finset (Fin ℓC))) (f := fun i => (L.get i).2)
          (fun _ _ => Finset.mem_univ _)).symm
    have hex3 : ∃ c : Fin ℓC,
        3 ≤ (Finset.univ.filter fun i : Fin L.length => (L.get i).2 = c).card := by
      by_contra hall
      push Not at hall
      have hle : ∑ c : Fin ℓC,
          (Finset.univ.filter fun i : Fin L.length => (L.get i).2 = c).card ≤ 2 * ℓC := by
        calc _ ≤ ∑ _c : Fin ℓC, 2 := Finset.sum_le_sum fun c _ => Nat.le_of_lt_succ (hall c)
          _ = 2 * ℓC := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
              mul_comm]
      omega
    obtain ⟨c, hc3⟩ := hex3
    set F := Finset.univ.filter fun i : Fin L.length => (L.get i).2 = c
    have hFne : F.Nonempty := Finset.card_pos.1 (by omega)
    let a := F.min' hFne
    let b := F.max' hFne
    have haF : a ∈ F := Finset.min'_mem F hFne
    have hbF : b ∈ F := Finset.max'_mem F hFne
    have hgap : a.val + 1 < b.val := by
      have hsub : F ⊆ Finset.Icc a b := fun x hx =>
        Finset.mem_Icc.2 ⟨Finset.min'_le F x hx, Finset.le_max' F x hx⟩
      have hle : F.card ≤ (Finset.Icc a b).card := Finset.card_le_card hsub
      rw [Fin.card_Icc] at hle
      have hab : a ≤ b := Finset.min'_le F b hbF
      have habv : a.val ≤ b.val := hab
      omega
    have haEq : (L.get a).2 = c := (Finset.mem_filter.1 haF).2
    have hbEq : (L.get b).2 = c := (Finset.mem_filter.1 hbF).2
    have hRab : R (L.get a) (L.get b) :=
      ⟨hAllHC h2 a, hAllHC h2 b, Or.inr (by rw [haEq, hbEq]; exact SameSuperlayer.refl c)⟩
    exact hShortcut a b hgap hRab
  exact ⟨L, by omega, hhead, hlast, hch⟩

/-- Size distortion across any two half-clean superblocks in the same connected component:
both row and column sizes differ by at most `(δ₂^{3(ℓR + ℓC)} ε₁²)^{-(ℓR + ℓC)}`. -/
theorem halfCleanReach_size_ratio {ℓR ℓC : ℕ} {szR : Fin ℓR → ℕ} {szC : Fin ℓC → ℕ}
    {opt ε₁ δ₂ : ℝ} (hε₁ : 0 < ε₁) (hε₁le : ε₁ ≤ 1) (hδ₂ : 0 < δ₂) (hδ₂le : δ₂ ≤ 1)
    (hopt : 0 < opt) (hposR : ∀ i, 0 < szR i) (hposC : ∀ j, 0 < szC j)
    (hantiR : Antitone szR) (hantiC : Antitone szC)
    {p q : Fin ℓR × Fin ℓC} (hreach : HalfCleanReach szR szC opt ε₁ δ₂ p q) :
    (szR q.1 : ℝ) ≤ (szR p.1 : ℝ) / (δ₂ ^ (3 * (ℓR + ℓC) ^ 2) * ε₁ ^ (2 * (ℓR + ℓC))) ∧
    (szC q.2 : ℝ) ≤ (szC p.2 : ℝ) / (δ₂ ^ (3 * (ℓR + ℓC) ^ 2) * ε₁ ^ (2 * (ℓR + ℓC))) := by
  obtain ⟨L, hLlen, hhead, hlast, hch⟩ := exists_short_halfClean_path hreach
  set c := δ₂ ^ (3 * (ℓR + ℓC)) * ε₁ ^ 2
  have hcpos : 0 < c := by positivity
  have hcle : c ≤ 1 := by
    have h1 : δ₂ ^ (3 * (ℓR + ℓC)) ≤ 1 := pow_le_one₀ hδ₂.le hδ₂le
    have h2 : ε₁ ^ 2 ≤ 1 := pow_le_one₀ hε₁.le hε₁le
    nlinarith [pow_nonneg hδ₂.le (3 * (ℓR + ℓC)), sq_nonneg ε₁]
  have hChainBound : ∀ (L : List (Fin ℓR × Fin ℓC)) (p q : Fin ℓR × Fin ℓC),
      L.head? = some p → L.getLast? = some q → L.IsChain (HalfCleanAdj szR szC opt ε₁ δ₂) →
      (szR q.1 : ℝ) ≤ (szR p.1 : ℝ) / c ^ (L.length - 1) ∧
      (szC q.2 : ℝ) ≤ (szC p.2 : ℝ) / c ^ (L.length - 1) := by
    intro L
    induction L with
    | nil => intro _ _ hh; simp at hh
    | cons x xs ih =>
      intro p q hh hl hch
      have hxp : x = p := Option.some.inj (by simpa using hh)
      subst hxp
      cases xs with
      | nil =>
        have hxq : x = q := Option.some.inj (by simpa using hl)
        subst hxq; simp
      | cons y ys =>
        have hxy : HalfCleanAdj szR szC opt ε₁ δ₂ x y := (List.isChain_cons_cons.1 hch).1
        have hrest : (y :: ys).IsChain (HalfCleanAdj szR szC opt ε₁ δ₂) :=
          (List.isChain_cons_cons.1 hch).2
        have hlast' : (y :: ys).getLast? = some q := by simpa using hl
        obtain ⟨hR1, hC1⟩ :=
          halfCleanAdj_size_ratio hε₁ hε₁le hδ₂ hδ₂le hopt hposR hposC hantiR hantiC hxy
        obtain ⟨hR2, hC2⟩ := ih y q rfl hlast' hrest
        have hlenEq : (x :: y :: ys).length - 1 = ((y :: ys).length - 1) + 1 := by simp
        rw [hlenEq, pow_succ]
        refine ⟨?_, ?_⟩
        · calc (szR q.1 : ℝ) ≤ (szR y.1 : ℝ) / c ^ ((y :: ys).length - 1) := hR2
            _ ≤ ((szR x.1 : ℝ) / c) / c ^ ((y :: ys).length - 1) :=
                div_le_div_of_nonneg_right hR1 (pow_nonneg hcpos.le _)
            _ = (szR x.1 : ℝ) / (c ^ ((y :: ys).length - 1) * c) := by rw [div_div, mul_comm c]
        · calc (szC q.2 : ℝ) ≤ (szC y.2 : ℝ) / c ^ ((y :: ys).length - 1) := hC2
            _ ≤ ((szC x.2 : ℝ) / c) / c ^ ((y :: ys).length - 1) :=
                div_le_div_of_nonneg_right hC1 (pow_nonneg hcpos.le _)
            _ = (szC x.2 : ℝ) / (c ^ ((y :: ys).length - 1) * c) := by rw [div_div, mul_comm c]
  obtain ⟨hR, hC⟩ := hChainBound L p q hhead hlast hch
  have hpowEq : c ^ (ℓR + ℓC) = δ₂ ^ (3 * (ℓR + ℓC) ^ 2) * ε₁ ^ (2 * (ℓR + ℓC)) := by
    simp only [c, mul_pow, ← pow_mul]
    congr 1
    congr 1
    ring
  have hpowLe : c ^ (ℓR + ℓC) ≤ c ^ (L.length - 1) :=
    pow_le_pow_of_le_one hcpos.le hcle (by omega)
  rw [← hpowEq]
  exact ⟨hR.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos hcpos _) hpowLe),
    hC.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos hcpos _) hpowLe)⟩

/-- Explicit denominator factor `C_hc(ℓR, ℓC, δ₂, ε₁) = δ₂^{O(k²)} ε₁^{O(k)}` for Claim
`claim:half-clean` (`main.tex:1024`). -/
@[expose] noncomputable def halfCleanSizeFactor (ℓR ℓC : ℕ) (ε₁ δ₂ : ℝ) : ℝ :=
  δ₂ ^ (6 * (ℓR + ℓC) ^ 2 + (ℓR + ℓC)) * ε₁ ^ (4 * (ℓR + ℓC) + 1)

/-- Positivity of `halfCleanSizeFactor`. -/
theorem halfCleanSizeFactor_pos (ℓR ℓC : ℕ) {ε₁ δ₂ : ℝ} (hε₁ : 0 < ε₁) (hδ₂ : 0 < δ₂) :
    0 < halfCleanSizeFactor ℓR ℓC ε₁ δ₂ := by
  unfold halfCleanSizeFactor; positivity

/-- `halfCleanSizeFactor` is antitone in `(ℓR, ℓC)` when `0 < ε₁ ≤ 1` and `0 < δ₂ ≤ 1`. -/
theorem halfCleanSizeFactor_ge_of_le {ℓR ℓC mR mC : ℕ} {ε₁ δ₂ : ℝ}
    (hε₁ : 0 < ε₁) (hε₁le : ε₁ ≤ 1) (hδ₂ : 0 < δ₂) (hδ₂le : δ₂ ≤ 1)
    (hR : ℓR ≤ mR) (hC : ℓC ≤ mC) :
    halfCleanSizeFactor mR mC ε₁ δ₂ ≤ halfCleanSizeFactor ℓR ℓC ε₁ δ₂ := by
  unfold halfCleanSizeFactor
  have hsq : (ℓR + ℓC) ^ 2 ≤ (mR + mC) ^ 2 := Nat.pow_le_pow_left (Nat.add_le_add hR hC) 2
  exact mul_le_mul (pow_le_pow_of_le_one hδ₂.le hδ₂le (by omega))
    (pow_le_pow_of_le_one hε₁.le hε₁le (by omega)) (by positivity) (by positivity)

/-- **Claim `claim:half-clean` (`main.tex:1023–1037`)**: Every half-clean hyperblock generated by a
half-clean superblock `(i₀, j₀)` has total area at most
`(ℓR * ℓC) * opt / halfCleanSizeFactor ℓR ℓC ε₁ δ₂ = opt / (δ₂^{O(k²)} ε₁^{O(k)})`. -/
theorem halfCleanHyperblock_card_le {ℓR ℓC : ℕ} {szR : Fin ℓR → ℕ} {szC : Fin ℓC → ℕ}
    {opt ε₁ δ₂ : ℝ} (hε₁ : 0 < ε₁) (hε₁le : ε₁ ≤ 1) (hδ₂ : 0 < δ₂) (hδ₂le : δ₂ ≤ 1)
    (hopt : 0 < opt) (hposR : ∀ i, 0 < szR i) (hposC : ∀ j, 0 < szC j)
    (hantiR : Antitone szR) (hantiC : Antitone szC)
    {i₀ : Fin ℓR} {j₀ : Fin ℓC}
    (hhc : classifySuperblock szR szC opt ε₁ δ₂ i₀ j₀ = .halfClean)
    (HR : Finset (Fin ℓR)) (HC : Finset (Fin ℓC))
    (hHR : ∀ i ∈ HR, ∃ j, HalfCleanReach szR szC opt ε₁ δ₂ (i₀, j₀) (i, j))
    (hHC : ∀ j ∈ HC, ∃ i, HalfCleanReach szR szC opt ε₁ δ₂ (i₀, j₀) (i, j)) :
    (∑ i ∈ HR, (szR i : ℝ)) * (∑ j ∈ HC, (szC j : ℝ)) ≤
      (ℓR : ℝ) * (ℓC : ℝ) * opt / halfCleanSizeFactor ℓR ℓC ε₁ δ₂ := by
  have hbase := (halfClean_superblock_entry_bounds hε₁ hε₁le hδ₂ hδ₂le hopt.le hantiR hantiC hhc).2
  set d := δ₂ ^ (3 * (ℓR + ℓC) ^ 2) * ε₁ ^ (2 * (ℓR + ℓC))
  have hdpos : 0 < d := by positivity
  have hRowLe : ∀ i ∈ HR, (szR i : ℝ) ≤ (szR i₀ : ℝ) / d := by
    intro i hi
    obtain ⟨j, hreach⟩ := hHR i hi
    exact (halfCleanReach_size_ratio hε₁ hε₁le hδ₂ hδ₂le hopt hposR hposC hantiR hantiC hreach).1
  have hColLe : ∀ j ∈ HC, (szC j : ℝ) ≤ (szC j₀ : ℝ) / d := by
    intro j hj
    obtain ⟨i, hreach⟩ := hHC j hj
    exact (halfCleanReach_size_ratio hε₁ hε₁le hδ₂ hδ₂le hopt hposR hposC hantiR hantiC hreach).2
  have hSumR : ∑ i ∈ HR, (szR i : ℝ) ≤ (ℓR : ℝ) * ((szR i₀ : ℝ) / d) := by
    calc ∑ i ∈ HR, (szR i : ℝ)
        ≤ ∑ _i ∈ HR, ((szR i₀ : ℝ) / d) := Finset.sum_le_sum hRowLe
      _ = (HR.card : ℝ) * ((szR i₀ : ℝ) / d) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (ℓR : ℝ) * ((szR i₀ : ℝ) / d) := by
          have hle : (HR.card : ℝ) ≤ (ℓR : ℝ) := by
            exact_mod_cast (Finset.card_le_univ HR).trans_eq (by simp)
          gcongr
  have hSumC : ∑ j ∈ HC, (szC j : ℝ) ≤ (ℓC : ℝ) * ((szC j₀ : ℝ) / d) := by
    calc ∑ j ∈ HC, (szC j : ℝ)
        ≤ ∑ _j ∈ HC, ((szC j₀ : ℝ) / d) := Finset.sum_le_sum hColLe
      _ = (HC.card : ℝ) * ((szC j₀ : ℝ) / d) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (ℓC : ℝ) * ((szC j₀ : ℝ) / d) := by
          have hle : (HC.card : ℝ) ≤ (ℓC : ℝ) := by
            exact_mod_cast (Finset.card_le_univ HC).trans_eq (by simp)
          gcongr
  have hfac : d * d * (δ₂ ^ (ℓR + ℓC) * ε₁) = halfCleanSizeFactor ℓR ℓC ε₁ δ₂ := by
    unfold halfCleanSizeFactor
    dsimp only [d]
    have h1 : δ₂ ^ (3 * (ℓR + ℓC) ^ 2) * δ₂ ^ (3 * (ℓR + ℓC) ^ 2) * δ₂ ^ (ℓR + ℓC) =
        δ₂ ^ (6 * (ℓR + ℓC) ^ 2 + (ℓR + ℓC)) := by
      rw [← pow_add, ← pow_add]; congr 1; ring
    have h2 : ε₁ ^ (2 * (ℓR + ℓC)) * ε₁ ^ (2 * (ℓR + ℓC)) * ε₁ = ε₁ ^ (4 * (ℓR + ℓC) + 1) := by
      rw [← pow_add, ← pow_succ]; congr 1; ring
    calc (δ₂ ^ (3 * (ℓR + ℓC) ^ 2) * ε₁ ^ (2 * (ℓR + ℓC))) *
            (δ₂ ^ (3 * (ℓR + ℓC) ^ 2) * ε₁ ^ (2 * (ℓR + ℓC))) * (δ₂ ^ (ℓR + ℓC) * ε₁)
        = (δ₂ ^ (3 * (ℓR + ℓC) ^ 2) * δ₂ ^ (3 * (ℓR + ℓC) ^ 2) * δ₂ ^ (ℓR + ℓC)) *
            (ε₁ ^ (2 * (ℓR + ℓC)) * ε₁ ^ (2 * (ℓR + ℓC)) * ε₁) := by ring
      _ = _ := by rw [h1, h2]
  calc (∑ i ∈ HR, (szR i : ℝ)) * (∑ j ∈ HC, (szC j : ℝ))
      ≤ ((ℓR : ℝ) * ((szR i₀ : ℝ) / d)) * ((ℓC : ℝ) * ((szC j₀ : ℝ) / d)) :=
        mul_le_mul hSumR hSumC (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity)
    _ = (ℓR : ℝ) * (ℓC : ℝ) * ((szR i₀ : ℝ) * (szC j₀ : ℝ)) / (d * d) := by ring
    _ ≤ (ℓR : ℝ) * (ℓC : ℝ) * (opt / (δ₂ ^ (ℓR + ℓC) * ε₁)) / (d * d) := by gcongr
    _ = (ℓR : ℝ) * (ℓC : ℝ) * opt / (d * d * (δ₂ ^ (ℓR + ℓC) * ε₁)) := by ring
    _ = (ℓR : ℝ) * (ℓC : ℝ) * opt / halfCleanSizeFactor ℓR ℓC ε₁ δ₂ := by rw [hfac]

/-! ### Hyperblock partition, purity under `δ₂ < ε₁²`, and clean frontiers `m(i), [i]` -/

/-- Row hyperblock equivalence (`main.tex:1010–1011`): two row layers belong to the same hyperblock
row class if they share a row superlayer or belong to the same connected component of half-clean
superblocks. -/
def SameRowHyper {ℓR ℓC : ℕ} (szR : Fin ℓR → ℕ) (szC : Fin ℓC → ℕ) (opt ε₁ δ₂ : ℝ)
    (i₁ i₂ : Fin ℓR) : Prop :=
  SameSuperlayer szR δ₂ i₁ i₂ ∨ ∃ j₁ j₂, HalfCleanReach szR szC opt ε₁ δ₂ (i₁, j₁) (i₂, j₂)

/-- Symmetric column hyperblock equivalence (`main.tex:1010–1011`). -/
def SameColHyper {ℓR ℓC : ℕ} (szR : Fin ℓR → ℕ) (szC : Fin ℓC → ℕ) (opt ε₁ δ₂ : ℝ)
    (j₁ j₂ : Fin ℓC) : Prop :=
  SameSuperlayer szC δ₂ j₁ j₂ ∨ ∃ i₁ i₂, HalfCleanReach szR szC opt ε₁ δ₂ (i₁, j₁) (i₂, j₂)

/-- Key consequence of `δ₂ < ε₁²` (`\eqref{eq:delta_s_1}`, `main.tex:1001–1006`): if `(i, j)` lies
in a half-clean superblock and `j'` lies in a strictly earlier (larger) column superlayer, then
`(i, j')` cannot be dirty; if `j'` lies in a strictly later (smaller) column superlayer, then
`(i, j')` cannot be clean. -/
theorem superblock_status_of_halfClean_col_shift {ℓR ℓC : ℕ}
    {szR : Fin ℓR → ℕ} {szC : Fin ℓC → ℕ} {opt ε₁ δ₂ : ℝ}
    (hε₁ : 0 < ε₁) (hε₁le : ε₁ ≤ 1) (hδ₂ : 0 < δ₂) (hδ₂lt : δ₂ < ε₁ ^ 2) (hopt : 0 < opt)
    (hantiC : Antitone szC) {i : Fin ℓR} {j j' : Fin ℓC}
    (hhc : classifySuperblock szR szC opt ε₁ δ₂ i j = .halfClean)
    (hnot : ¬ SameSuperlayer szC δ₂ j j') :
    (j' < j → classifySuperblock szR szC opt ε₁ δ₂ i j' ≠ .dirty) ∧
    (j < j' → classifySuperblock szR szC opt ε₁ δ₂ i j' ≠ .clean) := by
  obtain ⟨⟨i₁, hi₁, j₁, hj₁, hge⟩, ⟨i₂, hi₂, j₂, hj₂, hle⟩⟩ :=
    halfClean_superblock_witnesses hε₁ hε₁le hopt.le hhc
  refine ⟨fun hlt hdirty => ?_, fun hgt hclean => ?_⟩
  · have hnot1 : ¬ SameSuperlayer szC δ₂ j' j₁ := fun hs =>
      hnot (hs.trans (mem_superlayerOf.1 hj₁).symm).symm
    have hlt1 : j' < j₁ := by
      by_contra hge1
      push Not at hge1
      have hsame : SameSuperlayer szC δ₂ j j' := by
        intro r hr hlo hhi
        have hj1 := mem_superlayerOf.1 hj₁
        have hmin : min j.val j₁.val ≤ r := by
          have : j'.val < j.val := hlt
          have : j₁.val ≤ j'.val := hge1
          have : min j.val j'.val = j'.val := min_eq_right hlt.le
          omega
        have hmax : r < max j.val j₁.val := by
          have : max j.val j'.val = j.val := max_eq_left hlt.le
          omega
        exact hj1 r hr hmin hmax
      exact hnot hsame
    have hsep := lt_mul_of_not_sameSuperlayer hδ₂.le hantiC hlt1 hnot1
    have hdir : classifyBlock opt ε₁ (szR i₁ * szC j') = .dirty :=
      classifySuperblock_eq_dirty_iff.1 hdirty i₁ hi₁ j'
        (mem_superlayerOf.2 (SameSuperlayer.refl j'))
    have hdirLt : (szR i₁ : ℝ) * (szC j' : ℝ) < ε₁ * opt := by
      have := (classifyBlock_eq_dirty_iff.1 hdir).2
      simpa [Nat.cast_mul] using this
    have hbound : δ₂ * ((szR i₁ : ℝ) * (szC j' : ℝ)) < δ₂ * (ε₁ * opt) :=
      mul_lt_mul_of_pos_left hdirLt hδ₂
    have hbig : (szR i₁ : ℝ) * (szC j₁ : ℝ) ≤ (szR i₁ : ℝ) * (δ₂ * (szC j' : ℝ)) :=
      mul_le_mul_of_nonneg_left hsep.le (Nat.cast_nonneg _)
    have hcontra : ε₁ * opt < δ₂ * (ε₁ * opt) := by linarith
    have hδ₂le1 : δ₂ < 1 := lt_of_lt_of_le hδ₂lt (pow_le_one₀ hε₁.le hε₁le)
    nlinarith [mul_pos hε₁ hopt]
  · have hnot2 : ¬ SameSuperlayer szC δ₂ j₂ j' := fun hs =>
      hnot ((mem_superlayerOf.1 hj₂).trans hs)
    have hgt2 : j₂ < j' := by
      by_contra hle2
      push Not at hle2
      have hsame : SameSuperlayer szC δ₂ j j' := by
        intro r hr hlo hhi
        have hj2 := mem_superlayerOf.1 hj₂
        have hmin : min j.val j₂.val ≤ r := by
          have : min j.val j'.val = j.val := min_eq_left hgt.le
          omega
        have hmax : r < max j.val j₂.val := by
          have : max j.val j'.val = j'.val := max_eq_right hgt.le
          omega
        exact hj2 r hr hmin hmax
      exact hnot hsame
    have hsep := lt_mul_of_not_sameSuperlayer hδ₂.le hantiC hgt2 hnot2
    have hcl := classifySuperblock_eq_clean_iff.1 hclean i₂ hi₂ j'
      (mem_superlayerOf.2 (SameSuperlayer.refl j'))
    have hclGt : opt / ε₁ < (szR i₂ : ℝ) * (szC j' : ℝ) := by
      have := classifyBlock_eq_clean_iff.1 hcl
      simpa [Nat.cast_mul] using this
    have hprod : (szR i₂ : ℝ) * (szC j' : ℝ) ≤ (szR i₂ : ℝ) * (δ₂ * (szC j₂ : ℝ)) :=
      mul_le_mul_of_nonneg_left hsep.le (Nat.cast_nonneg _)
    have hupper : δ₂ * ((szR i₂ : ℝ) * (szC j₂ : ℝ)) ≤ δ₂ * (opt / ε₁) :=
      mul_le_mul_of_nonneg_left hle hδ₂.le
    have hcontra : opt / ε₁ < δ₂ * (opt / ε₁) := by linarith
    have hδ₂le1 : δ₂ < 1 := lt_of_lt_of_le hδ₂lt (pow_le_one₀ hε₁.le hε₁le)
    nlinarith [div_pos hopt hε₁]

/-- Clean-hyperblock predicate: block `(i, j)` belongs to a clean hyperblock iff every block
`(i', j')` in the same row and column hyper-classes is clean (`main.tex:1011`). -/
def IsCleanHyperblockCell {ℓR ℓC : ℕ} (szR : Fin ℓR → ℕ) (szC : Fin ℓC → ℕ)
    (opt ε₁ δ₂ : ℝ) (i : Fin ℓR) (j : Fin ℓC) : Prop :=
  ∀ i' j', SameRowHyper szR szC opt ε₁ δ₂ i i' → SameColHyper szR szC opt ε₁ δ₂ j j' →
    classifyBlock opt ε₁ (szR i' * szC j') = .clean

/-- `m(i)`: number of column layers in clean hyperblocks for row layer `i` (i.e. `0` if none, or
`j_max + 1` where `j_max` is the largest `j` with `IsCleanHyperblockCell ... i j`), matching
`main.tex:1039`. -/
noncomputable def mRow {ℓR ℓC : ℕ} (szR : Fin ℓR → ℕ) (szC : Fin ℓC → ℕ)
    (opt ε₁ δ₂ : ℝ) (i : Fin ℓR) : ℕ := by
  classical
  exact ((Finset.univ.filter fun j : Fin ℓC =>
    IsCleanHyperblockCell szR szC opt ε₁ δ₂ i j).image fun j => j.val + 1).sup id

/-- `[i]`: largest row layer index `i' : Fin ℓR` sharing the same `mRow` value (`main.tex:1040`). -/
noncomputable def repRow {ℓR ℓC : ℕ} (szR : Fin ℓR → ℕ) (szC : Fin ℓC → ℕ)
    (opt ε₁ δ₂ : ℝ) (i : Fin ℓR) : Fin ℓR :=
  (Finset.univ.filter fun i' : Fin ℓR =>
    mRow szR szC opt ε₁ δ₂ i' = mRow szR szC opt ε₁ δ₂ i).max'
    ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, rfl⟩⟩

/-- `m(j)`: symmetric clean-hyperblock frontier for column layer `j` (`main.tex:1042`). -/
noncomputable def mCol {ℓR ℓC : ℕ} (szR : Fin ℓR → ℕ) (szC : Fin ℓC → ℕ)
    (opt ε₁ δ₂ : ℝ) (j : Fin ℓC) : ℕ := by
  classical
  exact ((Finset.univ.filter fun i : Fin ℓR =>
    IsCleanHyperblockCell szR szC opt ε₁ δ₂ i j).image fun i => i.val + 1).sup id

/-- `[j]`: largest column layer index sharing the same `mCol` value (`main.tex:1042`). -/
noncomputable def repCol {ℓR ℓC : ℕ} (szR : Fin ℓR → ℕ) (szC : Fin ℓC → ℕ)
    (opt ε₁ δ₂ : ℝ) (j : Fin ℓC) : Fin ℓC :=
  (Finset.univ.filter fun j' : Fin ℓC =>
    mCol szR szC opt ε₁ δ₂ j' = mCol szR szC opt ε₁ δ₂ j).max'
    ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, rfl⟩⟩

/-- `mRow` is bounded by `ℓC`. -/
theorem mRow_le {ℓR ℓC : ℕ} (szR : Fin ℓR → ℕ) (szC : Fin ℓC → ℕ) (opt ε₁ δ₂ : ℝ) (i : Fin ℓR) :
    mRow szR szC opt ε₁ δ₂ i ≤ ℓC := by
  classical
  refine Finset.sup_le fun x hx => ?_
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hx; exact j.isLt

/-- `i ≤ repRow i`. -/
theorem le_repRow {ℓR ℓC : ℕ} (szR : Fin ℓR → ℕ) (szC : Fin ℓC → ℕ) (opt ε₁ δ₂ : ℝ) (i : Fin ℓR) :
    i ≤ repRow szR szC opt ε₁ δ₂ i := by
  let S : Finset (Fin ℓR) :=
    Finset.univ.filter fun i' : Fin ℓR => mRow szR szC opt ε₁ δ₂ i' = mRow szR szC opt ε₁ δ₂ i
  exact Finset.le_max' S i (Finset.mem_filter.2 ⟨Finset.mem_univ i, rfl⟩)

/-- `mRow (repRow i) = mRow i`. -/
theorem mRow_repRow {ℓR ℓC : ℕ} (szR : Fin ℓR → ℕ) (szC : Fin ℓC → ℕ) (opt ε₁ δ₂ : ℝ) (i : Fin ℓR) :
    mRow szR szC opt ε₁ δ₂ (repRow szR szC opt ε₁ δ₂ i) = mRow szR szC opt ε₁ δ₂ i := by
  let S : Finset (Fin ℓR) :=
    Finset.univ.filter fun i' : Fin ℓR => mRow szR szC opt ε₁ δ₂ i' = mRow szR szC opt ε₁ δ₂ i
  exact (Finset.mem_filter.1
    (Finset.max'_mem S ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, rfl⟩⟩)).2

/-- If `j` is the last column in a clean hyperblock for row `i` (`mRow i = j + 1 < ℓC`), then
`j` and `j + 1` are super-separated (`szC (j + 1) < δ₂ * szC j`, `main.tex:1112`). -/
theorem supersep_after_mRow {ℓR ℓC : ℕ} {szR : Fin ℓR → ℕ} {szC : Fin ℓC → ℕ}
    {opt ε₁ δ₂ : ℝ} (hδ₂ : 0 ≤ δ₂) (hantiC : Antitone szC) {i : Fin ℓR}
    {m : ℕ} (hm : mRow szR szC opt ε₁ δ₂ i = m) (hmpos : 0 < m) (hmlt : m < ℓC) :
    (szC ⟨m, hmlt⟩ : ℝ) < δ₂ * (szC ⟨m - 1, by omega⟩ : ℝ) := by
  classical
  have hm1 : IsCleanHyperblockCell szR szC opt ε₁ δ₂ i ⟨m - 1, by omega⟩ := by
    let F := Finset.univ.filter fun j : Fin ℓC => IsCleanHyperblockCell szR szC opt ε₁ δ₂ i j
    have hFne : F.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hm0 : mRow szR szC opt ε₁ δ₂ i = 0 := by simp [mRow, F, hempty]
      omega
    have hmem : m ∈ F.image (fun j : Fin ℓC => j.val + 1) := by
      rw [← hm]; unfold mRow
      have hneIm := hFne.image (fun j : Fin ℓC => j.val + 1)
      have hsup : (F.image fun j : Fin ℓC => j.val + 1).sup id =
          (F.image fun j : Fin ℓC => j.val + 1).max' hneIm :=
        le_antisymm (Finset.sup_le fun _ hx => Finset.le_max' _ _ hx)
          (Finset.le_sup (f := id) (Finset.max'_mem _ hneIm))
      exact hsup ▸ Finset.max'_mem _ hneIm
    obtain ⟨j, hjF, hjEq⟩ := Finset.mem_image.1 hmem
    exact (Fin.ext (by dsimp only; omega) : j = ⟨m - 1, by omega⟩) ▸ (Finset.mem_filter.1 hjF).2
  have hnotm : ¬ IsCleanHyperblockCell szR szC opt ε₁ δ₂ i ⟨m, hmlt⟩ := by
    intro hclean
    have hle : m + 1 ≤ mRow szR szC opt ε₁ δ₂ i := by
      unfold mRow
      exact Finset.le_sup (f := id) (Finset.mem_image.2
        ⟨⟨m, hmlt⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hclean⟩, rfl⟩)
    omega
  have hnotSame : ¬ SameSuperlayer szC δ₂ ⟨m - 1, by omega⟩ ⟨m, hmlt⟩ := by
    intro hsame
    apply hnotm
    intro i' j' hi' hj'
    refine hm1 i' j' hi' ?_
    rcases hj' with hSC | ⟨a, b, hreach⟩
    · exact Or.inl (hsame.trans hSC)
    · rcases Relation.ReflTransGen.cases_head hreach with heq | ⟨c, hhead, _⟩
      · have hj'eq : j' = ⟨m, hmlt⟩ := (Prod.mk.inj heq).2.symm
        exact Or.inl (hj'eq ▸ hsame)
      · have hhc : classifySuperblock szR szC opt ε₁ δ₂ a ⟨m, hmlt⟩ = .halfClean := hhead.1
        have hhcPrev : classifySuperblock szR szC opt ε₁ δ₂ a ⟨m - 1, by omega⟩ = .halfClean := by
          rw [classifySuperblock_congr (SameSuperlayer.refl a) hsame]; exact hhc
        have hadj : HalfCleanAdj szR szC opt ε₁ δ₂ (a, ⟨m - 1, by omega⟩) (a, ⟨m, hmlt⟩) :=
          ⟨hhcPrev, hhc, Or.inl (SameSuperlayer.refl a)⟩
        exact Or.inr ⟨a, b, Relation.ReflTransGen.head hadj hreach⟩
  exact lt_mul_of_not_sameSuperlayer hδ₂ hantiC (show (⟨m - 1, by omega⟩ : Fin ℓC) < ⟨m, hmlt⟩ by
    change m - 1 < m; omega) hnotSame

/-- Characterization of `HalfCleanAdj`. -/
theorem halfCleanAdj_iff {ℓR ℓC : ℕ} {szR : Fin ℓR → ℕ} {szC : Fin ℓC → ℕ} {opt ε₁ δ₂ : ℝ}
    {p q : Fin ℓR × Fin ℓC} : HalfCleanAdj szR szC opt ε₁ δ₂ p q ↔
      classifySuperblock szR szC opt ε₁ δ₂ p.1 p.2 = .halfClean ∧
      classifySuperblock szR szC opt ε₁ δ₂ q.1 q.2 = .halfClean ∧
      (SameSuperlayer szR δ₂ p.1 q.1 ∨ SameSuperlayer szC δ₂ p.2 q.2) := by rfl

/-- Characterization of `HalfCleanReach`. -/
theorem halfCleanReach_iff {ℓR ℓC : ℕ} {szR : Fin ℓR → ℕ} {szC : Fin ℓC → ℕ} {opt ε₁ δ₂ : ℝ}
    {p q : Fin ℓR × Fin ℓC} : HalfCleanReach szR szC opt ε₁ δ₂ p q ↔
      Relation.ReflTransGen (HalfCleanAdj szR szC opt ε₁ δ₂) p q := by rfl

/-- Characterization of `SameRowHyper`. -/
theorem sameRowHyper_iff {ℓR ℓC : ℕ} {szR : Fin ℓR → ℕ} {szC : Fin ℓC → ℕ} {opt ε₁ δ₂ : ℝ}
    {i₁ i₂ : Fin ℓR} : SameRowHyper szR szC opt ε₁ δ₂ i₁ i₂ ↔
      SameSuperlayer szR δ₂ i₁ i₂ ∨
        ∃ j₁ j₂, HalfCleanReach szR szC opt ε₁ δ₂ (i₁, j₁) (i₂, j₂) := by rfl

/-- Characterization of `SameColHyper`. -/
theorem sameColHyper_iff {ℓR ℓC : ℕ} {szR : Fin ℓR → ℕ} {szC : Fin ℓC → ℕ} {opt ε₁ δ₂ : ℝ}
    {j₁ j₂ : Fin ℓC} : SameColHyper szR szC opt ε₁ δ₂ j₁ j₂ ↔
      SameSuperlayer szC δ₂ j₁ j₂ ∨
        ∃ i₁ i₂, HalfCleanReach szR szC opt ε₁ δ₂ (i₁, j₁) (i₂, j₂) := by rfl

/-- Characterization of `IsCleanHyperblockCell`. -/
theorem isCleanHyperblockCell_iff {ℓR ℓC : ℕ} {szR : Fin ℓR → ℕ} {szC : Fin ℓC → ℕ}
    {opt ε₁ δ₂ : ℝ} {i : Fin ℓR} {j : Fin ℓC} : IsCleanHyperblockCell szR szC opt ε₁ δ₂ i j ↔
      ∀ i' j', SameRowHyper szR szC opt ε₁ δ₂ i i' → SameColHyper szR szC opt ε₁ δ₂ j j' →
        classifyBlock opt ε₁ (szR i' * szC j') = .clean := by rfl

/-- Formula for `mRow` as a `Finset.sup`. -/
theorem mRow_eq_sup {ℓR ℓC : ℕ} (szR : Fin ℓR → ℕ) (szC : Fin ℓC → ℕ) (opt ε₁ δ₂ : ℝ) (i : Fin ℓR)
    [DecidablePred fun j : Fin ℓC => IsCleanHyperblockCell szR szC opt ε₁ δ₂ i j] :
    mRow szR szC opt ε₁ δ₂ i = ((Finset.univ.filter fun j : Fin ℓC =>
      IsCleanHyperblockCell szR szC opt ε₁ δ₂ i j).image fun j => j.val + 1).sup id := by
  classical
  unfold mRow; congr 2; exact Finset.filter_congr_decidable _ _ _

/-- Formula for `mCol` as a `Finset.sup`. -/
theorem mCol_eq_sup {ℓR ℓC : ℕ} (szR : Fin ℓR → ℕ) (szC : Fin ℓC → ℕ) (opt ε₁ δ₂ : ℝ) (j : Fin ℓC)
    [DecidablePred fun i : Fin ℓR => IsCleanHyperblockCell szR szC opt ε₁ δ₂ i j] :
    mCol szR szC opt ε₁ δ₂ j = ((Finset.univ.filter fun i : Fin ℓR =>
      IsCleanHyperblockCell szR szC opt ε₁ δ₂ i j).image fun i => i.val + 1).sup id := by
  classical
  unfold mCol; congr 2; exact Finset.filter_congr_decidable _ _ _

end Papers.arxiv_2311_00892
