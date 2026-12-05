module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Selman Ipek, Cihan Okay, "The degenerate
   vertices of the $2$-qubit $\Lambda$-polytope and their update rules", arXiv:2312.10734 (v1),
   https://arxiv.org/abs/2312.10734v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_10734.CncDefs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Mermin Polytope Vertex Parameters and $48 + 72 = 120$ Vertex Enumeration

This module parametrizes and enumerates the $120$ candidate vertices $v_{(\Omega, \gamma)} \in
\mathbb{R}^9$ of the $2$-qubit Mermin polytope $\mathrm{MP}$ ($48$ of type $\bar T_1$ and $72$ of
type $\bar T_2$), under standard Lean axioms.

## Main declarations

- `MerminVertexParam`, `merminVertexParamEquiv`, `card_merminVertexParam`:
  canonical parameter bundle $(\Omega, \gamma)$ for maximal non-local cnc sets and outcome
  assignments, with explicit equivalence to
  `(Fin 6 ⊕ (Fin 3 × Fin 3)) × (ZMod 2 × ZMod 2 × ZMod 2)` of cardinality $120$.
- `merminVertex`, `merminVertex_injective`, `merminT1VertexFinset`, `merminT2VertexFinset`,
  `merminVertexFinset`:
  realization in $\mathbb{R}^9$ and disjointness/cardinality proofs ($48 + 72 = 120$).

## Source correspondence

- `ClassInt-v32.tex` (`arXiv:2312.10734v1`):
  - Section 3.1 (lines 650–715), Equations (16)–(17): $48$ $\bar T_1$ vertices and $72$ $\bar T_2$
    vertices of $\mathrm{MP}$.
-/

public section

namespace Papers.arxiv_2312_10734

@[simp] private lemma zmod2_val_zero : (0 : ZMod 2).val = 0 := rfl
@[simp] private lemma zmod2_val_one : (1 : ZMod 2).val = 1 := rfl

/-- Parameter bundle $(\Omega, \gamma)$ indexing the $48 + 72 = 120$ Mermin polytope vertices, with
$\Omega \in \mathrm{maxNonLocalCncFinset}$, $\gamma$ an outcome assignment on $\Omega$, and
$\gamma$ zero-padded outside $\Omega$ for canonical extensionality. -/
@[ext]
structure MerminVertexParam where
  /-- Underlying maximal non-local cnc set $\Omega \subseteq \{0\} \cup E^{\mathrm{nl}}$. -/
  Ω : Finset PauliIdx
  /-- Outcome assignment $\gamma : E \to \mathbb{Z}_2$ supported on $\Omega$. -/
  γ : PauliIdx → ZMod 2
  /-- Membership of $\Omega$ in `maxNonLocalCncFinset`. -/
  hΩ : Ω ∈ maxNonLocalCncFinset
  /-- Non-contextual outcome assignment law on $\Omega$. -/
  hγ : IsOutcomeAssignment (Ω : Set PauliIdx) γ
  /-- Canonical zero-padding outside $\Omega$. -/
  hsupp : ∀ a, a ∉ Ω → γ a = 0

/-- Decidable equality on `MerminVertexParam`. -/
instance instDecidableEqMerminVertexParam : DecidableEq MerminVertexParam := fun p q =>
  if h1 : p.Ω = q.Ω then
    if h2 : ∀ a ∈ p.Ω, p.γ a = q.γ a then
      isTrue (MerminVertexParam.ext h1 (funext fun a => by
        by_cases ha : a ∈ p.Ω
        · exact h2 a ha
        · rw [p.hsupp a ha, q.hsupp a (h1 ▸ ha)]))
    else
      isFalse (fun h => h2 fun a _ => congrFun (congrArg MerminVertexParam.γ h) a)
  else
    isFalse (fun h => h1 (congrArg MerminVertexParam.Ω h))

/-- Canonical outcome assignment on `t1BarCncOf k` determined by $3$ bits $c \in \mathbb{Z}_2^3$. -/
@[expose] def mkT1BarGamma (k : Fin 6) (c : ZMod 2 × ZMod 2 × ZMod 2) (x : PauliIdx) : ZMod 2 :=
  let g := t1BarGens k
  if x = g.1 then c.1
  else if x = g.2.1 then c.2.1
  else if x = g.2.2 then c.2.2
  else 0

private lemma mkT1BarGamma_spec (k : Fin 6) (c : ZMod 2 × ZMod 2 × ZMod 2) :
    IsOutcomeAssignment (t1BarCncOf k : Set PauliIdx) (mkT1BarGamma k c) ∧
      (∀ x, x ∉ t1BarCncOf k → mkT1BarGamma k c x = 0) ∧
      mkT1BarGamma k c (t1BarGens k).1 = c.1 ∧
      mkT1BarGamma k c (t1BarGens k).2.1 = c.2.1 ∧
      mkT1BarGamma k c (t1BarGens k).2.2 = c.2.2 := by
  have hsupp : ∀ x, x ∉ t1BarCncOf k → mkT1BarGamma k c x = 0 := by
    intro x hx
    simp only [t1BarCncOf, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    simp [mkT1BarGamma, hx.2.1, hx.2.2.1, hx.2.2.2]
  have hdec :
      (∀ a ∈ t1BarCncOf k, ∀ b ∈ t1BarCncOf k, symplecticOmega a b = 0 →
        mkT1BarGamma k c a + mkT1BarGamma k c b = pauliBeta a b + mkT1BarGamma k c (a + b)) ∧
      mkT1BarGamma k c (t1BarGens k).1 = c.1 ∧
      mkT1BarGamma k c (t1BarGens k).2.1 = c.2.1 ∧
      mkT1BarGamma k c (t1BarGens k).2.2 = c.2.2 := by
    rcases c with ⟨c1, c2, c3⟩
    fin_cases k <;> fin_cases c1 <;> fin_cases c2 <;> fin_cases c3 <;> decide
  exact ⟨fun a ha b hb hω => hdec.1 a ha b hb hω, hsupp, hdec.2.1, hdec.2.2.1, hdec.2.2.2⟩

/-- Canonical outcome assignment on `t2BarCncOf i j` determined by $3$ bits
$c = (\gamma(a), \gamma(b_1), \gamma(b_2)) \in \mathbb{Z}_2^3$. -/
@[expose] def mkT2BarGamma (i j : Fin 3) (c : ZMod 2 × ZMod 2 × ZMod 2) (x : PauliIdx) : ZMod 2 :=
  let r := fin3OtherTwo i
  let col := fin3OtherTwo j
  let a := (jointNonLocal i j).1
  let b1 := (jointNonLocal r.1 col.1).1
  let c1 := (jointNonLocal r.2 col.2).1
  let b2 := (jointNonLocal r.1 col.2).1
  let c2 := (jointNonLocal r.2 col.1).1
  if x = a then c.1
  else if x = b1 then c.2.1
  else if x = c1 then c.1 + c.2.1 + pauliBeta a b1
  else if x = b2 then c.2.2
  else if x = c2 then c.1 + c.2.2 + pauliBeta a b2
  else 0

private lemma mkT2BarGamma_spec (i j : Fin 3) (c : ZMod 2 × ZMod 2 × ZMod 2) :
    IsOutcomeAssignment (t2BarCncOf i j : Set PauliIdx) (mkT2BarGamma i j c) ∧
      (∀ x, x ∉ t2BarCncOf i j → mkT2BarGamma i j c x = 0) ∧
      mkT2BarGamma i j c (jointNonLocal i j).1 = c.1 ∧
      mkT2BarGamma i j c (jointNonLocal (fin3OtherTwo i).1 (fin3OtherTwo j).1).1 = c.2.1 ∧
      mkT2BarGamma i j c (jointNonLocal (fin3OtherTwo i).1 (fin3OtherTwo j).2).1 = c.2.2 := by
  have hsupp : ∀ x, x ∉ t2BarCncOf i j → mkT2BarGamma i j c x = 0 := by
    intro x hx
    simp only [t2BarCncOf, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    simp [mkT2BarGamma, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1, hx.2.2.2.2.2]
  have hdec :
      (∀ a ∈ t2BarCncOf i j, ∀ b ∈ t2BarCncOf i j, symplecticOmega a b = 0 →
        mkT2BarGamma i j c a + mkT2BarGamma i j c b = pauliBeta a b + mkT2BarGamma i j c (a + b)) ∧
      mkT2BarGamma i j c (jointNonLocal i j).1 = c.1 ∧
      mkT2BarGamma i j c (jointNonLocal (fin3OtherTwo i).1 (fin3OtherTwo j).1).1 = c.2.1 ∧
      mkT2BarGamma i j c (jointNonLocal (fin3OtherTwo i).1 (fin3OtherTwo j).2).1 = c.2.2 := by
    rcases c with ⟨c1, c2, c3⟩
    fin_cases i <;> fin_cases j <;> fin_cases c1 <;> fin_cases c2 <;> fin_cases c3 <;> decide
  exact ⟨fun a ha b hb hω => hdec.1 a ha b hb hω, hsupp, hdec.2.1, hdec.2.2.1, hdec.2.2.2⟩

private lemma eq_mkT1BarGamma_of_outcomeAssignment {k : Fin 6} {γ : PauliIdx → ZMod 2}
    (hγ : IsOutcomeAssignment (t1BarCncOf k : Set PauliIdx) γ)
    (hsupp : ∀ x, x ∉ t1BarCncOf k → γ x = 0) :
    γ = mkT1BarGamma k (γ (t1BarGens k).1, γ (t1BarGens k).2.1, γ (t1BarGens k).2.2) := by
  have h0_mem : (0 : PauliIdx) ∈ t1BarCncOf k := by fin_cases k <;> decide
  have h0_val : mkT1BarGamma k
      (γ (t1BarGens k).1, γ (t1BarGens k).2.1, γ (t1BarGens k).2.2) 0 = 0 := by
    have hnot : (0 : PauliIdx) ≠ (t1BarGens k).1 ∧ (0 : PauliIdx) ≠ (t1BarGens k).2.1 ∧
        (0 : PauliIdx) ≠ (t1BarGens k).2.2 := by fin_cases k <;> decide
    simp [mkT1BarGamma, hnot.1, hnot.2.1, hnot.2.2]
  have hsp := mkT1BarGamma_spec k (γ (t1BarGens k).1, γ (t1BarGens k).2.1, γ (t1BarGens k).2.2)
  ext x
  by_cases hx : x ∈ t1BarCncOf k
  · simp only [t1BarCncOf, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact (hγ.map_zero h0_mem).trans h0_val.symm
    · exact hsp.2.2.1.symm
    · exact hsp.2.2.2.1.symm
    · exact hsp.2.2.2.2.symm
  · exact (hsupp x hx).trans (hsp.2.1 x hx).symm

private lemma eq_mkT2BarGamma_of_outcomeAssignment {i j : Fin 3} {γ : PauliIdx → ZMod 2}
    (hγ : IsOutcomeAssignment (t2BarCncOf i j : Set PauliIdx) γ)
    (hsupp : ∀ x, x ∉ t2BarCncOf i j → γ x = 0) :
    γ = mkT2BarGamma i j
      (γ (jointNonLocal i j).1,
       γ (jointNonLocal (fin3OtherTwo i).1 (fin3OtherTwo j).1).1,
       γ (jointNonLocal (fin3OtherTwo i).1 (fin3OtherTwo j).2).1) := by
  set r := fin3OtherTwo i
  set col := fin3OtherTwo j
  set a := (jointNonLocal i j).1
  set b1 := (jointNonLocal r.1 col.1).1
  set c1 := (jointNonLocal r.2 col.2).1
  set b2 := (jointNonLocal r.1 col.2).1
  set c2 := (jointNonLocal r.2 col.1).1
  have hrel :
      (0 : PauliIdx) ∈ t2BarCncOf i j ∧ a ∈ t2BarCncOf i j ∧
      b1 ∈ t2BarCncOf i j ∧ b2 ∈ t2BarCncOf i j ∧
      symplecticOmega a b1 = 0 ∧ a + b1 = c1 ∧
      symplecticOmega a b2 = 0 ∧ a + b2 = c2 := by
    fin_cases i <;> fin_cases j <;> decide
  have hmv_gen : ∀ g1 g2 g3 : ZMod 2,
      mkT2BarGamma i j (g1, g2, g3) 0 = 0 ∧
      mkT2BarGamma i j (g1, g2, g3) c1 = g1 + g2 + pauliBeta a b1 ∧
      mkT2BarGamma i j (g1, g2, g3) c2 = g1 + g3 + pauliBeta a b2 := by
    dsimp only [a, b1, c1, b2, c2, r, col]
    fin_cases i <;> fin_cases j <;> decide
  have hmv := hmv_gen (γ a) (γ b1) (γ b2)
  have hsp := mkT2BarGamma_spec i j (γ a, γ b1, γ b2)
  have h20 : (2 : ZMod 2) = 0 := rfl
  have hc1 : γ c1 = γ a + γ b1 + pauliBeta a b1 := by
    have h := hγ a hrel.2.1 b1 hrel.2.2.1 hrel.2.2.2.2.1
    rw [hrel.2.2.2.2.2.1] at h
    calc γ c1 = (pauliBeta a b1 + γ c1) + pauliBeta a b1 := by ring_nf; simp [h20]
      _ = γ a + γ b1 + pauliBeta a b1 := by rw [← h]
  have hc2 : γ c2 = γ a + γ b2 + pauliBeta a b2 := by
    have h := hγ a hrel.2.1 b2 hrel.2.2.2.1 hrel.2.2.2.2.2.2.1
    rw [hrel.2.2.2.2.2.2.2] at h
    calc γ c2 = (pauliBeta a b2 + γ c2) + pauliBeta a b2 := by ring_nf; simp [h20]
      _ = γ a + γ b2 + pauliBeta a b2 := by rw [← h]
  ext x
  by_cases hx : x ∈ t2BarCncOf i j
  · simp only [t2BarCncOf, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hγ.map_zero hrel.1).trans hmv.1.symm
    · exact hsp.2.2.1.symm
    · exact hsp.2.2.2.1.symm
    · exact hc1.trans hmv.2.1.symm
    · exact hsp.2.2.2.2.symm
    · exact hc2.trans hmv.2.2.symm
  · exact (hsupp x hx).trans (hsp.2.1 x hx).symm

/-- Explicit bijection between `MerminVertexParam` and
`(Fin 6 ⊕ (Fin 3 × Fin 3)) × (ZMod 2 × ZMod 2 × ZMod 2)` ($6 \times 8 + 9 \times 8 = 120$). -/
noncomputable def merminVertexParamEquiv :
    MerminVertexParam ≃ (Fin 6 ⊕ (Fin 3 × Fin 3)) × (ZMod 2 × ZMod 2 × ZMod 2) where
  toFun p :=
    if h1 : p.Ω ∈ t1BarCncFinset then
      let k := Classical.choose ((mem_t1BarCncFinset_iff_exists p.Ω).mp h1)
      (Sum.inl k, (p.γ (t1BarGens k).1, p.γ (t1BarGens k).2.1, p.γ (t1BarGens k).2.2))
    else
      have h2 : ∃ q : Fin 3 × Fin 3, t2BarCncOf q.1 q.2 = p.Ω := by
        rcases (mem_maxNonLocalCncFinset_iff p.Ω).mp p.hΩ with ht1 | ht2
        · exact absurd ((mem_t1BarCncFinset_iff p.Ω).mpr ht1) h1
        · obtain ⟨i, j, hij⟩ := (mem_t2BarCncFinset_iff_exists p.Ω).mp
            ((mem_t2BarCncFinset_iff p.Ω).mpr ht2)
          exact ⟨(i, j), hij⟩
      let q := Classical.choose h2
      (Sum.inr q,
        (p.γ (jointNonLocal q.1 q.2).1,
         p.γ (jointNonLocal (fin3OtherTwo q.1).1 (fin3OtherTwo q.2).1).1,
         p.γ (jointNonLocal (fin3OtherTwo q.1).1 (fin3OtherTwo q.2).2).1))
  invFun
    | (Sum.inl k, c) =>
      let hsp := mkT1BarGamma_spec k c
      ⟨t1BarCncOf k, mkT1BarGamma k c,
        (mem_maxNonLocalCncFinset_iff _).mpr (Or.inl ((mem_t1BarCncFinset_iff _).mp
          ((mem_t1BarCncFinset_iff_exists _).mpr ⟨k, rfl⟩))),
        hsp.1, hsp.2.1⟩
    | (Sum.inr q, c) =>
      let hsp := mkT2BarGamma_spec q.1 q.2 c
      ⟨t2BarCncOf q.1 q.2, mkT2BarGamma q.1 q.2 c,
        (mem_maxNonLocalCncFinset_iff _).mpr (Or.inr ((mem_t2BarCncFinset_iff _).mp
          ((mem_t2BarCncFinset_iff_exists _).mpr ⟨q.1, q.2, rfl⟩))),
        hsp.1, hsp.2.1⟩
  left_inv p := by
    by_cases h1 : p.Ω ∈ t1BarCncFinset
    · simp only [h1, ↓reduceDIte]
      set k := Classical.choose ((mem_t1BarCncFinset_iff_exists p.Ω).mp h1)
      have hk : t1BarCncOf k = p.Ω :=
        Classical.choose_spec ((mem_t1BarCncFinset_iff_exists p.Ω).mp h1)
      refine MerminVertexParam.ext hk ?_
      exact (eq_mkT1BarGamma_of_outcomeAssignment (hk.symm ▸ p.hγ)
        (fun x hx => p.hsupp x (hk ▸ hx))).symm
    · simp only [h1, ↓reduceDIte]
      have h2 : ∃ q : Fin 3 × Fin 3, t2BarCncOf q.1 q.2 = p.Ω := by
        rcases (mem_maxNonLocalCncFinset_iff p.Ω).mp p.hΩ with ht1 | ht2
        · exact absurd ((mem_t1BarCncFinset_iff p.Ω).mpr ht1) h1
        · obtain ⟨i, j, hij⟩ := (mem_t2BarCncFinset_iff_exists p.Ω).mp
            ((mem_t2BarCncFinset_iff p.Ω).mpr ht2)
          exact ⟨(i, j), hij⟩
      set q := Classical.choose h2
      have hq : t2BarCncOf q.1 q.2 = p.Ω := Classical.choose_spec h2
      refine MerminVertexParam.ext hq ?_
      exact (eq_mkT2BarGamma_of_outcomeAssignment (hq.symm ▸ p.hγ)
        (fun x hx => p.hsupp x (hq ▸ hx))).symm
  right_inv
    | (Sum.inl k, c) => by
      have hm1 : t1BarCncOf k ∈ t1BarCncFinset := (mem_t1BarCncFinset_iff_exists _).mpr ⟨k, rfl⟩
      simp only [hm1, ↓reduceDIte]
      have hk : Classical.choose ((mem_t1BarCncFinset_iff_exists (t1BarCncOf k)).mp hm1) = k :=
        t1BarCncOf_injective (Classical.choose_spec
          ((mem_t1BarCncFinset_iff_exists (t1BarCncOf k)).mp hm1))
      rw [hk]
      have hsp := mkT1BarGamma_spec k c
      rw [hsp.2.2.1, hsp.2.2.2.1, hsp.2.2.2.2]
    | (Sum.inr q, c) => by
      have hnot1 : t2BarCncOf q.1 q.2 ∉ t1BarCncFinset :=
        Finset.disjoint_right.mp disjoint_t1BarCncFinset_t2BarCncFinset
          ((mem_t2BarCncFinset_iff_exists _).mpr ⟨q.1, q.2, rfl⟩)
      simp only [hnot1, ↓reduceDIte]
      have h2 : ∃ q' : Fin 3 × Fin 3, t2BarCncOf q'.1 q'.2 = t2BarCncOf q.1 q.2 := ⟨q, rfl⟩
      have hq : Classical.choose h2 = q := t2BarCncOf_injective (Classical.choose_spec h2)
      rw [hq]
      have hsp := mkT2BarGamma_spec q.1 q.2 c
      rw [hsp.2.2.1, hsp.2.2.2.1, hsp.2.2.2.2]

/-- Underlying $\bar T_1$ cnc set of `merminVertexParamEquiv.symm (Sum.inl k, c)`. -/
@[simp] lemma merminVertexParamEquiv_symm_inl_Ω (k : Fin 6) (c : ZMod 2 × ZMod 2 × ZMod 2) :
    (merminVertexParamEquiv.symm (Sum.inl k, c)).Ω = t1BarCncOf k := by
  simp [merminVertexParamEquiv]

/-- Outcome assignment of `merminVertexParamEquiv.symm (Sum.inl k, c)`. -/
@[simp] lemma merminVertexParamEquiv_symm_inl_γ (k : Fin 6) (c : ZMod 2 × ZMod 2 × ZMod 2) :
    (merminVertexParamEquiv.symm (Sum.inl k, c)).γ = mkT1BarGamma k c := by
  simp [merminVertexParamEquiv]

/-- Underlying $\bar T_2$ cnc set of `merminVertexParamEquiv.symm (Sum.inr q, c)`. -/
@[simp] lemma merminVertexParamEquiv_symm_inr_Ω (q : Fin 3 × Fin 3)
    (c : ZMod 2 × ZMod 2 × ZMod 2) :
    (merminVertexParamEquiv.symm (Sum.inr q, c)).Ω = t2BarCncOf q.1 q.2 := by
  simp [merminVertexParamEquiv]

/-- Outcome assignment of `merminVertexParamEquiv.symm (Sum.inr q, c)`. -/
@[simp] lemma merminVertexParamEquiv_symm_inr_γ (q : Fin 3 × Fin 3)
    (c : ZMod 2 × ZMod 2 × ZMod 2) :
    (merminVertexParamEquiv.symm (Sum.inr q, c)).γ = mkT2BarGamma q.1 q.2 c := by
  simp [merminVertexParamEquiv]

/-- Finite enumeration of `MerminVertexParam`. -/
noncomputable instance instFintypeMerminVertexParam : Fintype MerminVertexParam :=
  Fintype.ofEquiv _ merminVertexParamEquiv.symm

/-- Cardinality of `MerminVertexParam` is $120$. -/
theorem card_merminVertexParam : Fintype.card MerminVertexParam = 120 := by
  rw [Fintype.card_congr merminVertexParamEquiv]
  decide

/-- Expectation vector $v_p \in \mathbb{R}^9$ of a Mermin vertex parameter `p`. -/
noncomputable def merminVertex (p : MerminVertexParam) : NonLocalVec :=
  merminVertexOf p.Ω p.γ

/-- Unapplied definitional expansion of `merminVertex`. -/
lemma merminVertex_def (p : MerminVertexParam) :
    merminVertex p = merminVertexOf p.Ω p.γ := by rfl

/-- Coordinate evaluation of `merminVertex`. -/
@[simp, grind =]
lemma merminVertex_apply (p : MerminVertexParam) (a : NonLocalPauli) :
    merminVertex p a = if a.1 ∈ p.Ω then (-1 : ℝ) ^ (p.γ a.1).val else 0 := by
  rw [merminVertex_def, merminVertexOf_apply]

private lemma zero_mem_of_mem_maxNonLocalCncFinset {Ω : Finset PauliIdx}
    (hΩ : Ω ∈ maxNonLocalCncFinset) : (0 : PauliIdx) ∈ Ω := by
  rcases (mem_maxNonLocalCncFinset_iff Ω).mp hΩ with h1 | h2
  · obtain ⟨k, rfl⟩ := (mem_t1BarCncFinset_iff_exists Ω).mp ((mem_t1BarCncFinset_iff Ω).mpr h1)
    fin_cases k <;> decide
  · obtain ⟨i, j, rfl⟩ := (mem_t2BarCncFinset_iff_exists Ω).mp ((mem_t2BarCncFinset_iff Ω).mpr h2)
    fin_cases i <;> fin_cases j <;> decide

private lemma nonLocal_of_mem_maxNonLocalCncFinset {Ω : Finset PauliIdx}
    (hΩ : Ω ∈ maxNonLocalCncFinset) {a : PauliIdx} (ha : a ∈ Ω) (ha0 : a ≠ 0) :
    IsNonLocalPauli a := by
  rcases (mem_maxNonLocalCncFinset_iff Ω).mp hΩ with h1 | h2
  · obtain ⟨k, rfl⟩ := (mem_t1BarCncFinset_iff_exists Ω).mp ((mem_t1BarCncFinset_iff Ω).mpr h1)
    have hd : ∀ k : Fin 6, ∀ x ∈ t1BarCncOf k, x ≠ 0 → IsNonLocalPauli x := by decide
    exact hd k a ha ha0
  · obtain ⟨i, j, rfl⟩ := (mem_t2BarCncFinset_iff_exists Ω).mp ((mem_t2BarCncFinset_iff Ω).mpr h2)
    have hd : ∀ i j : Fin 3, ∀ x ∈ t2BarCncOf i j, x ≠ 0 → IsNonLocalPauli x := by decide
    exact hd i j a ha ha0

/-- Distinct `MerminVertexParam` bundles yield distinct vectors in $\mathbb{R}^9$. -/
lemma merminVertex_injective : Function.Injective merminVertex := by
  intro p q h
  have hΩ : p.Ω = q.Ω := by
    ext a
    by_cases ha0 : a = 0
    · subst ha0
      simp [zero_mem_of_mem_maxNonLocalCncFinset p.hΩ, zero_mem_of_mem_maxNonLocalCncFinset q.hΩ]
    · by_cases hanl : IsNonLocalPauli a
      · have hev := congrFun h ⟨a, hanl⟩
        simp only [merminVertex_apply] at hev
        by_cases hp : a ∈ p.Ω <;> by_cases hq : a ∈ q.Ω
        · simp [hp, hq]
        · simp only [hp, hq, ↓reduceIte] at hev
          rcases zmod2_cases (p.γ a) with hg | hg <;> simp [hg] at hev
        · simp only [hp, hq, ↓reduceIte] at hev
          rcases zmod2_cases (q.γ a) with hg | hg <;> simp [hg] at hev
        · simp [hp, hq]
      · exact ⟨fun hm => absurd (nonLocal_of_mem_maxNonLocalCncFinset p.hΩ hm ha0) hanl,
          fun hm => absurd (nonLocal_of_mem_maxNonLocalCncFinset q.hΩ hm ha0) hanl⟩
  refine MerminVertexParam.ext hΩ (funext fun a => ?_)
  by_cases ha : a ∈ p.Ω
  · by_cases ha0 : a = 0
    · subst ha0
      rw [p.hγ.map_zero (zero_mem_of_mem_maxNonLocalCncFinset p.hΩ),
        q.hγ.map_zero (zero_mem_of_mem_maxNonLocalCncFinset q.hΩ)]
    · have hanl := nonLocal_of_mem_maxNonLocalCncFinset p.hΩ ha ha0
      have hev := congrFun h ⟨a, hanl⟩
      have haq : a ∈ q.Ω := hΩ ▸ ha
      simp only [merminVertex_apply, ha, haq, ↓reduceIte] at hev
      exact (neg_one_pow_real_eq_iff _ _).mp hev
  · rw [p.hsupp a ha, q.hsupp a (hΩ ▸ ha)]

/-- Finite set of the $48$ $\bar T_1$ vertices of $\mathrm{MP}$. -/
noncomputable def merminT1VertexFinset : Finset NonLocalVec := by
  classical
  exact (Finset.univ.filter (fun p : MerminVertexParam => p.Ω ∈ t1BarCncFinset)).image merminVertex

/-- Membership in `merminT1VertexFinset`. -/
@[simp]
lemma mem_merminT1VertexFinset_iff (v : NonLocalVec) :
    v ∈ merminT1VertexFinset ↔
      ∃ p : MerminVertexParam, p.Ω ∈ t1BarCncFinset ∧ merminVertex p = v := by
  classical
  simp [merminT1VertexFinset]

/-- Finite set of the $72$ $\bar T_2$ vertices of $\mathrm{MP}$. -/
noncomputable def merminT2VertexFinset : Finset NonLocalVec := by
  classical
  exact (Finset.univ.filter (fun p : MerminVertexParam => p.Ω ∈ t2BarCncFinset)).image merminVertex

/-- Membership in `merminT2VertexFinset`. -/
@[simp]
lemma mem_merminT2VertexFinset_iff (v : NonLocalVec) :
    v ∈ merminT2VertexFinset ↔
      ∃ p : MerminVertexParam, p.Ω ∈ t2BarCncFinset ∧ merminVertex p = v := by
  classical
  simp [merminT2VertexFinset]

/-- Finite set of all $120$ Mermin vertices ($48$ of $\bar T_1$ and $72$ of $\bar T_2$). -/
noncomputable def merminVertexFinset : Finset NonLocalVec := by
  classical
  exact Finset.univ.image merminVertex

/-- Membership in `merminVertexFinset`. -/
@[simp]
lemma mem_merminVertexFinset_iff (v : NonLocalVec) :
    v ∈ merminVertexFinset ↔ ∃ p : MerminVertexParam, merminVertex p = v := by
  classical
  simp [merminVertexFinset]

/-- `merminVertexFinset` is the union of `merminT1VertexFinset` and `merminT2VertexFinset`. -/
lemma merminVertexFinset_eq_union :
    merminVertexFinset = merminT1VertexFinset ∪ merminT2VertexFinset := by
  ext v
  simp only [mem_merminVertexFinset_iff, Finset.mem_union, mem_merminT1VertexFinset_iff,
    mem_merminT2VertexFinset_iff]
  constructor
  · rintro ⟨p, rfl⟩
    rcases (mem_maxNonLocalCncFinset_iff p.Ω).mp p.hΩ with h1 | h2
    · exact Or.inl ⟨p, (mem_t1BarCncFinset_iff p.Ω).mpr h1, rfl⟩
    · exact Or.inr ⟨p, (mem_t2BarCncFinset_iff p.Ω).mpr h2, rfl⟩
  · rintro (⟨p, _, rfl⟩ | ⟨p, _, rfl⟩) <;> exact ⟨p, rfl⟩

/-- `merminT1VertexFinset` and `merminT2VertexFinset` are disjoint. -/
lemma disjoint_merminT1VertexFinset_merminT2VertexFinset :
    Disjoint merminT1VertexFinset merminT2VertexFinset := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  obtain ⟨p1, hp1, rfl⟩ := (mem_merminT1VertexFinset_iff v).mp hv1
  obtain ⟨p2, hp2, heq⟩ := (mem_merminT2VertexFinset_iff _).mp hv2
  have hp12 : p1 = p2 := merminVertex_injective heq.symm
  exact Finset.disjoint_left.mp disjoint_t1BarCncFinset_t2BarCncFinset hp1 (hp12 ▸ hp2)

/-- There are $120$ Mermin vertices in total. -/
theorem card_merminVertexFinset : merminVertexFinset.card = 120 := by
  classical
  rw [merminVertexFinset, Finset.card_image_of_injective _ merminVertex_injective,
    Finset.card_univ, card_merminVertexParam]

/-- There are $48$ $\bar T_1$ Mermin vertices. -/
theorem card_merminT1VertexFinset : merminT1VertexFinset.card = 48 := by
  classical
  rw [merminT1VertexFinset, Finset.card_image_of_injective _ merminVertex_injective]
  let f : Fin 6 × (ZMod 2 × ZMod 2 × ZMod 2) → MerminVertexParam :=
    fun p => merminVertexParamEquiv.symm (Sum.inl p.1, p.2)
  have hf_eq : Finset.univ.filter (fun p : MerminVertexParam => p.Ω ∈ t1BarCncFinset) =
      Finset.univ.image f := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hp1
      have heq := merminVertexParamEquiv.symm_apply_apply p
      rcases hm : merminVertexParamEquiv p with ⟨k | q, c⟩
      · exact ⟨(k, c), by simpa [f, hm] using heq⟩
      · exfalso
        rw [hm] at heq
        have hΩ : t2BarCncOf q.1 q.2 = p.Ω := by
          simpa using congrArg MerminVertexParam.Ω heq
        exact Finset.disjoint_right.mp disjoint_t1BarCncFinset_t2BarCncFinset
          ((mem_t2BarCncFinset_iff_exists _).mpr ⟨q.1, q.2, hΩ⟩) hp1
    · rintro ⟨⟨k, c⟩, rfl⟩
      exact (mem_t1BarCncFinset_iff_exists _).mpr ⟨k, by simp [f]⟩
  have hf_inj : Function.Injective f := fun p1 p2 h => by
    have h' := merminVertexParamEquiv.symm.injective h
    exact Prod.ext (Sum.inl.inj (Prod.ext_iff.mp h').1) (Prod.ext_iff.mp h').2
  rw [hf_eq, Finset.card_image_of_injective _ hf_inj]
  decide

/-- There are $72$ $\bar T_2$ Mermin vertices. -/
theorem card_merminT2VertexFinset : merminT2VertexFinset.card = 72 := by
  have hunion := congrArg Finset.card merminVertexFinset_eq_union
  rw [card_merminVertexFinset,
    Finset.card_union_of_disjoint disjoint_merminT1VertexFinset_merminT2VertexFinset,
    card_merminT1VertexFinset] at hunion
  omega

end Papers.arxiv_2312_10734
