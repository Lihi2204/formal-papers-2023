module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mojtaba Jazaeri, "Neumaier Cayley graphs",
   arXiv:2308.11572v1, https://arxiv.org/abs/2308.11572. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.Subdivision.Subcubic
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import PaperLib.Geometry.Incidence.GeneralizedQuadrangle.Basic
public import Papers.arxiv_2308_11572.Circulant
public import Papers.arxiv_2308_11572.DiameterTwo
public import Papers.arxiv_2308_11572.SchurRing
public import Papers.arxiv_2308_11572.SmallValencyEliminations

/-!
# Neumaier Cayley Graphs of Valency 2 to 7 (`arXiv:2308.11572v1`)

Complete parameter feasibility, graph-isomorphism classification, Cayley realizations, and
non-Cayley constructions for Neumaier graphs of diameter at most `2` and valencies `k = 2, ..., 7`,
formalizing the first half of Section 4.3 of Mojtaba Jazaeri, "Neumaier Cayley graphs"
(`arXiv:2308.11572v1`, lines 306–321), proved under standard Lean axioms.

## Main declarations

- **Complete equipartite & cyclic `K_{k, k}` witnesses**:
  `Papers.«arxiv-2308.11572».completeEquipartiteGraph_neumaier_witness`,
  `Papers.«arxiv-2308.11572».oddResiduesZModEven`,
  `Papers.«arxiv-2308.11572».completeEquipartiteTwoIsoZModEvenCayley`.
- **Valencies `k = 2, 3, 4, 5`**:
  `Papers.«arxiv-2308.11572».valency_two_classification`,
  `Papers.«arxiv-2308.11572».valency_three_classification`,
  `Papers.«arxiv-2308.11572».valency_four_feasible`,
  `Papers.«arxiv-2308.11572».valency_four_classification`,
  `Papers.«arxiv-2308.11572».valency_five_classification`.
- **Valency `k = 6`**:
  `Papers.«arxiv-2308.11572».valency_six_feasible`,
  `Papers.«arxiv-2308.11572».valency_six_equipartite_classification`,
  `Papers.«arxiv-2308.11572».isSRGWith_fifteen_six_one_three`,
  `Papers.«arxiv-2308.11572».no_neumaier_cayley_fifteen_six`,
  `Papers.«arxiv-2308.11572».symplecticTwoGraph`,
  `Papers.«arxiv-2308.11572».witness_symplecticTwo_neumaier_srg`,
  `Papers.«arxiv-2308.11572».symplecticTwoGraph_not_iso_cayley`,
  `Papers.«arxiv-2308.11572».valency_six_sixteen_iso_hamming`,
  `Papers.«arxiv-2308.11572».shrikhandeFinset`, `Papers.«arxiv-2308.11572».shrikhandeGraph`,
  `Papers.«arxiv-2308.11572».witness_shrikhande_srg_not_neumaier`,
  `Papers.«arxiv-2308.11572».no_neumaier_cayley_ten_six`,
  `Papers.«arxiv-2308.11572».petersenComplClique`,
  `Papers.«arxiv-2308.11572».witness_petersen_compl`,
  `Papers.«arxiv-2308.11572».petersenCompl_not_iso_cayley`.
- **Valency `k = 7`**: `Papers.«arxiv-2308.11572».valency_seven_classification`.

## Source correspondence

From `Neumaier_Cayley_graphs-22-08-2023.tex` (`arXiv:2308.11572v1`,
Section 4.3, lines 306–321):
- `k = 2`: `valency_two_classification` (`C_4 ≃g K_{2, 2}` over `ZMod 4`).
- `k = 3`: `valency_three_classification` (`K_{3, 3}` over `ZMod 6` with `{1, 3, 5}`).
- `k = 4`: `valency_four_feasible` and `valency_four_classification` (`K_{4, 4}`, `K_{2, 2, 2}`,
  and `L_2(3)` over `ZMod 8`, `ZMod 6`, and `ZMod 3 × ZMod 3`).
- `k = 5`: `valency_five_classification` (`K_{5, 5}` over `ZMod 10`).
- `k = 6`: `valency_six_feasible`, `valency_six_equipartite_classification` (`K_{6, 6}`,
  `K_{3, 3, 3}`, `K_{2, 2, 2, 2}`), `(15, 6, 1; 1, 3)` (`no_neumaier_cayley_fifteen_six` and
  `symplecticTwoGraph` from `W(2)`), `(16, 6, 2; 1, 4)` (`valency_six_sixteen_iso_hamming` for
  `H(2, 4)` vs. `shrikhandeGraph`), and `(10, 6, 3; 2, 4)` (`no_neumaier_cayley_ten_six` via
  cyclic/`DihedralGroup 5` elimination and `(petersenGraph)ᶜ`).
- `k = 7`: `valency_seven_classification` (`K_{7, 7}` over `ZMod 14`, ruling out `(20, 7, 2; 1, 4)`
  and `(18, 7, 1; 1, 3)`).
-/

@[expose] public section

namespace Papers.arxiv_2308_11572

open SimpleGraph

/-! ### 1. Complete Equipartite and Cyclic `K_{k, k}` Cayley Realizations -/

section EquipartiteWitnesses

/-- For `2 ≤ r` and `2 ≤ t`, `completeEquipartiteGraph r t` is a strongly regular Neumaier graph
with parameters `(r * t, (r - 1) * t, (r - 2) * t, (r - 1) * t; r - 1, r)`, realized as a Cayley
graph over `Multiplicative (ZMod r × ZMod t)`. -/
theorem completeEquipartiteGraph_neumaier_witness {r t : ℕ} (hr : 2 ≤ r) (ht : 2 ≤ t) :
    (completeEquipartiteGraph r t).IsSRGWith (r * t) ((r - 1) * t) ((r - 2) * t) ((r - 1) * t) ∧
      IsNeumaierWith (completeEquipartiteGraph r t)
        (r * t) ((r - 1) * t) ((r - 2) * t) (r - 1) r ∧
      ∃ S : Set (Multiplicative (ZMod r × ZMod t)),
        Nonempty (completeEquipartiteGraph r t ≃g
          rightCayley S) := by
  obtain ⟨hSRG, hN, hiso⟩ := example_4_6_completeEquipartite hr ht
  exact ⟨hSRG, hN, _, hiso⟩

/-- The finset of odd residues in `Multiplicative (ZMod (2 * k))`. -/
def oddResiduesZModEven (k : ℕ) [NeZero k] : Finset (Multiplicative (ZMod (2 * k))) :=
  Finset.univ.filter fun g ↦ (Multiplicative.toAdd g).val % 2 = 1

private lemma zmod_two_mul_sub_mod_two {k : ℕ} [NeZero k] (a b : ZMod (2 * k)) :
    (a - b).val % 2 = 1 ↔ a.val % 2 ≠ b.val % 2 := by
  have hval := congrArg ZMod.val (sub_add_cancel a b)
  rw [ZMod.val_add] at hval
  have hmod : ((a - b).val + b.val) % 2 = a.val % 2 := by
    rw [← Nat.mod_mod_of_dvd ((a - b).val + b.val) (dvd_mul_right 2 k), hval]
  omega

/-- For every `2 ≤ k`, `completeEquipartiteGraph 2 k` (`K_{k, k}`) is isomorphic to the cyclic
Cayley graph over `Multiplicative (ZMod (2 * k))` with connection set
`oddResiduesZModEven k`. -/
def completeEquipartiteTwoIsoZModEvenCayley {k : ℕ} [NeZero k] (hk : 2 ≤ k) :
    completeEquipartiteGraph 2 k ≃g
      rightCayley
        (oddResiduesZModEven k : Set (Multiplicative (ZMod (2 * k)))) where
  toEquiv :=
    { toFun := fun p ↦ Multiplicative.ofAdd (((2 * p.2.val + p.1.val : ℕ) : ZMod (2 * k)))
      invFun := fun g ↦
        (⟨(Multiplicative.toAdd g).val % 2, Nat.mod_lt _ (by decide)⟩,
          ⟨(Multiplicative.toAdd g).val / 2, Nat.div_lt_of_lt_mul (ZMod.val_lt _)⟩)
      left_inv := fun ⟨i, j⟩ ↦ by
        have : NeZero (2 * k) := ⟨by omega⟩
        have hlt : 2 * j.val + i.val < 2 * k := by omega
        ext <;> simp only [toAdd_ofAdd, ZMod.val_natCast, Nat.mod_eq_of_lt hlt] <;> omega
      right_inv := fun g ↦ by
        apply Multiplicative.toAdd.injective
        simp only [toAdd_ofAdd]
        rw [Nat.div_add_mod, ZMod.natCast_zmod_val] }
  map_rel_iff' {p q} := by
    have : NeZero (2 * k) := ⟨by omega⟩
    have h1 : (1 : Multiplicative (ZMod (2 * k))) ∉ oddResiduesZModEven k := by
      simp [oddResiduesZModEven]
    have hS : ∀ x ∈ oddResiduesZModEven k, x⁻¹ ∈ oddResiduesZModEven k := fun x hx ↦ by
      simp only [oddResiduesZModEven, Finset.mem_filter, Finset.mem_univ, true_and, toAdd_inv]
        at hx ⊢
      have h0 := zmod_two_mul_sub_mod_two (0 : ZMod (2 * k)) (Multiplicative.toAdd x)
      rw [zero_sub, ZMod.val_zero] at h0
      exact h0.mpr (by omega)
    rw [rightCayley_adj_iff_mem h1 hS]
    simp only [Finset.mem_coe, oddResiduesZModEven, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.coe_fn_mk, ← ofAdd_neg, ← ofAdd_add, toAdd_ofAdd, ← sub_eq_add_neg,
      zmod_two_mul_sub_mod_two]
    have hp : 2 * p.2.val + p.1.val < 2 * k := by omega
    have hq : 2 * q.2.val + q.1.val < 2 * k := by omega
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hq,
      completeEquipartiteGraph_adj]
    omega

end EquipartiteWitnesses

/-! ### 2. Classifications for Valencies `k = 2, 3, 4, 5` -/

section ValenciesTwoToFive

/-- **Valency `k = 2`**: any `(n, 2, l; a, c)`-Neumaier graph has parameters `(4, 2, 0; 1, 2)`,
is isomorphic to `cycleGraph 4` and `completeEquipartiteGraph 2 2`, and is realized as a strongly
regular Neumaier Cayley graph over `Multiplicative (ZMod 4)`. -/
theorem valency_two_classification {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n l a c : ℕ}
    (hN : IsNeumaierWith G n 2 l a c) :
    n = 4 ∧ l = 0 ∧ a = 1 ∧ c = 2 ∧
      G.IsSRGWith 4 2 0 2 ∧
      Nonempty (G ≃g cycleGraph 4) ∧
      Nonempty (G ≃g completeEquipartiteGraph 2 2) ∧
      let Gc := rightCayley
        (zmodFourFinset : Set (Multiplicative (ZMod 4)))
      IsNeumaierWith Gc 4 2 0 1 2 ∧ Gc.IsSRGWith 4 2 0 2 := by
  obtain ⟨hn, _, hl, ha, hc, hcyc⟩ := hN.of_k_le_c hN.two_le_c
  subst hn hl ha hc
  obtain ⟨_, hSRG, hiso⟩ :=
    iso_completeEquipartiteGraph_of_isEdgeRegularWith (r := 2) (t := 2) hN.isEdgeRegularWith
      (by decide) (by decide)
  obtain ⟨hNc, hSRGc, _⟩ := witness_zmod_four
  exact ⟨rfl, rfl, rfl, rfl, hSRG, hcyc, hiso, hNc, hSRGc⟩

/-- **Valency `k = 3`**: any diameter-`2` `(n, 3, l; a, c)`-Neumaier graph has parameters
`(6, 3, 0; 1, 2)`, is strongly regular `(6, 3, 0, 3)`, is isomorphic to
`completeEquipartiteGraph 2 3` (`K_{3, 3}`), and is realized as a strongly regular Neumaier
Cayley graph over `Multiplicative (ZMod 6)`. -/
theorem valency_three_classification {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n l a c : ℕ}
    (hN : IsNeumaierWith G n 3 l a c) (hdiam : G.ediam ≤ 2) :
    n = 6 ∧ l = 0 ∧ a = 1 ∧ c = 2 ∧
      G.IsSRGWith 6 3 0 3 ∧
      Nonempty (G ≃g completeEquipartiteGraph 2 3) ∧
      let Gc := rightCayley
        (oddResiduesZModEven 3 : Set (Multiplicative (ZMod 6)))
      IsNeumaierWith Gc 6 3 0 1 2 ∧ Gc.IsSRGWith 6 3 0 3 := by
  have _ := hN.card_le_of_ediam_le_two hdiam
  have hc2 := hN.two_le_c; have hck := hN.c_le_k
  have ha1 := hN.a_pos; have hac := hN.a_lt_c
  have hl_lo := hN.sub_two_le_l; have hl_hi := hN.l_add_one_lt_k
  have hl_ub : l ≤ 1 := by omega
  have hkn := hN.k_add_one_lt_n
  have heq1 := eq_3_1 hN; have heq2 := eq_3_2 hN
  have hpar : n = 6 ∧ l = 0 ∧ a = 1 ∧ c = 2 := by
    interval_cases c
    · interval_cases a; interval_cases l <;> omega
    · have ha : a = 1 := by interval_cases a <;> interval_cases l <;> omega
      exact absurd (remark_3_2 (ha ▸ hN)).2 (by decide)
  rcases hpar with ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨_, hSRG, hiso⟩ :=
    iso_completeEquipartiteGraph_of_isEdgeRegularWith (r := 2) (t := 3) hN.isEdgeRegularWith
      (by decide) (by decide)
  obtain ⟨hSRG_k, hN_k, _⟩ := completeEquipartiteGraph_neumaier_witness (r := 2) (t := 3)
    (by decide) (by decide)
  let φ := completeEquipartiteTwoIsoZModEvenCayley (k := 3) (by decide)
  exact ⟨rfl, rfl, rfl, rfl, hSRG, hiso,
    (iso_isNeumaierWith_iff φ).mp hN_k, φ.isSRGWith_iff.mp hSRG_k⟩

/-- **Valency `k = 4` feasibility**: any diameter-`2` `(n, 4, l; a, c)`-Neumaier graph has
parameters `(n, l, a, c)` in `{(8, 0, 1, 2), (6, 2, 2, 3), (9, 1, 1, 3)}`. -/
theorem valency_four_feasible {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n l a c : ℕ}
    (hN : IsNeumaierWith G n 4 l a c) (hdiam : G.ediam ≤ 2) :
    (n = 8 ∧ l = 0 ∧ a = 1 ∧ c = 2) ∨
      (n = 6 ∧ l = 2 ∧ a = 2 ∧ c = 3) ∨
      (n = 9 ∧ l = 1 ∧ a = 1 ∧ c = 3) := by
  have _ := hN.card_le_of_ediam_le_two hdiam
  have hc2 := hN.two_le_c; have hck := hN.c_le_k
  have ha1 := hN.a_pos; have hac := hN.a_lt_c
  have hl_lo := hN.sub_two_le_l; have hl_hi := hN.l_add_one_lt_k
  have hl_ub : l ≤ 2 := by omega
  have hkn := hN.k_add_one_lt_n
  have heq1 := eq_3_1 hN; have heq2 := eq_3_2 hN
  interval_cases c
  · interval_cases a
    interval_cases l
    · left; omega
    · omega
    · omega
  · interval_cases a
    · have hl1 : l = 1 := (remark_3_1 hN).1; subst hl1; right; right; omega
    · interval_cases l
      · omega
      · right; left; omega
  · interval_cases a <;> interval_cases l <;> (try omega)
    have hrem := remark_3_1 hN; omega

/-- **Valency `k = 4` classification**: every diameter-`2` `(n, 4, l; a, c)`-Neumaier graph is
isomorphic to `completeEquipartiteGraph 2 4` (`K_{4, 4}`), `completeEquipartiteGraph 3 2`
(`K_{2, 2, 2}`), or `squareGridGraph (Fin 3)` (`L_2(3)`), hence strongly regular, and all three
are realized as strongly regular Neumaier Cayley graphs. -/
theorem valency_four_classification {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n l a c : ℕ}
    (hN : IsNeumaierWith G n 4 l a c) (hdiam : G.ediam ≤ 2) :
    (n = 8 ∧ l = 0 ∧ a = 1 ∧ c = 2 ∧ G.IsSRGWith 8 4 0 4 ∧
        Nonempty (G ≃g completeEquipartiteGraph 2 4) ∧
        let Gc := rightCayley
          (oddResiduesZModEven 4 : Set (Multiplicative (ZMod 8)))
        IsNeumaierWith Gc 8 4 0 1 2 ∧ Gc.IsSRGWith 8 4 0 4) ∨
      (n = 6 ∧ l = 2 ∧ a = 2 ∧ c = 3 ∧ G.IsSRGWith 6 4 2 4 ∧
        Nonempty (G ≃g completeEquipartiteGraph 3 2) ∧
        let Gc := rightCayley
          (zmodSixFinset : Set (Multiplicative (ZMod 6)))
        IsNeumaierWith Gc 6 4 2 2 3 ∧ Gc.IsSRGWith 6 4 2 4) ∨
      (n = 9 ∧ l = 1 ∧ a = 1 ∧ c = 3 ∧ G.IsSRGWith 9 4 1 2 ∧
        Nonempty (G ≃g squareGridGraph (Fin 3)) ∧
        let Gc := rightCayley
          (zmodThreeSqFinset : Set (Multiplicative (ZMod 3 × ZMod 3)))
        IsNeumaierWith Gc 9 4 1 1 3 ∧ Gc.IsSRGWith 9 4 1 2) := by
  rcases valency_four_feasible hN hdiam with
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · left
    obtain ⟨_, hSRG, hiso⟩ :=
      iso_completeEquipartiteGraph_of_isEdgeRegularWith (r := 2) (t := 4) hN.isEdgeRegularWith
        (by decide) (by decide)
    obtain ⟨hSRG_k, hN_k, _⟩ := completeEquipartiteGraph_neumaier_witness (r := 2) (t := 4)
      (by decide) (by decide)
    let φ := completeEquipartiteTwoIsoZModEvenCayley (k := 4) (by decide)
    exact ⟨rfl, rfl, rfl, rfl, hSRG, hiso,
      (iso_isNeumaierWith_iff φ).mp hN_k, φ.isSRGWith_iff.mp hSRG_k⟩
  · right; left
    obtain ⟨_, hSRG, hiso⟩ :=
      iso_completeEquipartiteGraph_of_isEdgeRegularWith (r := 3) (t := 2) hN.isEdgeRegularWith
        (by decide) (by decide)
    obtain ⟨hNc, hSRGc, _⟩ := witness_zmod_six
    exact ⟨rfl, rfl, rfl, rfl, hSRG, hiso, hNc, hSRGc⟩
  · right; right
    obtain ⟨hiso, hSRG⟩ := iso_squareGridGraph_of_isNeumaierWith (m := 3) (by decide) hN
    obtain ⟨hNc, hSRGc, _⟩ := witness_zmod_three_prod
    exact ⟨rfl, rfl, rfl, rfl, hSRG, hiso, hNc, hSRGc⟩

/-- **Valency `k = 5`**: any diameter-`2` `(n, 5, l; a, c)`-Neumaier graph has parameters
`(10, 5, 0; 1, 2)`, is strongly regular `(10, 5, 0, 5)`, is isomorphic to
`completeEquipartiteGraph 2 5` (`K_{5, 5}`), and is realized as a strongly regular Neumaier
Cayley graph over `Multiplicative (ZMod 10)`. -/
theorem valency_five_classification {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n l a c : ℕ}
    (hN : IsNeumaierWith G n 5 l a c) (hdiam : G.ediam ≤ 2) :
    n = 10 ∧ l = 0 ∧ a = 1 ∧ c = 2 ∧
      G.IsSRGWith 10 5 0 5 ∧
      Nonempty (G ≃g completeEquipartiteGraph 2 5) ∧
      let Gc := rightCayley
        (oddResiduesZModEven 5 : Set (Multiplicative (ZMod 10)))
      IsNeumaierWith Gc 10 5 0 1 2 ∧ Gc.IsSRGWith 10 5 0 5 := by
  have _ := hN.card_le_of_ediam_le_two hdiam
  have hc2 := hN.two_le_c; have hck := hN.c_le_k
  have ha1 := hN.a_pos; have hac := hN.a_lt_c
  have hl_lo := hN.sub_two_le_l; have hl_hi := hN.l_add_one_lt_k
  have hl_ub : l ≤ 3 := by omega
  have hkn := hN.k_add_one_lt_n
  have heq1 := eq_3_1 hN; have heq2 := eq_3_2 hN
  have hpar : n = 10 ∧ l = 0 ∧ a = 1 ∧ c = 2 := by
    interval_cases c
    · interval_cases a; interval_cases l <;> omega
    · interval_cases a
      · exact absurd (remark_3_2 hN).2 (by decide)
      · interval_cases l <;> omega
    · interval_cases a
      · have hrem := remark_3_1 hN; omega
      · interval_cases l <;> omega
      · interval_cases l <;> omega
    · interval_cases a
      · have hrem := remark_3_1 hN; omega
      · interval_cases l; omega
      · interval_cases l; omega
      · interval_cases l; omega
  rcases hpar with ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨_, hSRG, hiso⟩ :=
    iso_completeEquipartiteGraph_of_isEdgeRegularWith (r := 2) (t := 5) hN.isEdgeRegularWith
      (by decide) (by decide)
  obtain ⟨hSRG_k, hN_k, _⟩ := completeEquipartiteGraph_neumaier_witness (r := 2) (t := 5)
    (by decide) (by decide)
  let φ := completeEquipartiteTwoIsoZModEvenCayley (k := 5) (by decide)
  exact ⟨rfl, rfl, rfl, rfl, hSRG, hiso,
    (iso_isNeumaierWith_iff φ).mp hN_k, φ.isSRGWith_iff.mp hSRG_k⟩

end ValenciesTwoToFive

/-! ### 3. Valency `k = 6`: Feasibility, Equipartite Cases, `W(2)`, `H(2, 4)`, and `(Petersen)ᶜ` -/

section ValencySix

/-- **Valency `k = 6` feasibility**: any diameter-`2` `(n, 6, l; a, c)`-Neumaier graph has
parameters `(n, l, a, c)` in `{(12, 0, 1, 2), (15, 1, 1, 3), (9, 3, 2, 3), (16, 2, 1, 4),
(10, 3, 2, 4), (8, 4, 3, 4)}` . -/
theorem valency_six_feasible {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n l a c : ℕ}
    (hN : IsNeumaierWith G n 6 l a c) (hdiam : G.ediam ≤ 2) :
    (n = 12 ∧ l = 0 ∧ a = 1 ∧ c = 2) ∨
      (n = 15 ∧ l = 1 ∧ a = 1 ∧ c = 3) ∨
      (n = 9 ∧ l = 3 ∧ a = 2 ∧ c = 3) ∨
      (n = 16 ∧ l = 2 ∧ a = 1 ∧ c = 4) ∨
      (n = 10 ∧ l = 3 ∧ a = 2 ∧ c = 4) ∨
      (n = 8 ∧ l = 4 ∧ a = 3 ∧ c = 4) := by
  have _ := hN.card_le_of_ediam_le_two hdiam
  have hc2 := hN.two_le_c; have hck := hN.c_le_k
  have ha1 := hN.a_pos; have hac := hN.a_lt_c
  have hl_lo := hN.sub_two_le_l; have hl_hi := hN.l_add_one_lt_k
  have hl_ub : l ≤ 4 := by omega
  have hkn := hN.k_add_one_lt_n
  have heq1 := eq_3_1 hN; have heq2 := eq_3_2 hN
  interval_cases c
  · interval_cases a; interval_cases l <;> left <;> omega
  · interval_cases a
    · have hl1 : l = 1 := (remark_3_1 hN).1; subst hl1; right; left; omega
    · interval_cases l
      · omega
      · omega
      · right; right; left; omega
      · omega
  · interval_cases a
    · have hl2 : l = 2 := (remark_3_1 hN).1; subst hl2; right; right; right; left; omega
    · interval_cases l
      · omega
      · right; right; right; right; left; omega
      · omega
    · interval_cases l
      · omega
      · omega
      · right; right; right; right; right; omega
  · interval_cases a
    · have hrem := remark_3_1 hN; omega
    · interval_cases l <;> omega
    · interval_cases l <;> omega
    · interval_cases l <;> omega
  · interval_cases a
    · have hrem := remark_3_1 hN; omega
    · interval_cases l; omega
    · interval_cases l; omega
    · interval_cases l; omega
    · interval_cases l; omega

/-- Complete equipartite classification for the three equipartite parameter sets at `k = 6`:
`K_{6, 6}` (`(12, 0, 1, 2)`), `K_{3, 3, 3}` (`(9, 3, 2, 3)`), and `K_{2, 2, 2, 2}`
(`(8, 4, 3, 4)`), with strong regularity and Cayley realizations. -/
theorem valency_six_equipartite_classification {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n l a c : ℕ}
    (hN : IsNeumaierWith G n 6 l a c)
    (hcase : (n = 12 ∧ l = 0 ∧ a = 1 ∧ c = 2) ∨
      (n = 9 ∧ l = 3 ∧ a = 2 ∧ c = 3) ∨
      (n = 8 ∧ l = 4 ∧ a = 3 ∧ c = 4)) :
    (n = 12 ∧ l = 0 ∧ a = 1 ∧ c = 2 ∧ G.IsSRGWith 12 6 0 6 ∧
        Nonempty (G ≃g completeEquipartiteGraph 2 6) ∧
        let Gc := rightCayley
          (oddResiduesZModEven 6 : Set (Multiplicative (ZMod 12)))
        IsNeumaierWith Gc 12 6 0 1 2 ∧ Gc.IsSRGWith 12 6 0 6) ∨
      (n = 9 ∧ l = 3 ∧ a = 2 ∧ c = 3 ∧ G.IsSRGWith 9 6 3 6 ∧
        Nonempty (G ≃g completeEquipartiteGraph 3 3) ∧
        ∃ S : Set (Multiplicative (ZMod 3 × ZMod 3)),
          Nonempty (completeEquipartiteGraph 3 3 ≃g
            rightCayley S)) ∨
      (n = 8 ∧ l = 4 ∧ a = 3 ∧ c = 4 ∧ G.IsSRGWith 8 6 4 6 ∧
        Nonempty (G ≃g completeEquipartiteGraph 4 2) ∧
        ∃ S : Set (Multiplicative (ZMod 4 × ZMod 2)),
          Nonempty (completeEquipartiteGraph 4 2 ≃g
            rightCayley S)) := by
  rcases hcase with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · left
    obtain ⟨_, hSRG, hiso⟩ :=
      iso_completeEquipartiteGraph_of_isEdgeRegularWith (r := 2) (t := 6) hN.isEdgeRegularWith
        (by decide) (by decide)
    obtain ⟨hSRG_k, hN_k, _⟩ := completeEquipartiteGraph_neumaier_witness (r := 2) (t := 6)
      (by decide) (by decide)
    let φ := completeEquipartiteTwoIsoZModEvenCayley (k := 6) (by decide)
    exact ⟨rfl, rfl, rfl, rfl, hSRG, hiso,
      (iso_isNeumaierWith_iff φ).mp hN_k, φ.isSRGWith_iff.mp hSRG_k⟩
  · right; left
    obtain ⟨_, hSRG, hiso⟩ :=
      iso_completeEquipartiteGraph_of_isEdgeRegularWith (r := 3) (t := 3) hN.isEdgeRegularWith
        (by decide) (by decide)
    obtain ⟨_, _, hex⟩ := completeEquipartiteGraph_neumaier_witness (r := 3) (t := 3)
      (by decide) (by decide)
    exact ⟨rfl, rfl, rfl, rfl, hSRG, hiso, hex⟩
  · right; right
    obtain ⟨_, hSRG, hiso⟩ :=
      iso_completeEquipartiteGraph_of_isEdgeRegularWith (r := 4) (t := 2) hN.isEdgeRegularWith
        (by decide) (by decide)
    obtain ⟨_, _, hex⟩ := completeEquipartiteGraph_neumaier_witness (r := 4) (t := 2)
      (by decide) (by decide)
    exact ⟨rfl, rfl, rfl, rfl, hSRG, hiso, hex⟩

/-- Every `(15, 6, 1; 1, 3)`-Neumaier graph is strongly regular with parameters `(15, 6, 1, 3)`. -/
theorem isSRGWith_fifteen_six_one_three {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hN : IsNeumaierWith G 15 6 1 1 3) :
    G.IsSRGWith 15 6 1 3 := by
  obtain ⟨C, hC⟩ := hN.exists_regularClique
  simpa using hC.isSRGWith_of_card_eq_three_of_nexus_eq_one hN.isEdgeRegularWith hN.ne_top

/-- **No Cayley realization of `(15, 6, 1; 1, 3)`**: every group of order `15` is cyclic and no
non-trivial (`μ = 3 < 6`) strongly regular Neumaier Cayley graph exists over a cyclic group. -/
theorem no_neumaier_cayley_fifteen_six {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (S : Set G) [DecidableRel (rightCayley S).Adj] :
    ¬ IsNeumaierWith (rightCayley S) 15 6 1 1 3 := by
  intro hN
  have : IsCyclic G := isCyclic_of_card_eq_fifteen hN.card_eq
  have hSRG := isSRGWith_fifteen_six_one_three hN
  exact not_isNeumaier_of_rightCayley_isSRGWith_lt S hSRG (by decide) hN.isNeumaier

/-- The collinearity graph of the symplectic generalized quadrangle `W(2)` (`15` vertices,
`6`-regular). -/
def symplecticTwoGraph : SimpleGraph Configuration.SymplecticTwoPoint where
  Adj p q := p ≠ q ∧ ∃ i : Fin 15,
    Configuration.symplecticTwoInc p i = true ∧ Configuration.symplecticTwoInc q i = true
  symm.symm _ _ h := ⟨h.1.symm, h.2.imp fun _ hi ↦ ⟨hi.2, hi.1⟩⟩
  loopless.irrefl _ h := h.1 rfl

/-- Decidable adjacency instance for `symplecticTwoGraph`. -/
instance instDecidableRelSymplecticTwoGraphAdj : DecidableRel symplecticTwoGraph.Adj :=
  fun p q ↦ inferInstanceAs (Decidable (p ≠ q ∧ ∃ i : Fin 15,
    Configuration.symplecticTwoInc p i = true ∧ Configuration.symplecticTwoInc q i = true))

/-- The collinearity graph of `W(2)` is a `(15, 6, 1, 3)`-strongly regular Neumaier graph. -/
theorem witness_symplecticTwo_neumaier_srg :
    IsNeumaierWith symplecticTwoGraph 15 6 1 1 3 ∧
      symplecticTwoGraph.IsSRGWith 15 6 1 3 := by
  have htop : symplecticTwoGraph ≠ ⊤ := fun h ↦ by
    have h01 : symplecticTwoGraph.Adj (0 : Fin 15) 1 := h ▸ (top_adj (0 : Fin 15) 1).mpr (by decide)
    revert h01; decide
  have hreg : symplecticTwoGraph.IsRegularOfDegree 6 := fun p ↦ by fin_cases p <;> decide
  have hl : ∀ p q : Fin 15, symplecticTwoGraph.Adj p q →
      Fintype.card (symplecticTwoGraph.commonNeighbors p q) = 1 := by
    intro p q hpq
    rw [← symplecticTwoGraph.card_neighborFinset_inter_eq_card_commonNeighbors]
    fin_cases p <;> revert q hpq <;> decide
  let C : Finset (Fin 15) :=
    Finset.univ.filter (fun p : Fin 15 ↦ Configuration.symplecticTwoInc p 0 = true)
  have hC : symplecticTwoGraph.IsRegularCliqueWith C 3 1 := by
    refine ⟨⟨fun p hp q hq hpq ↦ ?_, by decide, by decide, fun p hp ↦ ?_⟩, by decide⟩
    · revert p hp q hq hpq; decide
    · fin_cases p <;> revert hp <;> decide
  have hN : IsNeumaierWith symplecticTwoGraph 15 6 1 1 3 :=
    ⟨htop, ⟨rfl, by decide, hreg, hl⟩, ⟨C, hC⟩⟩
  exact ⟨hN, isSRGWith_fifteen_six_one_three hN⟩

/-- The collinearity graph of `W(2)` is not isomorphic to any Cayley graph. -/
theorem symplecticTwoGraph_not_iso_cayley {G : Type*} [Group G] (S : Set G) :
    IsEmpty (symplecticTwoGraph ≃g rightCayley S) :=
  ⟨fun φ ↦ by
    classical
    let _ : Fintype G := Fintype.ofEquiv _ φ.toEquiv
    exact no_neumaier_cayley_fifteen_six S
      ((iso_isNeumaierWith_iff φ).mp witness_symplecticTwo_neumaier_srg.1)⟩

private def squareGridFinFourIsoHamming :
    squareGridGraph (Fin 4) ≃g uniformHammingGraph 2 4 where
  toEquiv :=
    { toFun := fun p ↦ ![p.1, p.2]
      invFun := fun f ↦ (f 0, f 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun f ↦ by ext i; fin_cases i <;> rfl }
  map_rel_iff' {p q} := by
    change (uniformHammingGraph 2 4).Adj ![p.1, p.2] ![q.1, q.2] ↔
      (squareGridGraph (Fin 4)).Adj p q
    rw [uniformHammingGraph_adj, squareGridGraph_adj]
    refine ⟨?_, ?_⟩
    · rintro ⟨i, hne, hall⟩
      fin_cases i
      · exact Or.inr ⟨hne, hall 1 (by decide)⟩
      · exact Or.inl ⟨hall 0 (by decide), hne⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · refine ⟨1, h2, fun j hj ↦ ?_⟩; fin_cases j <;> simp_all
      · refine ⟨0, h1, fun j hj ↦ ?_⟩; fin_cases j <;> simp_all

/-- **Case `(16, 6, 2; 1, 4)`**: every `(16, 6, 2; 1, 4)`-Neumaier graph is isomorphic to
`squareGridGraph (Fin 4)` and `uniformHammingGraph 2 4` (`H(2, 4)`), is strongly regular
`(16, 6, 2, 2)`, and is realized as a Cayley graph over `Multiplicative (ZMod 4 × ZMod 4)`. -/
theorem valency_six_sixteen_iso_hamming {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hN : IsNeumaierWith G 16 6 2 1 4) :
    G.IsSRGWith 16 6 2 2 ∧
      Nonempty (G ≃g squareGridGraph (Fin 4)) ∧
      Nonempty (G ≃g uniformHammingGraph 2 4) ∧
      ∃ S : Set (Multiplicative (ZMod 4 × ZMod 4)),
        Nonempty (G ≃g rightCayley S) := by
  obtain ⟨⟨φ⟩, hSRG⟩ := iso_squareGridGraph_of_isNeumaierWith (m := 4) (by decide) hN
  obtain ⟨_, _, ⟨ψ⟩⟩ := example_4_6_lattice (n := 4) (by decide)
  exact ⟨hSRG, ⟨φ⟩, ⟨φ.trans squareGridFinFourIsoHamming⟩, _, ⟨φ.trans ψ⟩⟩

/-- Connection finset `±{(0, 1), (1, 0), (1, 1)}` (written multiplicatively) for the Shrikhande
graph on `Multiplicative (ZMod 4 × ZMod 4)`. -/
def shrikhandeFinset : Finset (Multiplicative (ZMod 4 × ZMod 4)) :=
  {Multiplicative.ofAdd (0, 1), Multiplicative.ofAdd (0, 3),
   Multiplicative.ofAdd (1, 0), Multiplicative.ofAdd (3, 0),
   Multiplicative.ofAdd (1, 1), Multiplicative.ofAdd (3, 3)}

/-- The Shrikhande graph on `Multiplicative (ZMod 4 × ZMod 4)` (`16` vertices, `6`-regular). -/
abbrev shrikhandeGraph : SimpleGraph (Multiplicative (ZMod 4 × ZMod 4)) :=
  rightCayley
    (shrikhandeFinset : Set (Multiplicative (ZMod 4 × ZMod 4)))

private lemma shrikhandeFinset_triangle_free :
    ∀ x ∈ shrikhandeFinset, ∀ y ∈ shrikhandeFinset, ∀ z ∈ shrikhandeFinset,
      x * y⁻¹ ∈ shrikhandeFinset → y * z⁻¹ ∈ shrikhandeFinset →
      x * z⁻¹ ∈ shrikhandeFinset → False := by
  intro x hx y hy z hz hxy hyz hxz
  simp only [shrikhandeFinset, Finset.mem_insert, Finset.mem_singleton] at hx hy hz hxy hyz hxz
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [← ofAdd_neg, ← ofAdd_add, Equiv.apply_eq_iff_eq] at hxy hyz hxz <;>
    revert hxy hyz hxz <;> decide

/-- The Shrikhande graph is strongly regular with parameters `(16, 6, 2, 2)` (cospectral with
`H(2, 4)`), yet is not a Neumaier graph because its connection set is triangle-free. -/
theorem witness_shrikhande_srg_not_neumaier :
    shrikhandeGraph.IsSRGWith 16 6 2 2 ∧ ¬ IsNeumaier shrikhandeGraph := by
  have h1 : (1 : Multiplicative (ZMod 4 × ZMod 4)) ∉ shrikhandeFinset := by decide
  have hS : ∀ x ∈ shrikhandeFinset, x⁻¹ ∈ shrikhandeFinset := by decide
  have hreg : shrikhandeGraph.IsRegularOfDegree 6 :=
    isRegularOfDegree_rightCayley_finset shrikhandeFinset h1 hS
  have hcn : ∀ g : Multiplicative (ZMod 4 × ZMod 4), g ≠ 1 →
      Fintype.card (shrikhandeGraph.commonNeighbors g 1) = 2 := by
    intro g hg
    rw [← shrikhandeGraph.card_neighborFinset_inter_eq_card_commonNeighbors]
    rcases h : Multiplicative.toAdd g with ⟨a, b⟩
    have hg_eq : g = Multiplicative.ofAdd (a, b) := by rw [← h, ofAdd_toAdd]
    subst hg_eq; clear h
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl hg | decide
  have hSRG : shrikhandeGraph.IsSRGWith 16 6 2 2 := by
    refine ⟨by decide, hreg, fun u v huv ↦ ?_, fun u v hne _ ↦ ?_⟩
    · have hsh := (rightCayleyMulRightIso
        (shrikhandeFinset : Set (Multiplicative (ZMod 4 × ZMod 4))) v⁻¹).card_commonNeighbors_eq u v
      simp only [rightCayleyMulRightIso_apply, mul_inv_cancel] at hsh
      rw [← hsh, hcn (u * v⁻¹) (mul_inv_eq_one.not.mpr huv.ne)]
    · have hsh := (rightCayleyMulRightIso
        (shrikhandeFinset : Set (Multiplicative (ZMod 4 × ZMod 4))) v⁻¹).card_commonNeighbors_eq u v
      simp only [rightCayleyMulRightIso_apply, mul_inv_cancel] at hsh
      rw [← hsh, hcn (u * v⁻¹) (mul_inv_eq_one.not.mpr hne)]
  refine ⟨hSRG, fun hN ↦ ?_⟩
  obtain ⟨a, c, hNW⟩ := isNeumaierWith_of_isNeumaier_of_isSRGWith hN hSRG
  have hc2 := hNW.two_le_c; have hck := hNW.c_le_k; have ha1 := hNW.a_pos; have hac := hNW.a_lt_c
  have heq1 := eq_3_1 hNW; have heq2 := eq_3_2 hNW
  have hac_eq : a = 1 ∧ c = 4 := by
    interval_cases c
    · interval_cases a; norm_num at heq1
    · interval_cases a <;> norm_num at heq1
    · interval_cases a <;> first | exact ⟨rfl, rfl⟩ | norm_num at heq1
    all_goals
      interval_cases a
      · norm_num at heq2
      all_goals norm_num at heq1
  rcases hac_eq with ⟨rfl, rfl⟩
  obtain ⟨C, hC, h1C⟩ := hNW.exists_regularClique_one_mem
  have hsub : C.erase 1 ⊆ shrikhandeFinset := erase_one_subset_connection h1 hS hC h1C
  have hcard3 : (C.erase 1).card = 3 := by rw [Finset.card_erase_of_mem h1C, hC.card_eq]
  obtain ⟨x, y, z, hxy, hxz, hyz, heq⟩ := Finset.card_eq_three.mp hcard3
  have hxE : x ∈ C.erase 1 := heq ▸ by simp
  have hyE : y ∈ C.erase 1 := heq ▸ by simp
  have hzE : z ∈ C.erase 1 := heq ▸ by simp
  exact shrikhandeFinset_triangle_free x (hsub hxE) y (hsub hyE) z (hsub hzE)
    ((rightCayley_adj_iff_mem h1 hS x y).mp
      (hC.isClique (Finset.mem_erase.mp hxE).2 (Finset.mem_erase.mp hyE).2 hxy))
    ((rightCayley_adj_iff_mem h1 hS y z).mp
      (hC.isClique (Finset.mem_erase.mp hyE).2 (Finset.mem_erase.mp hzE).2 hyz))
    ((rightCayley_adj_iff_mem h1 hS x z).mp
      (hC.isClique (Finset.mem_erase.mp hxE).2 (Finset.mem_erase.mp hzE).2 hxz))

private lemma dihedralFive_three_set_obstruction (x y z : DihedralGroup 5)
    (h1 : (1 : DihedralGroup 5) ∉ ({x, y, z} : Finset (DihedralGroup 5)))
    (hcard : ({x, y, z} : Finset (DihedralGroup 5)).card = 3)
    (hinv : ∀ w ∈ ({x, y, z} : Finset (DihedralGroup 5)),
      w⁻¹ ∈ ({x, y, z} : Finset (DihedralGroup 5))) :
    ∃ g : DihedralGroup 5, g ≠ 1 ∧ g ∉ ({x, y, z} : Finset (DihedralGroup 5)) ∧
      ({t ∈ ({x, y, z} : Finset (DihedralGroup 5)) |
        g * t⁻¹ ∈ ({x, y, z} : Finset (DihedralGroup 5))}).card ≠ 1 := by
  rcases x with dx | ix <;> rcases y with dy | iy <;> rcases z with dz | iz
  · fin_cases dx <;> revert dy dz h1 hcard hinv <;> decide
  · fin_cases dx <;> revert dy iz h1 hcard hinv <;> decide
  · fin_cases dx <;> revert iy dz h1 hcard hinv <;> decide
  · fin_cases dx <;> revert iy iz h1 hcard hinv <;> decide
  · fin_cases ix <;> revert dy dz h1 hcard hinv <;> decide
  · fin_cases ix <;> revert dy iz h1 hcard hinv <;> decide
  · fin_cases ix <;> revert iy dz h1 hcard hinv <;> decide
  · fin_cases ix <;> revert iy iz h1 hcard hinv <;> decide

private lemma not_dihedralFive_compl_srg (T : Finset (DihedralGroup 5))
    (h1 : (1 : DihedralGroup 5) ∉ T) (hT3 : T.card = 3)
    (hTinv : ∀ x ∈ T, x⁻¹ ∈ T)
    (hmu : ∀ g : DihedralGroup 5, g ≠ 1 → g ∉ T →
      ((rightCayley (T : Set (DihedralGroup 5))).neighborFinset g ∩
        (rightCayley (T : Set (DihedralGroup 5))).neighborFinset 1).card = 1) :
    False := by
  let H := rightCayley (T : Set (DihedralGroup 5))
  have hnbr1 : H.neighborFinset 1 = T := rightCayley_neighborFinset_one h1 hTinv
  have hmu' : ∀ g : DihedralGroup 5, g ≠ 1 → g ∉ T → (T.filter fun t ↦ g * t⁻¹ ∈ T).card = 1 :=
    fun g hg1 hgT ↦ by
      have hm := hmu g hg1 hgT
      have heq : H.neighborFinset g ∩ H.neighborFinset 1 = T.filter fun t ↦ g * t⁻¹ ∈ T := by
        ext t
        rw [Finset.mem_inter, hnbr1, mem_neighborFinset, rightCayley_adj_iff_mem h1 hTinv,
          Finset.mem_filter]
        tauto
      rwa [heq] at hm
  obtain ⟨x, y, z, _, _, _, rfl⟩ := Finset.card_eq_three.mp hT3
  obtain ⟨g, hg1, hgT, hne1⟩ := dihedralFive_three_set_obstruction x y z h1 hT3 hTinv
  exact hne1 (hmu' g hg1 hgT)

/-- **No Cayley realization of `(10, 6, 3; 2, 4)`**: every group of order `10` is cyclic or
isomorphic to `DihedralGroup 5`, and neither admits a `(10, 6, 3; 2, 4)`-Neumaier Cayley graph. -/
theorem no_neumaier_cayley_ten_six {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (S : Set G) [DecidableRel (rightCayley S).Adj] :
    ¬ IsNeumaierWith (rightCayley S) 10 6 3 2 4 := by
  intro hN
  have hSRG := isSRGWith_ten_six_three_four hN
  rcases card_eq_ten_isCyclic_or_dihedral hN.card_eq with hcyc | he
  · exact not_isNeumaier_of_rightCayley_isSRGWith_lt S hSRG (by decide) hN.isNeumaier
  · obtain ⟨e⟩ := he
    let Γ := rightCayley S
    let T : Finset (DihedralGroup 5) :=
      Finset.univ.filter fun g : DihedralGroup 5 ↦ g ≠ 1 ∧ ¬ Γ.Adj (e g) 1
    let H := rightCayley (T : Set (DihedralGroup 5))
    have h1 : (1 : DihedralGroup 5) ∉ T := by simp [T]
    have hTinv : ∀ x ∈ T, x⁻¹ ∈ T := fun x hx ↦ by
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      refine ⟨inv_ne_one.mpr hx.1, fun hadj ↦ hx.2 ?_⟩
      have hsh := (rightCayleyMulRightIso S (e x)).map_rel_iff'.mpr hadj
      simpa [Γ, map_inv, inv_mul_cancel] using hsh.symm
    let φ : H ≃g Γᶜ :=
      { toEquiv := e.toEquiv
        map_rel_iff' := fun {u v} ↦ by
          change Γᶜ.Adj (e u) (e v) ↔ H.Adj u v
          rw [compl_adj, ne_eq, e.injective.eq_iff, rightCayley_adj_iff_mem h1 hTinv,
            Finset.mem_coe]
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Γ]
          have hsh := (rightCayleyMulRightIso S (e v)⁻¹).map_rel_iff' (a := e u) (b := e v)
          change (rightCayley S).Adj (e u * (e v)⁻¹) (e v * (e v)⁻¹) ↔
            (rightCayley S).Adj (e u) (e v) at hsh
          rw [mul_inv_cancel, ← map_inv, ← map_mul] at hsh
          rw [hsh]
          exact and_congr_left fun _ ↦ not_congr mul_inv_eq_one.symm }
    have hcompl : Γᶜ.IsSRGWith 10 3 0 1 := by simpa using hSRG.compl
    have hH_srg : H.IsSRGWith 10 3 0 1 := φ.isSRGWith_iff.mpr hcompl
    have hT3 : T.card = 3 := by
      rw [← rightCayley_neighborFinset_one h1 hTinv, card_neighborFinset_eq_degree]
      exact hH_srg.regular 1
    exact not_dihedralFive_compl_srg T h1 hT3 hTinv fun g hg1 hgT ↦ by
      have hna : ¬ H.Adj g 1 := fun hadj ↦
        hgT (by simpa using (rightCayley_adj_iff_mem h1 hTinv g 1).mp hadj)
      rw [H.card_neighborFinset_inter_eq_card_commonNeighbors]
      exact hH_srg.of_not_adj hg1 hna

/-- The `4`-element independent set `{(0, false), (2, false), (3, true), (4, true)}` of
`petersenGraph`, forming a `(4, 2)`-regular clique in `(petersenGraph)ᶜ`. -/
def petersenComplClique : Finset (Fin 5 × Bool) :=
  {((0 : Fin 5), false), ((2 : Fin 5), false), ((3 : Fin 5), true), ((4 : Fin 5), true)}

/-- The complement `(petersenGraph)ᶜ` of the Petersen graph is a `(10, 6, 3, 4)`-strongly regular
Neumaier graph. -/
theorem witness_petersen_compl :
    IsNeumaierWith (petersenGraph)ᶜ 10 6 3 2 4 ∧
      (petersenGraph)ᶜ.IsSRGWith 10 6 3 4 := by
  have htop : (petersenGraph)ᶜ ≠ ⊤ := fun h ↦ by
    have h01 : (petersenGraph)ᶜ.Adj ((0 : Fin 5), false) ((1 : Fin 5), false) :=
      h ▸ (top_adj ((0 : Fin 5), false) ((1 : Fin 5), false)).mpr (by decide)
    revert h01; decide
  have hreg : (petersenGraph)ᶜ.IsRegularOfDegree 6 := by
    intro x
    have hc := isRegularOfDegree_petersenGraph.compl x
    simpa [Fintype.card_prod] using hc
  have hl : ∀ x y : Fin 5 × Bool, (petersenGraph)ᶜ.Adj x y →
      Fintype.card ((petersenGraph)ᶜ.commonNeighbors x y) = 3 := by
    intro x y hxy
    rw [← (petersenGraph)ᶜ.card_neighborFinset_inter_eq_card_commonNeighbors]
    rcases x with ⟨i, b₁⟩; rcases y with ⟨j, b₂⟩
    fin_cases i <;> cases b₁ <;> revert j b₂ hxy <;> decide
  have hC : (petersenGraph)ᶜ.IsRegularCliqueWith petersenComplClique 4 2 := by
    refine ⟨⟨fun x hx y hy hxy ↦ ?_, by decide, by decide, fun x hx ↦ ?_⟩, by decide⟩
    · revert x hx y hy hxy; decide
    · rcases x with ⟨i, b⟩; fin_cases i <;> cases b <;> revert hx <;> decide
  have hN : IsNeumaierWith (petersenGraph)ᶜ 10 6 3 2 4 :=
    ⟨htop, ⟨by simp [Fintype.card_prod], by decide, hreg, hl⟩, ⟨petersenComplClique, hC⟩⟩
  exact ⟨hN, isSRGWith_ten_six_three_four hN⟩

/-- The complement of the Petersen graph is not isomorphic to any Cayley graph. -/
theorem petersenCompl_not_iso_cayley {G : Type*} [Group G] (S : Set G) :
    IsEmpty ((petersenGraph)ᶜ ≃g rightCayley S) :=
  ⟨fun φ ↦ by
    classical
    let _ : Fintype G := Fintype.ofEquiv _ φ.toEquiv
    exact no_neumaier_cayley_ten_six S
      ((iso_isNeumaierWith_iff φ).mp witness_petersen_compl.1)⟩

end ValencySix

/-! ### 4. Classification for Valency `k = 7` -/

section ValencySeven

/-- **Valency `k = 7`**: any diameter-`2` `(n, 7, l; a, c)`-Neumaier graph has parameters
`(14, 7, 0; 1, 2)`, is strongly regular `(14, 7, 0, 7)`, is isomorphic to
`completeEquipartiteGraph 2 7` (`K_{7, 7}`), and is realized as a strongly regular Neumaier
Cayley graph over `Multiplicative (ZMod 14)`. -/
theorem valency_seven_classification {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n l a c : ℕ}
    (hN : IsNeumaierWith G n 7 l a c) (hdiam : G.ediam ≤ 2) :
    n = 14 ∧ l = 0 ∧ a = 1 ∧ c = 2 ∧
      G.IsSRGWith 14 7 0 7 ∧
      Nonempty (G ≃g completeEquipartiteGraph 2 7) ∧
      let Gc := rightCayley
        (oddResiduesZModEven 7 : Set (Multiplicative (ZMod 14)))
      IsNeumaierWith Gc 14 7 0 1 2 ∧ Gc.IsSRGWith 14 7 0 7 := by
  have _ := hN.card_le_of_ediam_le_two hdiam
  have hc2 := hN.two_le_c; have hck := hN.c_le_k
  have ha1 := hN.a_pos; have hac := hN.a_lt_c
  have hl_lo := hN.sub_two_le_l; have hl_hi := hN.l_add_one_lt_k
  have hl_ub : l ≤ 5 := by omega
  have hkn := hN.k_add_one_lt_n
  have heq1 := eq_3_1 hN; have heq2 := eq_3_2 hN
  have hdvd6 := six_dvd_mul_of_isEdgeRegularWith hN.isEdgeRegularWith
  have hpar : n = 14 ∧ l = 0 ∧ a = 1 ∧ c = 2 := by
    interval_cases c
    · interval_cases a; interval_cases l <;> omega
    · interval_cases a
      · exact absurd (remark_3_2 hN).2 (by decide)
      · interval_cases l <;> omega
    · interval_cases a
      · have hl2 : l = 2 := (remark_3_1 hN).1; subst hl2
        have hn20 : n = 20 := by omega
        subst hn20; norm_num at hdvd6
      · interval_cases l <;> omega
      · interval_cases l <;> omega
    · interval_cases a
      · have hrem := remark_3_1 hN; omega
      all_goals (interval_cases l <;> omega)
    · interval_cases a
      · have hrem := remark_3_1 hN; omega
      all_goals (interval_cases l <;> omega)
    · interval_cases a
      · have hrem := remark_3_1 hN; omega
      all_goals (interval_cases l; omega)
  rcases hpar with ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨_, hSRG, hiso⟩ := iso_completeEquipartiteGraph_of_isEdgeRegularWith
    (r := 2) (t := 7) hN.isEdgeRegularWith (by decide) (by decide)
  obtain ⟨hSRG_k, hN_k, _⟩ :=
    completeEquipartiteGraph_neumaier_witness (r := 2) (t := 7) (by decide) (by decide)
  let φ := completeEquipartiteTwoIsoZModEvenCayley (k := 7) (by decide)
  exact ⟨rfl, rfl, rfl, rfl, hSRG, hiso, (iso_isNeumaierWith_iff φ).mp hN_k,
    φ.isSRGWith_iff.mp hSRG_k⟩

end ValencySeven

end Papers.arxiv_2308_11572
