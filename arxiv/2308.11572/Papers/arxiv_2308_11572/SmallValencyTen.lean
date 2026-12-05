module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mojtaba Jazaeri, "Neumaier Cayley graphs",
   arXiv:2308.11572v1, https://arxiv.org/abs/2308.11572. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import Mathlib.GroupTheory.SemidirectProduct
public import Papers.arxiv_2308_11572.Circulant
public import Papers.arxiv_2308_11572.DiameterTwo
public import Papers.arxiv_2308_11572.SchurRing
public import Papers.arxiv_2308_11572.SmallValencyElimFifteen

/-!
# Neumaier Cayley Graphs of Valency 10 (`arXiv:2308.11572v1`)

Classification of feasible parameters, unique graph characterizations, Lemma 4.8 non-existence of
`(35, 10, 3; 1, 5)` Neumaier Cayley graphs, triangular graph `T(7)` and non-abelian `Z_7 ⋊ Z_3`
realization, Clebsch complement `(16, 10, 6)` non-Neumaier SRG witness, and `(27, 10, 1; 1, 3)`
SRG characterization with `Heis_3` and `Z_9 ⋊ Z_3` Cayley witnesses for Section 4.3 (`k = 10`) of
Mojtaba Jazaeri, "Neumaier Cayley graphs" (`arXiv:2308.11572v1`), proved under standard Lean axioms.

## Main declarations

- **Feasible parameters**: `Papers.«arxiv-2308.11572».valency_ten_feasible`.
- **Equipartite & lattice graphs**:
  `Papers.«arxiv-2308.11572».iso_completeEquipartite_twenty_ten_zero`,
  `Papers.«arxiv-2308.11572».iso_completeEquipartite_fifteen_ten_five`,
  `Papers.«arxiv-2308.11572».iso_completeEquipartite_twelve_ten_eight`,
  `Papers.«arxiv-2308.11572».iso_squareGrid_thirtysix_ten_four`,
  `Papers.«arxiv-2308.11572».witness_valency_ten_equipartite_and_lattice`.
- **Lemma 4.8 (`(35, 10, 3; 1, 5)`)**: `Papers.«arxiv-2308.11572».lemma_4_8_thirtyfive_ten_three`.
- **Triangular graph `T(7)`**: `Papers.«arxiv-2308.11572».T7Group`, `Papers.«arxiv-2308.11572».t7S`,
  `Papers.«arxiv-2308.11572».t7CayleyIsoJohnson`,
  `Papers.«arxiv-2308.11572».witness_t7_semidirect_cayley`,
  `Papers.«arxiv-2308.11572».witness_johnson_fin7`.
- **Clebsch complement**: `Papers.«arxiv-2308.11572».clebschComplSet`,
  `Papers.«arxiv-2308.11572».clebschComplGraph`,
  `Papers.«arxiv-2308.11572».witness_clebsch_compl_srg_not_neumaier`.
- **Parameters `(27, 10, 1; 1, 3)`**: `Papers.«arxiv-2308.11572».isSRGWith_twentyseven_ten_one`,
  `Papers.«arxiv-2308.11572».Heis3`, `Papers.«arxiv-2308.11572».heis3S`,
  `Papers.«arxiv-2308.11572».witness_heis3_twentyseven_ten_one`,
  `Papers.«arxiv-2308.11572».Z9SemidirectZ3`, `Papers.«arxiv-2308.11572».z9SemidirectZ3S`,
  `Papers.«arxiv-2308.11572».witness_zmod9_semidirect_twentyseven_ten_one`.

## Source correspondence & errata (`arXiv:2308.11572v1`, Section 4.3, lines 349–377)

- Feasibility (`valency_ten_feasible`, lines 349–351, 370, 374–377); equipartite & lattice cases
  (`iso_completeEquipartite_*`, `iso_squareGrid_thirtysix_ten_four`,
  `witness_valency_ten_equipartite_and_lattice`); Lemma at lines 352–369
  (`lemma_4_8_thirtyfive_ten_three`); `T(7)` & `Z_7 ⋊ Z_3` at lines 370–373 (`t7CayleyIsoJohnson`,
  `witness_t7_semidirect_cayley`, `witness_johnson_fin7`); Clebsch complement at line 374
  (`witness_clebsch_compl_srg_not_neumaier`); `(27, 10, 1; 1, 3)` at line 349
  (`isSRGWith_twentyseven_ten_one`, `witness_heis3_twentyseven_ten_one`,
  `witness_zmod9_semidirect_twentyseven_ten_one`).
- **Errata**: (1) Line 349: `K_{10,10}` has `n = 20`, not `18`; `(15, 10, 5; 1, 3)` swaps `(a, c)`
  vs. `(15, 10, 5; 2, 3)`. (2) Line 349: `(27, 10, 1; 1, 3)` is NOT impossible by Eq. (1) — it
  satisfies Eqs. (1)–(2), forces SRG `(27, 10, 1, 5)`, and is realized over `Heis_3` and
  `Z_9 ⋊ Z_3`. (3) Line 351: `(15, 10, 6; 3, 5)` satisfies Theorem 3.3 (`70 ≤ 75`) and is ruled
  out by `not_isNeumaierWith_fifteen_ten_six`. (4) Line 370: `(21, 10, 5, 4; 6, 2)` swaps `(a, c)`
  vs. `(21, 10, 5, 4; 2, 6)`. (5) Lines 375–377: `(14, 10, 7; 4, 7)` satisfies Eq. (2) and fails
  `6 ∣ n * k * l`; omitted `a` divisors at `c = 8, 9` fail Eq. (1).
-/

@[expose] public section

namespace Papers.arxiv_2308_11572

open SimpleGraph

/-! ### 1. Feasible Parameter Tuples for Valency 10 -/

section ValencyTenFeasible

/-- Any Neumaier graph of valency `k = 10` has `(n, l, a, c)` in `{(20, 0, 1, 2), (27, 1, 1, 3),
(15, 5, 2, 3), (35, 3, 1, 5), (36, 4, 1, 6), (21, 5, 2, 6), (12, 8, 5, 6)}`. -/
theorem valency_ten_feasible {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n l a c : ℕ}
    (hN : IsNeumaierWith G n 10 l a c) :
    (n = 20 ∧ l = 0 ∧ a = 1 ∧ c = 2) ∨ (n = 27 ∧ l = 1 ∧ a = 1 ∧ c = 3) ∨
    (n = 15 ∧ l = 5 ∧ a = 2 ∧ c = 3) ∨ (n = 35 ∧ l = 3 ∧ a = 1 ∧ c = 5) ∨
    (n = 36 ∧ l = 4 ∧ a = 1 ∧ c = 6) ∨ (n = 21 ∧ l = 5 ∧ a = 2 ∧ c = 6) ∨
    (n = 12 ∧ l = 8 ∧ a = 5 ∧ c = 6) := by
  have hc2 := hN.two_le_c; have hck := hN.c_le_k; have ha1 := hN.a_pos; have hac := hN.a_lt_c
  have hl1 := hN.sub_two_le_l; have hl2 := hN.l_add_one_lt_k; have hcnt := hN.counting
  have heq1 := eq_3_1 hN; have hn11 := hN.k_add_one_lt_n
  interval_cases c
  · have ha : a = 1 := by omega
    subst ha
    simp only [Nat.reduceAdd, Nat.reduceSub] at heq1 hcnt hn11 hl1
    exact Or.inl ⟨by omega, by omega, rfl, rfl⟩
  · interval_cases a <;> simp only [Nat.reduceAdd, Nat.reduceSub] at heq1 hcnt hn11 hl1
    · exact Or.inr (Or.inl ⟨by omega, by omega, rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, rfl, rfl⟩))
  · exfalso
    interval_cases a <;> simp only [Nat.reduceAdd, Nat.reduceSub] at heq1 hcnt hn11 hl1
    · have h6 := six_dvd_mul_of_isEdgeRegularWith hN.isEdgeRegularWith
      have hn : n = 32 := by omega
      have hl : l = 2 := by omega
      subst hn hl; revert h6; decide
    · omega
    · have h6 := six_dvd_mul_of_isEdgeRegularWith hN.isEdgeRegularWith
      have hn : n = 14 := by omega
      have hl : l = 7 := by omega
      subst hn hl; revert h6; decide
  · interval_cases a <;> simp only [Nat.reduceAdd, Nat.reduceSub] at heq1 hcnt hn11 hl1
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, rfl, rfl⟩)))
    · exfalso; omega
    · exfalso
      have hn : n = 15 := by omega
      have hl : l = 6 := by omega
      subst hn hl; exact not_isNeumaierWith_fifteen_ten_six hN
    · exfalso; omega
  · interval_cases a <;> simp only [Nat.reduceAdd, Nat.reduceSub] at heq1 hcnt hn11 hl1
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, rfl, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, rfl, rfl⟩)))))
    · exfalso
      have hn : n = 16 := by omega
      have hl : l = 6 := by omega
      subst hn hl; exact not_isNeumaierWith_sixteen_ten_six hN
    · exfalso; omega
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, rfl, rfl⟩)))))
  all_goals
    exfalso
    have h6 := six_dvd_mul_of_isEdgeRegularWith hN.isEdgeRegularWith
    interval_cases a <;> simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, one_mul, mul_one]
      at heq1 hcnt hn11 hl1
    all_goals first
      | exact absurd (remark_3_1 hN).2 (by decide)
      | omega
      | (have hn : n = 14 := (by omega)
         have hl : l = 7 := (by omega)
         subst hn hl; revert h6; decide)

end ValencyTenFeasible

/-! ### 2. Complete Equipartite and Lattice Cases -/

/-- Every `(20, 10, 0; 1, 2)`-Neumaier graph is SRG `(20, 10, 0, 10)` and `≃g K_{10, 10}`. -/
theorem iso_completeEquipartite_twenty_ten_zero {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hN : IsNeumaierWith G 20 10 0 1 2) :
    G.IsCompleteMultipartite ∧ G.IsSRGWith 20 10 0 10 ∧
      Nonempty (G ≃g completeEquipartiteGraph 2 10) :=
  iso_completeEquipartiteGraph_of_isEdgeRegularWith (r := 2) (t := 10) hN.isEdgeRegularWith
    (by decide) (by decide)

/-- Every `(15, 10, 5; 2, 3)`-Neumaier graph is SRG `(15, 10, 5, 10)` and `≃g K_{5, 5, 5}`. -/
theorem iso_completeEquipartite_fifteen_ten_five {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hN : IsNeumaierWith G 15 10 5 2 3) :
    G.IsCompleteMultipartite ∧ G.IsSRGWith 15 10 5 10 ∧
      Nonempty (G ≃g completeEquipartiteGraph 3 5) :=
  iso_completeEquipartiteGraph_of_isEdgeRegularWith (r := 3) (t := 5) hN.isEdgeRegularWith
    (by decide) (by decide)

/-- Every `(12, 10, 8; 5, 6)`-Neumaier graph is SRG `(12, 10, 8, 10)` and `≃g K_{2,2,2,2,2,2}`. -/
theorem iso_completeEquipartite_twelve_ten_eight {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hN : IsNeumaierWith G 12 10 8 5 6) :
    G.IsCompleteMultipartite ∧ G.IsSRGWith 12 10 8 10 ∧
      Nonempty (G ≃g completeEquipartiteGraph 6 2) :=
  iso_completeEquipartiteGraph_of_isEdgeRegularWith (r := 6) (t := 2) hN.isEdgeRegularWith
    (by decide) (by decide)

/-- Every `(36, 10, 4; 1, 6)`-Neumaier graph is `≃g L_2(6)` and SRG `(36, 10, 4, 2)`. -/
theorem iso_squareGrid_thirtysix_ten_four {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hN : IsNeumaierWith G 36 10 4 1 6) :
    Nonempty (G ≃g squareGridGraph (Fin 6)) ∧ G.IsSRGWith 36 10 4 2 :=
  iso_squareGridGraph_of_isNeumaierWith (m := 6) (by decide) hN

/-- Explicit realizations of `K_{10, 10}`, `K_{5, 5, 5}`, `K_{2, 2, 2, 2, 2, 2}`, and `L_2(6)`. -/
theorem witness_valency_ten_equipartite_and_lattice :
    IsNeumaierWith (completeEquipartiteGraph 2 10) 20 10 0 1 2 ∧
    IsNeumaierWith (completeEquipartiteGraph 3 5) 15 10 5 2 3 ∧
    IsNeumaierWith (completeEquipartiteGraph 6 2) 12 10 8 5 6 ∧
    IsNeumaierWith (squareGridGraph (Fin 6)) 36 10 4 1 6 :=
  ⟨(example_4_6_completeEquipartite (n := 2) (m := 10) (by decide) (by decide)).2.1,
   (example_4_6_completeEquipartite (n := 3) (m := 5) (by decide) (by decide)).2.1,
   (example_4_6_completeEquipartite (n := 6) (m := 2) (by decide) (by decide)).2.1,
   (example_4_6_lattice (n := 6) (by decide)).2.1⟩

/-! ### 3. Lemma 4.8: Non-Existence of `(35, 10, 3; 1, 5)` Neumaier Cayley Graphs -/

section Lemma48

private noncomputable def cyclicMulEquivZMod35 {G : Type*} [Group G] [Fintype G]
    (hcard : Fintype.card G = 35) : Multiplicative (ZMod 35) ≃* G := by
  have hcyc : ∃ g : G, ∀ x : G, x ∈ Subgroup.zpowers g :=
    (isCyclic_of_card_eq_thirtyfive hcard).exists_generator
  let g₀ : G := Classical.choose hcyc
  have hg₀ : ∀ x : G, x ∈ Subgroup.zpowers g₀ := Classical.choose_spec hcyc
  have hord : orderOf g₀ = 35 :=
    (orderOf_eq_card_of_forall_mem_zpowers hg₀).trans (Nat.card_eq_fintype_card.trans hcard)
  have hg35 : g₀ ^ 35 = 1 := hord ▸ pow_orderOf_eq_one g₀
  have hmod : ∀ n : ℕ, g₀ ^ n = g₀ ^ (n % 35) := fun n ↦ by
    conv_lhs => rw [← Nat.div_add_mod n 35, pow_add, pow_mul, hg35, one_pow, one_mul]
  let φ : Multiplicative (ZMod 35) →* G :=
    { toFun := fun x ↦ g₀ ^ (Multiplicative.toAdd x).val
      map_one' := by simp
      map_mul' := fun x y ↦ by
        change g₀ ^ (Multiplicative.toAdd x + Multiplicative.toAdd y).val = _
        rw [ZMod.val_add, ← hmod, pow_add] }
  have hinj : Function.Injective φ := fun x y hxy ↦ by
    have hpow : ∀ a b : ZMod 35, a.val ≤ b.val → g₀ ^ a.val = g₀ ^ b.val → a = b :=
      fun a b hle heq ↦ by
        have h1 : g₀ ^ (b.val - a.val) = 1 := mul_right_cancel (b := g₀ ^ a.val) (by
          rw [← pow_add, Nat.sub_add_cancel hle, one_mul, heq])
        have hdvd : 35 ∣ b.val - a.val := by
          conv_lhs => rw [← hord]
          exact orderOf_dvd_iff_pow_eq_one.mpr h1
        have hlt : b.val - a.val < 35 := Nat.sub_lt_of_lt (ZMod.val_lt b)
        exact ZMod.val_injective 35 (by omega)
    rcases le_total (Multiplicative.toAdd x).val (Multiplicative.toAdd y).val with hle | hle
    · exact Multiplicative.toAdd.injective (hpow _ _ hle hxy)
    · exact Multiplicative.toAdd.injective (hpow _ _ hle hxy.symm).symm
  exact MulEquiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).mpr
    ⟨hinj, by rw [Fintype.card_multiplicative, ZMod.card, hcard]⟩)

private lemma zmod35_five_mul_eq_zero_iff (x : ZMod 35) :
    (5 : ZMod 35) * x = 0 ↔ x ∈ ({0, 7, 14, 21, 28} : Finset (ZMod 35)) := by revert x; decide

private def zmod35Rep15 : List (ZMod 35) := [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 17]

private lemma zmod35_rep15_pair (u : ZMod 35) (h5 : (5 : ZMod 35) * u ≠ 0) :
    ∃ r ∈ zmod35Rep15, u = r ∨ u = -r := by revert u; decide

private lemma zmod35_unit_mul_inv (x : ZMod 35) (h5 : (5 : ZMod 35) * x ≠ 0)
    (h7 : (7 : ZMod 35) * x ≠ 0) : ∃ y : ZMod 35, x * y = 1 := by revert x; decide

private def zmod35ValidPair (a b : ZMod 35) : Bool :=
  let L : List (ZMod 35) := [1, -1, a, -a, b, -b]
  L.Nodup && L.all fun x ↦ decide ((L.filter fun y ↦ decide (x - y ∈ L)).length = 3)

private lemma zmod35_validPair_false :
    ∀ a ∈ zmod35Rep15, ∀ b ∈ zmod35Rep15, zmod35ValidPair a b = false := by decide

private lemma zmod35_six_pairs_no_three_neighbors (A : Finset (ZMod 35)) (hA_card : A.card = 6)
    (hA_neg : ∀ x ∈ A, -x ∈ A) (hA_n5 : ∀ x ∈ A, (5 : ZMod 35) * x ≠ 0)
    (hA_deg : ∀ x ∈ A, (A.filter fun y ↦ x - y ∈ A).card = 3) : False := by
  by_cases hex_u : ∃ u ∈ A, (7 : ZMod 35) * u ≠ 0
  · obtain ⟨u₀, hu₀A, hu₀7⟩ := hex_u
    obtain ⟨v₀, hv₀⟩ := zmod35_unit_mul_inv u₀ (hA_n5 u₀ hu₀A) hu₀7
    have hv₀_inj : Function.Injective (fun x : ZMod 35 ↦ x * v₀) := fun a b hab ↦ by
      dsimp only at hab
      calc a = (a * v₀) * u₀ := by rw [mul_assoc, mul_comm v₀ u₀, hv₀, mul_one]
        _ = (b * v₀) * u₀ := by rw [hab]
        _ = b := by rw [mul_assoc, mul_comm v₀ u₀, hv₀, mul_one]
    let A' : Finset (ZMod 35) := A.image (· * v₀)
    have h1A' : (1 : ZMod 35) ∈ A' := Finset.mem_image.mpr ⟨u₀, hu₀A, hv₀⟩
    have hA'_card : A'.card = 6 := (Finset.card_image_of_injective A hv₀_inj).trans hA_card
    have hA'_neg : ∀ x ∈ A', -x ∈ A' := fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
      exact Finset.mem_image.mpr ⟨-a, hA_neg a ha, by ring⟩
    have hA'_n5 : ∀ x ∈ A', (5 : ZMod 35) * x ≠ 0 := fun x hx h5 ↦ by
      rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
      refine hA_n5 a ha ?_
      calc (5 : ZMod 35) * a = ((5 : ZMod 35) * (a * v₀)) * u₀ := by
            rw [mul_assoc (5 : ZMod 35), mul_assoc a v₀ u₀, mul_comm v₀ u₀, hv₀, mul_one]
        _ = 0 := by rw [h5, zero_mul]
    have hA'_deg : ∀ x ∈ A', (A'.filter fun y ↦ x - y ∈ A').card = 3 := fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
      rw [← hA_deg a ha]; symm
      refine Finset.card_bij (fun y _ ↦ y * v₀)
        (fun y hy ↦ by
          rw [Finset.mem_filter] at hy
          exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨y, hy.1, rfl⟩,
            Finset.mem_image.mpr ⟨a - y, hy.2, sub_mul a y v₀⟩⟩)
        (fun _ _ _ _ h ↦ hv₀_inj h)
        (fun y hy ↦ by
          rw [Finset.mem_filter] at hy
          rcases Finset.mem_image.mp hy.1 with ⟨b, hb, rfl⟩
          rcases Finset.mem_image.mp hy.2 with ⟨d, hd, hdeq⟩
          refine ⟨b, Finset.mem_filter.mpr ⟨hb, ?_⟩, rfl⟩
          exact (hv₀_inj (hdeq.trans (sub_mul a b v₀).symm)) ▸ hd)
    have hne_neg : ∀ x ∈ A', -x ≠ x := fun x hx hneg ↦ by
      have h2 : (2 : ZMod 35) * x = 0 := by
        have hxx : x + x = 0 := by nth_rw 1 [← hneg]; exact neg_add_cancel x
        calc (2 : ZMod 35) * x = x + x := two_mul x
          _ = 0 := hxx
      have h350 : (35 : ZMod 35) = 0 := by decide
      have h35 : (35 : ZMod 35) * x = 0 := by rw [h350, zero_mul]
      have hx0 : x = 0 := by
        calc x = (18 : ZMod 35) * ((2 : ZMod 35) * x) - (35 : ZMod 35) * x := by ring
          _ = 0 := by rw [h2, h35]; ring
      exact hA'_n5 x hx (by rw [hx0, mul_zero])
    let B := (A'.erase 1).erase (-1)
    have hB : B.card = 4 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne_neg 1 h1A', hA'_neg 1 h1A'⟩),
        Finset.card_erase_of_mem h1A', hA'_card]
    obtain ⟨y₀, hy₀B⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
    have hy₀_ne_neg1 : y₀ ≠ -1 := (Finset.mem_erase.mp hy₀B).1
    have hy₀_ne_1 : y₀ ≠ 1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hy₀B).2).1
    have hy₀A : y₀ ∈ A' := (Finset.mem_erase.mp (Finset.mem_erase.mp hy₀B).2).2
    have hny₀B : -y₀ ∈ B := Finset.mem_erase.mpr ⟨fun h ↦ hy₀_ne_1 (neg_injective h),
      Finset.mem_erase.mpr ⟨fun h ↦ hy₀_ne_neg1 (neg_eq_iff_eq_neg.mp h), hA'_neg y₀ hy₀A⟩⟩
    let D := (B.erase y₀).erase (-y₀)
    have hD : D.card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne_neg y₀ hy₀A, hny₀B⟩),
        Finset.card_erase_of_mem hy₀B, hB]
    obtain ⟨z₀, hz₀D⟩ := Finset.card_pos.mp (by omega : 0 < D.card)
    have hz₀_ne_ny₀ : z₀ ≠ -y₀ := (Finset.mem_erase.mp hz₀D).1
    have hz₀_ne_y₀ : z₀ ≠ y₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hz₀D).2).1
    have hz₀B := (Finset.mem_erase.mp (Finset.mem_erase.mp hz₀D).2).2
    have hz₀_ne_neg1 : z₀ ≠ -1 := (Finset.mem_erase.mp hz₀B).1
    have hz₀_ne_1 : z₀ ≠ 1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hz₀B).2).1
    have hz₀A := (Finset.mem_erase.mp (Finset.mem_erase.mp hz₀B).2).2
    obtain ⟨b, hb15, hb_or⟩ := zmod35_rep15_pair y₀ (hA'_n5 y₀ hy₀A)
    obtain ⟨c, hc15, hc_or⟩ := zmod35_rep15_pair z₀ (hA'_n5 z₀ hz₀A)
    let L : List (ZMod 35) := [1, -1, b, -b, c, -c]
    have hL_sub : ∀ u ∈ L, u ∈ A' := fun u hu ↦ by
      simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
      · exact h1A'
      · exact hA'_neg 1 h1A'
      · rcases hb_or with hb_eq | hb_eq
        · exact hb_eq ▸ hy₀A
        · have hnb := hA'_neg y₀ hy₀A; rw [hb_eq, neg_neg] at hnb; exact hnb
      · rcases hb_or with hb_eq | hb_eq
        · have hny := hA'_neg y₀ hy₀A; rw [hb_eq] at hny; exact hny
        · exact hb_eq.symm ▸ hy₀A
      · rcases hc_or with hc_eq | hc_eq
        · exact hc_eq ▸ hz₀A
        · have hnc := hA'_neg z₀ hz₀A; rw [hc_eq, neg_neg] at hnc; exact hnc
      · rcases hc_or with hc_eq | hc_eq
        · have hnz := hA'_neg z₀ hz₀A; rw [hc_eq] at hnz; exact hnz
        · exact hc_eq.symm ▸ hz₀A
    have hL_nodup : L.Nodup := by
      have hb_in : b = y₀ ∨ b = -y₀ := by rcases hb_or with rfl | rfl <;> simp
      have hnb_in : -b = y₀ ∨ -b = -y₀ := by rcases hb_or with rfl | rfl <;> simp
      have hc_in : c = z₀ ∨ c = -z₀ := by rcases hc_or with rfl | rfl <;> simp
      have hnc_in : -c = z₀ ∨ -c = -z₀ := by rcases hc_or with rfl | rfl <;> simp
      have h1_y : ∀ u : ZMod 35, (u = y₀ ∨ u = -y₀) → 1 ≠ u ∧ -1 ≠ u := fun u hu ↦ by
        rcases hu with rfl | rfl
        · exact ⟨hy₀_ne_1.symm, hy₀_ne_neg1.symm⟩
        · exact ⟨fun h ↦ hy₀_ne_neg1 (neg_eq_iff_eq_neg.mp h.symm),
            fun h ↦ hy₀_ne_1 (neg_injective h.symm)⟩
      have h1_z : ∀ u : ZMod 35, (u = z₀ ∨ u = -z₀) → 1 ≠ u ∧ -1 ≠ u := fun u hu ↦ by
        rcases hu with rfl | rfl
        · exact ⟨hz₀_ne_1.symm, hz₀_ne_neg1.symm⟩
        · exact ⟨fun h ↦ hz₀_ne_neg1 (neg_eq_iff_eq_neg.mp h.symm),
            fun h ↦ hz₀_ne_1 (neg_injective h.symm)⟩
      have hpm_disj : ∀ u v : ZMod 35, (u = y₀ ∨ u = -y₀) → (v = z₀ ∨ v = -z₀) → u ≠ v :=
        fun u v hu hv heq ↦ by
          rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
          · exact hz₀_ne_y₀ heq.symm
          · exact hz₀_ne_ny₀ (neg_eq_iff_eq_neg.mp heq.symm)
          · exact hz₀_ne_ny₀ heq.symm
          · exact hz₀_ne_y₀ (neg_injective heq).symm
      simp only [L, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true]
      exact ⟨⟨(hne_neg 1 h1A').symm, (h1_y b hb_in).1, (h1_y (-b) hnb_in).1,
          (h1_z c hc_in).1, (h1_z (-c) hnc_in).1⟩,
        ⟨(h1_y b hb_in).2, (h1_y (-b) hnb_in).2, (h1_z c hc_in).2, (h1_z (-c) hnc_in).2⟩,
        ⟨(hne_neg b (hL_sub b (by simp [L]))).symm,
          hpm_disj b c hb_in hc_in, hpm_disj b (-c) hb_in hnc_in⟩,
        ⟨hpm_disj (-b) c hnb_in hc_in, hpm_disj (-b) (-c) hnb_in hnc_in⟩,
        ⟨(hne_neg c (hL_sub c (by simp [L]))).symm, not_false⟩⟩
    have hL_eq : L.toFinset = A' := Finset.eq_of_subset_of_card_le
      (fun u hu ↦ hL_sub u (List.mem_toFinset.mp hu))
      (by rw [List.toFinset_card_of_nodup hL_nodup, hA'_card]; rfl)
    have hval : zmod35ValidPair b c = true := by
      simp only [zmod35ValidPair, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
      refine ⟨hL_nodup, fun x hx ↦ ?_⟩
      rw [← hA'_deg x (hL_sub x hx), ← hL_eq]
      have hfilt : (L.filter fun y ↦ decide (x - y ∈ L)).toFinset =
          L.toFinset.filter fun y ↦ x - y ∈ L.toFinset := by ext y; simp
      rw [← hfilt, List.toFinset_card_of_nodup (hL_nodup.filter _)]
    have hfalse := zmod35_validPair_false b hb15 c hc15
    rw [hval] at hfalse; exact Bool.false_ne_true hfalse.symm
  · push Not at hex_u
    have h57 : ∀ u : ZMod 35, (7 : ZMod 35) * u = 0 → (5 : ZMod 35) * u ≠ 0 →
        u ∈ ({5, 10, 15, 20, 25, 30} : Finset (ZMod 35)) := by decide
    have hA5 : A = {5, 10, 15, 20, 25, 30} := Finset.eq_of_subset_of_card_le
      (fun u hu ↦ h57 u (hex_u u hu) (hA_n5 u hu)) (by rw [hA_card]; decide)
    have hd5 := hA_deg 5 (hA5 ▸ by decide)
    rw [hA5] at hd5; revert hd5; decide

/-- There is no Neumaier Cayley graph with parameters `(35, 10, 3; 1, 5)`. -/
theorem lemma_4_8_thirtyfive_ten_three {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {S : Set G} [DecidableRel (rightCayley S).Adj] :
    ¬ IsNeumaierWith (rightCayley S) 35 10 3 1 5 := by
  classical intro hN
  let M35 := Multiplicative (ZMod 35)
  let e : M35 ≃* G := cyclicMulEquivZMod35 hN.card_eq
  let S' : Finset M35 := Finset.univ.filter fun x ↦ (rightCayley S).Adj 1 (e x)
  let G35 := rightCayley (S' : Set M35)
  have h1S' : (1 : M35) ∉ S' := by simp [S']
  have hS'_inv : ∀ x ∈ S', x⁻¹ ∈ S' := fun x hx ↦ by
    simp only [S', Finset.mem_filter, Finset.mem_univ, true_and, map_inv] at hx ⊢
    let φ := rightCayleyMulRightIso S (e x)⁻¹
    simpa [φ] using φ.map_adj_iff.mpr hx.symm
  let iso : G35 ≃g rightCayley S :=
    { toEquiv := e.toEquiv
      map_rel_iff' := fun {u v} ↦ by
        dsimp only [G35]
        rw [rightCayley_adj_iff_mem h1S' hS'_inv]
        change (rightCayley S).Adj (e u) (e v) ↔ u * v⁻¹ ∈ (S' : Set _)
        have hmemS' : u * v⁻¹ ∈ (S' : Set _) ↔ (rightCayley S).Adj 1 (e u * (e v)⁻¹) := by
          simp [S', map_mul, map_inv]
        let φ := rightCayleyMulRightIso S (e v)⁻¹
        have hiff : (rightCayley S).Adj (φ (e u)) (φ (e v)) ↔
            (rightCayley S).Adj (e u) (e v) := φ.map_adj_iff
        rw [hmemS', ← hiff]; simp [φ, SimpleGraph.adj_comm] }
  have hN' : IsNeumaierWith G35 35 10 3 1 5 := (iso_isNeumaierWith_iff iso).mpr hN
  obtain ⟨C₀, hC₀⟩ := hN'.exists_regularClique
  obtain ⟨C, hC, h1C⟩ := exists_regularClique_one_mem hC₀
  obtain ⟨hSC_reg, _, _⟩ := cayley_remark_3_1 hN' h1S' hS'_inv hC h1C
  have hC_diff : ∀ x ∈ C, ∀ y ∈ C, y ≠ 1 → y * x⁻¹ ∈ C := fun x hx y hy hy1 ↦ by
    by_cases hx1 : x = 1; · subst hx1; simpa using hy
    by_cases hyx : y = x; · subst hyx; simpa using h1C
    have hxS : x ∈ S' := erase_one_subset_connection h1S' hS'_inv hC h1C
      (Finset.mem_erase.mpr ⟨hx1, hx⟩)
    have hyxS : y * x⁻¹ ∈ S' :=
      (rightCayley_adj_iff_mem h1S' hS'_inv y x).mp (hC.isClique hy hx hyx)
    by_contra hnotC
    have hsub : ({1, y} : Finset M35) ⊆ G35.neighborFinset (y * x⁻¹) ∩ C := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with h1 | hyu
      · rw [h1]; exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G35 (y * x⁻¹) 1).mpr
          ((rightCayley_adj_iff_mem h1S' hS'_inv (y * x⁻¹) 1).mpr (by simpa using hyxS)), h1C⟩
      · rw [hyu]; exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G35 (y * x⁻¹) y).mpr
          ((rightCayley_adj_iff_mem h1S' hS'_inv (y * x⁻¹) y).mpr (by
            have hcomm : (y * x⁻¹) * y⁻¹ = x⁻¹ := by
              rw [mul_comm y x⁻¹, mul_assoc, mul_inv_cancel, mul_one]
            rw [hcomm]; exact hS'_inv x hxS)), hy⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_pair hy1.symm, hC.card_neighborFinset_inter_eq hnotC] at hle; omega
  have hC_inv : ∀ x ∈ C, x⁻¹ ∈ C := fun x hx ↦ by
    by_cases hx1 : x = 1; · subst hx1; simpa using h1C
    have hcard3 : ((C.erase 1).erase x).card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hx1, hx⟩),
        Finset.card_erase_of_mem h1C, hC.card_eq]
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < ((C.erase 1).erase x).card)
    have hzx : z ≠ x := (Finset.mem_erase.mp hz).1
    have hz1 : z ≠ 1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
    have hzC : z ∈ C := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2
    have hres := hC_diff z hzC (z * x⁻¹) (hC_diff x hx z hzC hz1) (mul_inv_eq_one.not.mpr hzx)
    have heq : (z * x⁻¹) * z⁻¹ = x⁻¹ := by rw [mul_comm z x⁻¹, mul_assoc, mul_inv_cancel, mul_one]
    rwa [heq] at hres
  have hC_subgrp : ∀ x ∈ C, ∀ y ∈ C, y * x⁻¹ ∈ C := fun x hx y hy ↦ by
    by_cases hy1 : y = 1; · subst hy1; simpa using hC_inv x hx
    exact hC_diff x hx y hy hy1
  let H : Subgroup M35 :=
    { carrier := (C : Set M35), one_mem' := h1C, inv_mem' := fun {a} ha ↦ hC_inv a ha
      mul_mem' := fun {a b} ha hb ↦ by have hb' := hC_inv b hb; simpa using hC_subgrp b⁻¹ hb' a ha }
  have hH_card : Nat.card ↥H = 5 :=
    (Nat.card_coe_set_eq (H : Set M35)).trans ((Set.ncard_coe_finset C).trans hC.card_eq)
  have hC_eq : C = ({0, 7, 14, 21, 28} : Finset (ZMod 35)).map
      Multiplicative.ofAdd.toEmbedding := by
    refine Finset.eq_of_subset_of_card_le (fun g hg ↦ ?_)
      (by rw [Finset.card_map, hC.card_eq]; decide)
    have hpow : g ^ 5 = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp (hH_card ▸ Subgroup.orderOf_dvd_natCard H hg)
    have h5 : (5 : ZMod 35) * Multiplicative.toAdd g = 0 := by
      have hadd : Multiplicative.toAdd (g ^ 5) = 0 := congrArg Multiplicative.toAdd hpow
      rw [toAdd_pow, nsmul_eq_mul] at hadd; exact_mod_cast hadd
    exact Finset.mem_map.mpr ⟨Multiplicative.toAdd g, (zmod35_five_mul_eq_zero_iff _).mp h5, rfl⟩
  let A : Finset (ZMod 35) := (S' \ C).image Multiplicative.toAdd
  have hA_card : A.card = 6 := by
    rw [Finset.card_image_of_injective _ Multiplicative.toAdd.injective,
      card_sdiff_clique_eq hN' h1S' hS'_inv hC h1C]
  have hA_neg : ∀ x ∈ A, -x ∈ A := fun x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨g, hg, rfl⟩; rw [Finset.mem_sdiff] at hg
    exact Finset.mem_image.mpr ⟨g⁻¹, Finset.mem_sdiff.mpr ⟨hS'_inv g hg.1, fun hinvC ↦
      hg.2 (by simpa using hC_inv g⁻¹ hinvC)⟩, by simp⟩
  have hA_n5 : ∀ x ∈ A, (5 : ZMod 35) * x ≠ 0 := fun x hx h5 ↦ by
    rcases Finset.mem_image.mp hx with ⟨g, hg, rfl⟩
    exact (Finset.mem_sdiff.mp hg).2
      (hC_eq ▸ Finset.mem_map.mpr ⟨_, (zmod35_five_mul_eq_zero_iff _).mp h5, rfl⟩)
  have hA_deg : ∀ x ∈ A, (A.filter fun y ↦ x - y ∈ A).card = 3 := fun x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨g, hg, rfl⟩
    have h3 : (G35.neighborFinset g ∩ (S' \ C)).card = 3 := by simpa [G35] using hSC_reg g hg
    rw [← h3]
    refine Finset.card_bij (fun y _ ↦ Multiplicative.ofAdd y)
      (fun y hy ↦ by
        rw [Finset.mem_filter] at hy
        rcases Finset.mem_image.mp hy.1 with ⟨k, hk, rfl⟩
        rcases Finset.mem_image.mp hy.2 with ⟨d, hd, hdeq⟩
        have hd_eq : g * k⁻¹ = d := Multiplicative.toAdd.injective
          (by simpa [sub_eq_add_neg] using hdeq.symm)
        exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G35 g k).mpr
          ((rightCayley_adj_iff_mem h1S' hS'_inv g k).mpr
            (hd_eq ▸ (Finset.mem_sdiff.mp hd).1)), hk⟩)
      (fun _ _ _ _ h ↦ Multiplicative.ofAdd.injective h)
      (fun h hh ↦ by
        rw [Finset.mem_inter, mem_neighborFinset, rightCayley_adj_iff_mem h1S' hS'_inv] at hh
        refine ⟨Multiplicative.toAdd h, Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨h, hh.2, rfl⟩,
           Finset.mem_image.mpr ⟨g * h⁻¹, Finset.mem_sdiff.mpr ⟨hh.1, fun hgC ↦ ?_⟩,
             by rw [toAdd_mul, toAdd_inv, sub_eq_add_neg]⟩⟩, rfl⟩
        have hgh1 : g * h⁻¹ ≠ 1 := mul_inv_eq_one.not.mpr fun hgh ↦ h1S' (by
          rw [hgh] at hh; simpa using hh.1)
        have hsub2 : ({1, g * h⁻¹} : Finset M35) ⊆ G35.neighborFinset g ∩ C := by
          intro u hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with h1 | hghu
          · rw [h1]; exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G35 g 1).mpr
              ((rightCayley_adj_iff_mem h1S' hS'_inv g 1).mpr
                (by simpa using (Finset.mem_sdiff.mp hg).1)), h1C⟩
          · rw [hghu]; exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G35 g (g * h⁻¹)).mpr
              ((rightCayley_adj_iff_mem h1S' hS'_inv g (g * h⁻¹)).mpr (by
                have hcomm : g * (g * h⁻¹)⁻¹ = h := by
                  rw [mul_inv_rev, inv_inv, mul_comm h g⁻¹, ← mul_assoc, mul_inv_cancel, one_mul]
                rw [hcomm]; exact (Finset.mem_sdiff.mp hh.2).1)), hgC⟩
        have hle2 := Finset.card_le_card hsub2
        rw [Finset.card_pair hgh1.symm, hC.card_neighborFinset_inter_eq (Finset.mem_sdiff.mp hg).2]
          at hle2; omega)
  exact zmod35_six_pairs_no_three_neighbors A hA_card hA_neg hA_n5 hA_deg

end Lemma48

/-! ### 4. Triangular Graph `T(7)`, Clebsch Complement, and `(27, 10, 1; 1, 3)` Witnesses -/

section ConcreteConstructions

private lemma isSRGWith_of_cayley_check {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (S : Finset G) [DecidableRel (rightCayley (S : Set G)).Adj] {n k l μ : ℕ}
    (hcard : Fintype.card G = n) (hScard : S.card = k) (h1 : (1 : G) ∉ S)
    (hS : ∀ x ∈ S, x⁻¹ ∈ S)
    (hdiff : ∀ g : G, g ≠ 1 → Finset.mulDiffCount S S g = if g ∈ S then l else μ) :
    (rightCayley (S : Set G)).IsSRGWith n k l μ :=
  isSRGWith_rightCayley_of_isRegularMulPDS
    ⟨⟨hcard, hScard, fun g hg1 ↦ ⟨fun hgS ↦ by simpa [hgS] using hdiff g hg1,
      fun hgS ↦ by simpa [hgS] using hdiff g hg1⟩⟩, h1, fun x hx ↦ hS x hx⟩

private lemma isNeumaierWith_of_cayley_srg_clique {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (S C : Finset G) [DecidableRel (rightCayley (S : Set G)).Adj] {n k l μ a c : ℕ}
    (hSRG : (rightCayley (S : Set G)).IsSRGWith n k l μ)
    (h1 : (1 : G) ∉ S) (hS : ∀ x ∈ S, x⁻¹ ∈ S)
    (hCcard : C.card = c) (ha : 0 < a) (h1C : (1 : G) ∈ C)
    (hCclq : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → x * y⁻¹ ∈ S)
    (hCnex : ∀ x : G, x ∉ C → (C.filter fun y ↦ x * y⁻¹ ∈ S).card = a)
    (hnonadj : ∃ x : G, x ≠ 1 ∧ x ∉ S) :
    IsNeumaierWith (rightCayley (S : Set G)) n k l a c := by
  let Gc := rightCayley (S : Set G)
  have htop : Gc ≠ ⊤ := fun h ↦ by
    obtain ⟨x, hx1, hxS⟩ := hnonadj
    have hadj : Gc.Adj x 1 := by rw [h]; exact (top_adj x 1).mpr hx1
    exact hxS (by simpa using (rightCayley_adj_iff_mem h1 hS x 1).mp hadj)
  refine ⟨htop, hSRG.isEdgeRegularWith (by rw [← hSRG.card]; exact Fintype.card_pos_iff.mpr ⟨1⟩),
    ⟨C, ⟨⟨fun x hx y hy hxy ↦ (rightCayley_adj_iff_mem h1 hS x y).mpr (hCclq x hx y hy hxy),
      ⟨1, h1C⟩, ha, fun x hx ↦ ?_⟩, hCcard⟩⟩⟩
  rw [← hCnex x hx]
  refine Finset.card_bij (fun y _ ↦ y) (fun y hy ↦ by
      rw [Finset.mem_inter, mem_neighborFinset, rightCayley_adj_iff_mem h1 hS] at hy
      exact Finset.mem_filter.mpr ⟨hy.2, hy.1⟩) (fun _ _ _ _ h ↦ h) (fun y hy ↦ by
      rw [Finset.mem_filter] at hy
      exact ⟨y, Finset.mem_inter.mpr ⟨(mem_neighborFinset Gc x y).mpr
        ((rightCayley_adj_iff_mem h1 hS x y).mpr hy.2), hy.1⟩, rfl⟩)

/-- Scaling automorphism action of `Multiplicative (ZMod 3)` on `Multiplicative (ZMod m)`. -/
def zmodScaleAut {m : ℕ} (k inv : ZMod m) (hk : k * inv = 1)
    (hk3 : k ^ 3 = 1) : Multiplicative (ZMod 3) →* MulAut (Multiplicative (ZMod m)) where
  toFun a :=
    { toFun := fun b ↦ Multiplicative.ofAdd
        (k ^ (Multiplicative.toAdd a).val * Multiplicative.toAdd b)
      invFun := fun b ↦ Multiplicative.ofAdd
        (inv ^ (Multiplicative.toAdd a).val * Multiplicative.toAdd b)
      left_inv := fun b ↦ by
        apply Multiplicative.toAdd.injective
        change inv ^ (Multiplicative.toAdd a).val *
          (k ^ (Multiplicative.toAdd a).val * Multiplicative.toAdd b) = _
        rw [← mul_assoc, ← mul_pow, mul_comm inv k, hk, one_pow, one_mul]
      right_inv := fun b ↦ by
        apply Multiplicative.toAdd.injective
        change k ^ (Multiplicative.toAdd a).val *
          (inv ^ (Multiplicative.toAdd a).val * Multiplicative.toAdd b) = _
        rw [← mul_assoc, ← mul_pow, hk, one_pow, one_mul]
      map_mul' := fun b₁ b₂ ↦ by apply Multiplicative.toAdd.injective; simp [mul_add] }
  map_one' := by ext b; simp
  map_mul' a₁ a₂ := by
    ext b; apply Multiplicative.toAdd.injective
    change k ^ (Multiplicative.toAdd a₁ + Multiplicative.toAdd a₂).val * Multiplicative.toAdd b =
      k ^ (Multiplicative.toAdd a₁).val *
        (k ^ (Multiplicative.toAdd a₂).val * Multiplicative.toAdd b)
    have hmod : ∀ n : ℕ, k ^ n = k ^ (n % 3) := fun n ↦ by
      conv_lhs => rw [← Nat.div_add_mod n 3, pow_add, pow_mul, hk3, one_pow, one_mul]
    rw [ZMod.val_add, ← hmod, pow_add, mul_assoc]

/-- Automorphism of `Multiplicative (ZMod 7)` sending `a = 1` to `b ↦ 4 * b`. -/
def t7Aut : Multiplicative (ZMod 3) →* MulAut (Multiplicative (ZMod 7)) :=
  zmodScaleAut 4 2 (by decide) (by decide)

/-- Non-abelian semidirect product `ZMod 7 ⋊ ZMod 3` (`⟨a, b | a^3 = b^7 = 1, a⁻¹ b a = b^2⟩`). -/
abbrev T7Group : Type := Multiplicative (ZMod 7) ⋊[t7Aut] Multiplicative (ZMod 3)
/-- Finite type instance for `T7Group`. -/
instance instFintypeT7Group : Fintype T7Group :=
  Fintype.ofEquiv _ SemidirectProduct.equivProd.symm
/-- Order-`3` generator `a` of `T7Group`. -/
def t7GenA : T7Group := SemidirectProduct.inr (Multiplicative.ofAdd 1)
/-- Order-`7` generator `b` of `T7Group`. -/
def t7GenB : T7Group := SemidirectProduct.inl (Multiplicative.ofAdd 1)
/-- Connection set of size `10` in `T7Group` realizing the triangular graph `T(7)`. -/
def t7S : Finset T7Group :=
  {t7GenA, t7GenA⁻¹, t7GenB ^ 2, (t7GenB ^ 2)⁻¹, t7GenA * t7GenB ^ 2, (t7GenB ^ 2)⁻¹ * t7GenA⁻¹,
   t7GenA * t7GenB ^ 4, (t7GenB ^ 4)⁻¹ * t7GenA⁻¹, t7GenA ^ 2 * t7GenB,
   t7GenB⁻¹ * (t7GenA ^ 2)⁻¹}
/-- Affine action of `T7Group` on `ZMod 7` given by `g • x = 4^(g.right) * x + g.left`. -/
def t7Act (g : T7Group) (x : ZMod 7) : ZMod 7 :=
  (4 : ZMod 7) ^ (Multiplicative.toAdd g.right).val * x + Multiplicative.toAdd g.left
private lemma t7Act_one (x : ZMod 7) : t7Act 1 x = x := by simp [t7Act]
private lemma t7Act_mul (g₁ g₂ : T7Group) (x : ZMod 7) :
    t7Act (g₁ * g₂) x = t7Act g₁ (t7Act g₂ x) := by
  dsimp only [t7Act, SemidirectProduct.mul_left, SemidirectProduct.mul_right, toAdd_mul, ofAdd_add]
  have h43 : (4 : ZMod 7) ^ 3 = 1 := by decide
  have hmod : ∀ n : ℕ, (4 : ZMod 7) ^ n = (4 : ZMod 7) ^ (n % 3) := fun n ↦ by
    conv_lhs => rw [← Nat.div_add_mod n 3, pow_add, pow_mul, h43, one_pow, one_mul]
  have hphi : Multiplicative.toAdd (t7Aut g₁.right g₂.left) =
      (4 : ZMod 7) ^ (Multiplicative.toAdd g₁.right).val * Multiplicative.toAdd g₂.left := rfl
  rw [ZMod.val_add, ← hmod, pow_add, hphi]; ring
/-- Image 2-subset of `Fin 7` associated to `g : T7Group` via `g⁻¹ • {0, 2}`. -/
def t7ImgFinset (g : T7Group) : Finset (Fin 7) :=
  {⟨(t7Act g⁻¹ 0).val, ZMod.val_lt _⟩, ⟨(t7Act g⁻¹ 2).val, ZMod.val_lt _⟩}
/-- Cardinality `2` of `t7ImgFinset g`. -/
theorem t7ImgFinset_card (g : T7Group) : (t7ImgFinset g).card = 2 := by revert g; decide
/-- Vertex map `T7Group → {s : Finset (Fin 7) // s.card = 2}` for `T(7)`. -/
def t7ToVertex (g : T7Group) : {s : Finset (Fin 7) // s.card = 2} :=
  ⟨t7ImgFinset g, t7ImgFinset_card g⟩

private def t7ShiftEmb (g₂ : T7Group) : Fin 7 ↪ Fin 7 where
  toFun i := ⟨(t7Act g₂⁻¹ (i.val : ZMod 7)).val, ZMod.val_lt _⟩
  inj' i j hij := by
    have h1 : t7Act g₂⁻¹ (i.val : ZMod 7) = t7Act g₂⁻¹ (j.val : ZMod 7) :=
      ZMod.val_injective 7 (Fin.ext_iff.mp hij)
    have h2 : (i.val : ZMod 7) = (j.val : ZMod 7) := by
      have := congrArg (t7Act g₂) h1
      rwa [← t7Act_mul, mul_inv_cancel, t7Act_one,
        ← t7Act_mul, mul_inv_cancel, t7Act_one] at this
    exact Fin.ext (by
      have hv := congrArg ZMod.val h2
      rwa [ZMod.val_natCast_of_lt i.isLt, ZMod.val_natCast_of_lt j.isLt] at hv)

private lemma t7ImgFinset_eq_map (g g₂ : T7Group) :
    t7ImgFinset g = (t7ImgFinset (g * g₂⁻¹)).map (t7ShiftEmb g₂) := by
  have hact : ∀ x : ZMod 7, t7Act g⁻¹ x = t7Act g₂⁻¹ (t7Act (g * g₂⁻¹)⁻¹ x) := fun x ↦ by
    rw [← t7Act_mul]; congr 1; group
  have hpt : ∀ z : ZMod 7, t7ShiftEmb g₂ ⟨(t7Act (g * g₂⁻¹)⁻¹ z).val, ZMod.val_lt _⟩ =
      ⟨(t7Act g⁻¹ z).val, ZMod.val_lt _⟩ := fun z ↦ by
    ext
    change (t7Act g₂⁻¹ (((⟨(t7Act (g * g₂⁻¹)⁻¹ z).val, ZMod.val_lt _⟩ : Fin 7).val : ZMod 7))).val =
      (t7Act g⁻¹ z).val
    rw [ZMod.natCast_zmod_val, ← hact z]
  ext k
  simp only [t7ImgFinset, Finset.mem_map, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨by rintro (rfl | rfl) <;> [exact ⟨_, Or.inl rfl, hpt 0⟩; exact ⟨_, Or.inr rfl, hpt 2⟩],
    by rintro ⟨_, rfl | rfl, rfl⟩ <;> [exact Or.inl (hpt 0); exact Or.inr (hpt 2)]⟩

/-- Graph isomorphism `rightCayley (t7S : Set T7Group) ≃g johnsonGraph (Fin 7) 2`. -/
noncomputable def t7CayleyIsoJohnson :
    rightCayley (t7S : Set T7Group) ≃g johnsonGraph (Fin 7) 2 where
  toEquiv := Equiv.ofBijective t7ToVertex
    ((Fintype.bijective_iff_injective_and_card t7ToVertex).mpr
      ⟨fun g₁ g₂ heq ↦ by
        have hval : t7ImgFinset g₁ = t7ImgFinset g₂ := congrArg Subtype.val heq
        have hmap : (t7ImgFinset (g₁ * g₂⁻¹)).map (t7ShiftEmb g₂) =
            (t7ImgFinset (g₂ * g₂⁻¹)).map (t7ShiftEmb g₂) := by
          rw [← t7ImgFinset_eq_map g₁ g₂, ← t7ImgFinset_eq_map g₂ g₂, hval]
        rw [mul_inv_cancel] at hmap
        have hshift := Finset.map_injective (t7ShiftEmb g₂) hmap
        have h1 : ∀ h : T7Group, t7ImgFinset h = t7ImgFinset 1 → h = 1 := by decide
        exact mul_inv_eq_one.mp (h1 _ hshift),
       by decide⟩)
  map_rel_iff' {g₁ g₂} := by
    rw [johnsonGraph_adj, rightCayley_adj_iff_mem (by decide) (by decide)]
    simp only [Equiv.ofBijective_apply]
    have hcard_inter : ((t7ToVertex g₁).1 ∩ (t7ToVertex g₂).1).card =
        (t7ImgFinset (g₁ * g₂⁻¹) ∩ t7ImgFinset 1).card := by
      change (t7ImgFinset g₁ ∩ t7ImgFinset g₂).card = _
      rw [t7ImgFinset_eq_map g₁ g₂, t7ImgFinset_eq_map g₂ g₂,
        show g₂ * g₂⁻¹ = 1 from mul_inv_cancel g₂, ← Finset.map_inter, Finset.card_map]
    rw [hcard_inter]
    have hkey : ∀ h : T7Group,
        (t7ImgFinset h ∩ t7ImgFinset 1).card + 1 = 2 ↔ h ∈ t7S := by decide
    exact hkey (g₁ * g₂⁻¹)

/-- `rightCayley (t7S : Set T7Group)` is SRG Neumaier `(21, 10, 5, 4; 2, 6)`. -/
theorem witness_t7_semidirect_cayley :
    IsNeumaierWith (rightCayley (t7S : Set T7Group)) 21 10 5 2 6 ∧
      (rightCayley (t7S : Set T7Group)).IsSRGWith 21 10 5 4 := by
  have hSRG : (rightCayley (t7S : Set T7Group)).IsSRGWith 21 10 5 4 :=
    isSRGWith_of_cayley_check t7S (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨isNeumaierWith_of_cayley_srg_clique t7S
    (Finset.univ.filter fun g ↦ (0 : Fin 7) ∈ t7ImgFinset g) hSRG (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    ⟨t7GenB, by decide, by decide⟩, hSRG⟩

/-- The triangular graph `T(7) = johnsonGraph (Fin 7) 2` is SRG Neumaier `(21, 10, 5, 4; 2, 6)`. -/
theorem witness_johnson_fin7 :
    IsNeumaierWith (johnsonGraph (Fin 7) 2) 21 10 5 2 6 ∧
      (johnsonGraph (Fin 7) 2).IsSRGWith 21 10 5 4 :=
  ⟨(iso_isNeumaierWith_iff t7CayleyIsoJohnson).mp witness_t7_semidirect_cayley.1,
   t7CayleyIsoJohnson.isSRGWith_iff.mp witness_t7_semidirect_cayley.2⟩

/-- Connection set of the complement of the Clebsch graph (`10` vectors of weight `1` or `2`). -/
def clebschComplSet : Finset (Multiplicative (Fin 4 → ZMod 2)) :=
  Finset.univ.filter fun x ↦
    let w := (Finset.univ.filter fun i ↦ Multiplicative.toAdd x i ≠ 0).card; w = 1 ∨ w = 2

/-- Complement of the Clebsch graph (`(16, 10, 6, 6)`-SRG). -/
abbrev clebschComplGraph : SimpleGraph (Multiplicative (Fin 4 → ZMod 2)) :=
  rightCayley (clebschComplSet : Set (Multiplicative (Fin 4 → ZMod 2)))

/-- The complement of the Clebsch graph is SRG `(16, 10, 6, 6)` and not Neumaier. -/
theorem witness_clebsch_compl_srg_not_neumaier :
    clebschComplGraph.IsSRGWith 16 10 6 6 ∧ ¬ IsNeumaier clebschComplGraph := by
  have hSRG : clebschComplGraph.IsSRGWith 16 10 6 6 :=
    isSRGWith_of_cayley_check clebschComplSet (by decide) (by decide) (by decide) (by decide)
      (by decide)
  refine ⟨hSRG, fun hN ↦ ?_⟩
  obtain ⟨a, c, hN'⟩ := isNeumaierWith_of_isNeumaier_of_isSRGWith hN hSRG
  rcases valency_ten_feasible hN' with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
    ⟨h, _⟩ <;> omega

/-- Every `(27, 10, 1; 1, 3)`-Neumaier graph is strongly regular `(27, 10, 1, 5)`. -/
theorem isSRGWith_twentyseven_ten_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hN : IsNeumaierWith G 27 10 1 1 3) :
    G.IsSRGWith 27 10 1 5 := by
  obtain ⟨C, hC⟩ := hN.exists_regularClique
  simpa using hC.isSRGWith_of_card_eq_three_of_nexus_eq_one hN.isEdgeRegularWith hN.ne_top

/-- Automorphism action of `Multiplicative (ZMod 3)` on `Multiplicative (ZMod 3 × ZMod 3)`. -/
def heis3Aut : Multiplicative (ZMod 3) →* MulAut (Multiplicative (ZMod 3 × ZMod 3)) where
  toFun x :=
    { toFun := fun p ↦ Multiplicative.ofAdd
        ((Multiplicative.toAdd p).1,
         (Multiplicative.toAdd p).2 + Multiplicative.toAdd x * (Multiplicative.toAdd p).1)
      invFun := fun p ↦ Multiplicative.ofAdd
        ((Multiplicative.toAdd p).1,
         (Multiplicative.toAdd p).2 - Multiplicative.toAdd x * (Multiplicative.toAdd p).1)
      left_inv := fun p ↦ by apply Multiplicative.toAdd.injective; ext <;> simp
      right_inv := fun p ↦ by apply Multiplicative.toAdd.injective; ext <;> simp
      map_mul' := fun p₁ p₂ ↦ by apply Multiplicative.toAdd.injective; ext <;> simp; ring }
  map_one' := by ext p <;> simp
  map_mul' x₁ x₂ := by ext p <;> simp [toAdd_mul, add_mul, add_assoc]; ring

/-- The Heisenberg group `Heis_3 = (ZMod 3 × ZMod 3) ⋊ ZMod 3` of order `27`. -/
abbrev Heis3 : Type := Multiplicative (ZMod 3 × ZMod 3) ⋊[heis3Aut] Multiplicative (ZMod 3)
/-- Finite type instance for `Heis3`. -/
instance instFintypeHeis3 : Fintype Heis3 := Fintype.ofEquiv _ SemidirectProduct.equivProd.symm
/-- Element `(y, z) ⋊ x` of `Heis3`. -/
def mkHeis3 (x y z : ZMod 3) : Heis3 := ⟨Multiplicative.ofAdd (y, z), Multiplicative.ofAdd x⟩
/-- Symmetric identity-free connection set of size `10` in `Heis3` for `(27, 10, 1, 5; 1, 3)`. -/
def heis3S : Finset Heis3 :=
  {mkHeis3 0 0 1, mkHeis3 0 0 2, mkHeis3 0 1 0, mkHeis3 0 2 0, mkHeis3 1 0 0,
   mkHeis3 1 1 2, mkHeis3 1 2 1, mkHeis3 2 0 0, mkHeis3 2 1 1, mkHeis3 2 2 2}

/-- `rightCayley (heis3S : Set Heis3)` is a `(27, 10, 1, 5; 1, 3)` SRG Neumaier graph. -/
theorem witness_heis3_twentyseven_ten_one :
    IsNeumaierWith (rightCayley (heis3S : Set Heis3)) 27 10 1 1 3 ∧
      (rightCayley (heis3S : Set Heis3)).IsSRGWith 27 10 1 5 := by
  have hSRG : (rightCayley (heis3S : Set Heis3)).IsSRGWith 27 10 1 5 :=
    isSRGWith_of_cayley_check heis3S (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨isNeumaierWith_of_cayley_srg_clique heis3S {mkHeis3 0 0 0, mkHeis3 0 0 1, mkHeis3 0 0 2}
    hSRG (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ⟨mkHeis3 0 1 1, by decide, by decide⟩, hSRG⟩

/-- Automorphism of `Multiplicative (ZMod 9)` sending `1 : ZMod 3` to multiplication by `7`. -/
def z9SemidirectZ3Aut : Multiplicative (ZMod 3) →* MulAut (Multiplicative (ZMod 9)) :=
  zmodScaleAut 7 4 (by decide) (by decide)
/-- Non-abelian semidirect product `ZMod 9 ⋊ ZMod 3` of order `27`. -/
abbrev Z9SemidirectZ3 : Type := Multiplicative (ZMod 9) ⋊[z9SemidirectZ3Aut] Multiplicative (ZMod 3)
/-- Finite type instance for `Z9SemidirectZ3`. -/
instance instFintypeZ9SemidirectZ3 : Fintype Z9SemidirectZ3 :=
  Fintype.ofEquiv _ SemidirectProduct.equivProd.symm
/-- Element `(7 ^ i.val * j) ⋊ i` of `Z9SemidirectZ3`. -/
def mkZ9Z3 (i : ZMod 3) (j : ZMod 9) : Z9SemidirectZ3 :=
  ⟨Multiplicative.ofAdd ((7 : ZMod 9) ^ i.val * j), Multiplicative.ofAdd i⟩
/-- Symmetric identity-free connection set of size `10` in `Z9SemidirectZ3` realizing a second
non-abelian `(27, 10, 1, 5; 1, 3)` strongly regular Neumaier Cayley graph. -/
def z9SemidirectZ3S : Finset Z9SemidirectZ3 :=
  {mkZ9Z3 0 1, mkZ9Z3 0 3, mkZ9Z3 0 6, mkZ9Z3 0 8, mkZ9Z3 1 0,
   mkZ9Z3 1 2, mkZ9Z3 1 7, mkZ9Z3 2 0, mkZ9Z3 2 4, mkZ9Z3 2 5}

/-- `rightCayley (z9SemidirectZ3S : Set Z9SemidirectZ3)` is a
`(27, 10, 1, 5; 1, 3)` strongly regular Neumaier Cayley graph. -/
theorem witness_zmod9_semidirect_twentyseven_ten_one :
    IsNeumaierWith (rightCayley (z9SemidirectZ3S : Set Z9SemidirectZ3))
        27 10 1 1 3 ∧
      (rightCayley (z9SemidirectZ3S : Set Z9SemidirectZ3)).IsSRGWith
        27 10 1 5 := by
  have hSRG : (rightCayley (z9SemidirectZ3S : Set Z9SemidirectZ3)).IsSRGWith
      27 10 1 5 :=
    isSRGWith_of_cayley_check z9SemidirectZ3S (by decide) (by decide) (by decide) (by decide)
      (by decide)
  exact ⟨isNeumaierWith_of_cayley_srg_clique z9SemidirectZ3S {mkZ9Z3 0 0, mkZ9Z3 0 3, mkZ9Z3 0 6}
    hSRG (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ⟨mkZ9Z3 0 2, by decide, by decide⟩, hSRG⟩

end ConcreteConstructions

end Papers.arxiv_2308_11572
