module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Dodongeh, A. Moussavi, R. Nikandish,
   "Strong resolving graph of the intersection graph in commutative rings", arXiv:2309.13284 (v1),
   https://arxiv.org/abs/2309.13284. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.StrongResolving
public import PaperLib.RingTheory.Ideal.IntersectionGraph

import Mathlib.Tactic.FinCases

/-!
# Strong Resolving Graph of the Ideal Intersection Graph: Reduced Case

This module formalizes Section 2 of E. Dodongeh, A. Moussavi, and R. Nikandish,
"Strong resolving graph of the intersection graph in commutative rings" (`arXiv:2309.13284v1`),
characterizing finiteness of the strong metric dimension of the ideal intersection graph `G(R)`
and evaluating the strong resolving graph `G(R)_{SR}`, its independence number, and the strong
metric dimension `sdim(G(R))` when `R` is a finite direct product of fields:

1. **Finiteness of strong metric dimension**: for any commutative ring `R` that is not a field,
   `(Ideal.intersectionGraph R).strongMetricDimENat < ⊤` if and only if
   `Finite (Ideal.nonTrivialIdeals R)` (`dimfinite`, `dimfinite_exists_finset`).
2. **Oellermann–Peters-Fransen and Gallai identities**: `oellermann_strongMetricDim`,
   `oellermann_strongMetricDimENat`, `gallai_theorem`, and `gallai_theorem_enat`.
3. **Componentwise ideal complement**: `piIdealComplement` (transporting `Ideal.idealComplement`
   along `e : R ≃+* ((i : Fin n) → S i)`), disjointness `inf_piIdealComplement` and
   `piIdealComplement_inf`, and nontriviality `piIdealComplement_mem_nonTrivialIdeals` and
   `piIdealComplement_field_mem_nonTrivialIdeals`.
4. **Strong resolving graph of a finite product of fields**: for `2 ≤ n` and
   `R ≃+* ((i : Fin n) → F i)` with each `F i` a field, every nontrivial ideal is a strong
   resolving vertex (`lemma2g_vertex`), two vertices are adjacent in the strong resolving graph
   if and only if they are distinct and non-adjacent in `Ideal.intersectionGraph R`
   (`lemma2g_adj`), and `G(R)_{SR} ≃g (G(R))ᶜ` (`cor1_iso`, `cor1_nonempty`).
5. **Independence number and strong metric dimension for products of fields**: `dimprod2`
   (`indepNum = 2 ^ (n - 1) - 1`) and `dimprod22` (`strongMetricDim = 2 ^ n - 2 ^ (n - 1) - 1`
   on `G(R)`, repairing the subscript in the display of Theorem 2.1).

## Main declarations

* `Papers.arxiv_2309_13284.dimfinite`
* `Papers.arxiv_2309_13284.dimfinite_exists_finset`
* `Papers.arxiv_2309_13284.oellermann_strongMetricDim`
* `Papers.arxiv_2309_13284.oellermann_strongMetricDimENat`
* `Papers.arxiv_2309_13284.gallai_theorem`
* `Papers.arxiv_2309_13284.gallai_theorem_enat`
* `Papers.arxiv_2309_13284.piIdealComplement`
* `Papers.arxiv_2309_13284.piIdealComplement_def`
* `Papers.arxiv_2309_13284.piIdealComplement_map`
* `Papers.arxiv_2309_13284.inf_piIdealComplement`
* `Papers.arxiv_2309_13284.piIdealComplement_inf`
* `Papers.arxiv_2309_13284.piIdealComplement_mem_nonTrivialIdeals`
* `Papers.arxiv_2309_13284.piIdealComplement_field_mem_nonTrivialIdeals`
* `Papers.arxiv_2309_13284.lemma2g_vertex`
* `Papers.arxiv_2309_13284.lemma2g_adj`
* `Papers.arxiv_2309_13284.cor1_iso`
* `Papers.arxiv_2309_13284.cor1_nonempty`
* `Papers.arxiv_2309_13284.dimprod2`
* `Papers.arxiv_2309_13284.dimprod22`

## Source correspondence

* Section 2: `dimfinite`, `dimfinite_exists_finset`.
* Section 2: `oellermann_strongMetricDim`,
  `oellermann_strongMetricDimENat`.
* Section 2: `gallai_theorem`, `gallai_theorem_enat`.
* Section 2: `piIdealComplement`, `piIdealComplement_def`,
  `piIdealComplement_map`, `inf_piIdealComplement`, `piIdealComplement_inf`,
  `piIdealComplement_mem_nonTrivialIdeals`, `piIdealComplement_field_mem_nonTrivialIdeals`.
* Section 2: `lemma2g_vertex`, `lemma2g_adj`.
* Section 2: `cor1_iso`, `cor1_nonempty`.
* Section 2: `dimprod2`.
* Section 2: `dimprod22`.

## Formalization Notes

* In Theorem 2.1 (`\label{dimprod22}`, `main.tex` line 268), the
  displayed equation writes $\mathrm{sdim}(G(R)_{SR}) = 2^n - 2^{n-1} - 1$ instead of
  $\mathrm{sdim}(G(R)) = 2^n - 2^{n-1} - 1$, whereas the proof evaluates $\mathrm{sdim}(G(R))$.
  `dimprod22` formalizes the repaired formula for `(Ideal.intersectionGraph R).strongMetricDim`,
  and `Papers/arxiv_2309_13284/Errata.lean` (`erratum2_refutes_literal_dimprod22_subscript`)
  gives the counterexample on `Fin 3 → ZMod 2` where
  `(Ideal.intersectionGraph R).strongResolvingVertexGraph.strongMetricDim = 2 ≠ 3`. See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2309_13284

/-! ### 1. Finiteness of Strong Metric Dimension -/

section Finiteness

private lemma finite_nonTrivialIdeals_of_exists_finset {R : Type*} [CommRing R]
    (W : Finset (Ideal.nonTrivialIdeals R))
    (hW : (Ideal.intersectionGraph R).IsStrongResolvingSet
      (W : Set (Ideal.nonTrivialIdeals R))) :
    Finite (Ideal.nonTrivialIdeals R) := by
  classical
  by_contra hnotfin
  have hinf : Infinite (Ideal.nonTrivialIdeals R) := not_finite_iff_infinite.mp hnotfin
  let V := Ideal.nonTrivialIdeals R
  let G := Ideal.intersectionGraph R
  let f : ((W : Set V)ᶜ : Set V) → (W → {d : ℕ∞ // d ≤ 2}) :=
    fun u w ↦ ⟨G.edist u.1 w.1, Ideal.intersectionGraph_edist_le_two_of_infinite hinf u.1 w.1⟩
  have hf_inj : Function.Injective f := by
    intro u₁ u₂ hfeq
    by_contra hne
    have hu₁₂ : u₁.1 ≠ u₂.1 := Subtype.coe_ne_coe.mpr hne
    obtain ⟨w, hw, hres⟩ := hW hu₁₂
    have hdist_eq : G.edist w u₁.1 = G.edist w u₂.1 := by
      have h1 : G.edist u₁.1 w = G.edist u₂.1 w :=
        congrArg Subtype.val (congrFun hfeq ⟨w, hw⟩)
      calc
        G.edist w u₁.1 = G.edist u₁.1 w := SimpleGraph.edist_comm
        _ = G.edist u₂.1 w := h1
        _ = G.edist w u₂.1 := SimpleGraph.edist_comm
    have hle : G.edist w u₁.1 ≤ 2 :=
      Ideal.intersectionGraph_edist_le_two_of_infinite hinf w u₁.1
    have hne_top : G.edist w u₁.1 ≠ ⊤ := fun htop ↦ by
      rw [htop] at hle
      exact absurd hle (by decide)
    rw [SimpleGraph.stronglyResolves_iff] at hres
    rcases hres with hadd | hadd
    · have hadd' : G.edist w u₁.1 + 0 = G.edist w u₁.1 + G.edist u₂.1 u₁.1 := by
        simpa [G, hdist_eq] using hadd
      have hzero : G.edist u₂.1 u₁.1 = 0 :=
        (WithTop.add_left_cancel hne_top hadd').symm
      exact hu₁₂ (SimpleGraph.edist_eq_zero_iff.mp hzero).symm
    · have hadd' : G.edist w u₁.1 + 0 = G.edist w u₁.1 + G.edist u₁.1 u₂.1 := by
        simpa [G, hdist_eq] using hadd
      have hzero : G.edist u₁.1 u₂.1 = 0 :=
        (WithTop.add_left_cancel hne_top hadd').symm
      exact hu₁₂ (SimpleGraph.edist_eq_zero_iff.mp hzero)
  have hfin_le2 : Finite {d : ℕ∞ // d ≤ 2} := by
    refine Finite.of_injective (fun d : {d : ℕ∞ // d ≤ 2} ↦ (⟨d.1.toNat, ?_⟩ : Fin 3)) ?_
    · have hne_top : d.1 ≠ ⊤ := fun htop ↦ by
        have hd := d.2
        rw [htop] at hd
        exact absurd hd (by decide)
      have hcoe : ((d.1.toNat : ℕ) : ℕ∞) ≤ (2 : ℕ) := by
        simpa [ENat.natCast_toNat hne_top] using d.2
      exact Nat.lt_succ_of_le (Nat.cast_le.mp hcoe)
    · intro d₁ d₂ hd
      ext
      have hne1 : d₁.1 ≠ ⊤ := fun htop ↦ by
        have hd1 := d₁.2
        rw [htop] at hd1
        exact absurd hd1 (by decide)
      have hne2 : d₂.1 ≠ ⊤ := fun htop ↦ by
        have hd2 := d₂.2
        rw [htop] at hd2
        exact absurd hd2 (by decide)
      have htoNat : d₁.1.toNat = d₂.1.toNat := Fin.mk.inj hd
      rw [← ENat.natCast_toNat hne1, ← ENat.natCast_toNat hne2, htoNat]
  have hfin_compl : Finite ((W : Set V)ᶜ : Set V) := Finite.of_injective f hf_inj
  have hfin_W : Finite (W : Set V) := W.finite_toSet
  have hfin_V : Finite V := Finite.of_equiv _ (Equiv.Set.sumCompl (W : Set V))
  exact hnotfin hfin_V

/-- For a commutative ring `R` that is not a field, `Ideal.intersectionGraph R` has finite
extended strong metric dimension if and only if `R` has finitely many proper nonzero ideals. -/
theorem dimfinite (R : Type*) [CommRing R] (hR : ¬ IsField R) :
    (Ideal.intersectionGraph R).strongMetricDimENat < ⊤ ↔
      Finite (Ideal.nonTrivialIdeals R) := by
  rw [SimpleGraph.strongMetricDimENat_lt_top_iff_exists_finset]
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · have hemp : ∀ u : Ideal.nonTrivialIdeals R, False := by
      rintro ⟨I, _, htop⟩
      exact htop (Submodule.eq_top_iff'.mpr fun x ↦ Subsingleton.elim x 0 ▸ I.zero_mem)
    have hsubV : Subsingleton (Ideal.nonTrivialIdeals R) := ⟨fun u _ ↦ (hemp u).elim⟩
    exact ⟨fun _ ↦ Finite.of_subsingleton, fun _ ↦ ⟨∅, fun u _ _ ↦ (hemp u).elim⟩⟩
  · have hne_set : Ideal.nonTrivialIdeals R ≠ ∅ :=
      (Ideal.isField_iff_nonTrivialIdeals_eq_empty).not.mp hR
    have hne : (Ideal.nonTrivialIdeals R).Nonempty := Set.nonempty_iff_ne_empty.mpr hne_set
    refine ⟨fun ⟨W, hW⟩ ↦ finite_nonTrivialIdeals_of_exists_finset W hW, fun hfin ↦ ?_⟩
    have hft : Fintype (Ideal.nonTrivialIdeals R) := Fintype.ofFinite _
    obtain ⟨w₀, hw₀⟩ := hne
    have huniv_ne : (Finset.univ : Finset (Ideal.nonTrivialIdeals R)).Nonempty :=
      ⟨⟨w₀, hw₀⟩, Finset.mem_univ _⟩
    exact ⟨Finset.univ, by simpa using (Ideal.intersectionGraph R).isStrongResolvingSet_univ⟩

/-- Equivalent finitary form of `dimfinite`: `Ideal.intersectionGraph R` admits a finite strong
resolving set if and only if `Finite (Ideal.nonTrivialIdeals R)`. -/
theorem dimfinite_exists_finset (R : Type*) [CommRing R] (hR : ¬ IsField R) :
    (∃ W : Finset (Ideal.nonTrivialIdeals R),
      (Ideal.intersectionGraph R).IsStrongResolvingSet
        (W : Set (Ideal.nonTrivialIdeals R))) ↔
      Finite (Ideal.nonTrivialIdeals R) := by
  rw [← SimpleGraph.strongMetricDimENat_lt_top_iff_exists_finset]
  exact dimfinite R hR

end Finiteness

/-! ### 2. Oellermann–Peters-Fransen and Gallai Identities -/

section GraphInvariants

/-- **Oellermann–Peters-Fransen theorem (`ℕ` form)**: for any finite connected graph `G`, the
strong metric dimension equals the vertex cover number of `G.strongResolvingVertexGraph`. -/
theorem oellermann_strongMetricDim {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) :
    G.strongMetricDim = G.strongResolvingVertexGraph.vertexCoverNum.toNat :=
  hconn.strongMetricDim_eq_vertexCoverNum_toNat

/-- **Oellermann–Peters-Fransen theorem (`ℕ∞` form)**: for any finite connected graph `G`,
`G.strongMetricDimENat` equals `G.strongResolvingVertexGraph.vertexCoverNum`. -/
theorem oellermann_strongMetricDimENat {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) :
    G.strongMetricDimENat = G.strongResolvingVertexGraph.vertexCoverNum :=
  G.coe_strongMetricDim_eq_strongMetricDimENat.symm.trans
    hconn.coe_strongMetricDim_eq_vertexCoverNum

/-- **Gallai's theorem (`ℕ` form)**: for any finite graph `G`, the sum of the vertex cover number
and the independence number equals the number of vertices. -/
theorem gallai_theorem {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.vertexCoverNum.toNat + G.indepNum = Fintype.card V :=
  G.vertexCoverNum_toNat_add_indepNum_eq_card

/-- **Gallai's theorem (`ℕ∞` form)**: for any finite graph `G`,
`G.vertexCoverNum + G.indepNum = Fintype.card V`. -/
theorem gallai_theorem_enat {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.vertexCoverNum + G.indepNum = Fintype.card V :=
  G.vertexCoverNum_add_indepNum_eq_card_enat

end GraphInvariants

/-! ### 3. Componentwise Complement in Product Rings -/

section ProductComplement

/-- Componentwise ideal complement of `I : Ideal.nonTrivialIdeals R` transported along a ring
equivalence `e : R ≃+* ((i : Fin n) → S i)`. -/
@[expose] noncomputable def piIdealComplement {n : ℕ} {R : Type*} [Semiring R] {S : Fin n → Type*}
    [∀ i, Semiring (S i)] (e : R ≃+* ((i : Fin n) → S i))
    (I : Ideal.nonTrivialIdeals R) : Ideal R :=
  (Ideal.pi (Ideal.idealComplement
    (Ideal.piOrderIso (I.1.map (e : R →+* ((i : Fin n) → S i)))))).map
    (e.symm : ((i : Fin n) → S i) →+* R)

/-- Definitional expansion of `piIdealComplement`. -/
lemma piIdealComplement_def {n : ℕ} {R : Type*} [Semiring R] {S : Fin n → Type*}
    [∀ i, Semiring (S i)] (e : R ≃+* ((i : Fin n) → S i))
    (I : Ideal.nonTrivialIdeals R) :
    piIdealComplement e I =
      (Ideal.pi (Ideal.idealComplement
        (Ideal.piOrderIso (I.1.map (e : R →+* ((i : Fin n) → S i)))))).map
        (e.symm : ((i : Fin n) → S i) →+* R) :=
  rfl

/-- Mapping `piIdealComplement e I` forward along `e` recovers `Ideal.pi` of the componentwise
ideal complement. -/
@[simp]
theorem piIdealComplement_map {n : ℕ} {R : Type*} [Semiring R] {S : Fin n → Type*}
    [∀ i, Semiring (S i)] (e : R ≃+* ((i : Fin n) → S i))
    (I : Ideal.nonTrivialIdeals R) :
    (piIdealComplement e I).map (e : R →+* ((i : Fin n) → S i)) =
      Ideal.pi (Ideal.idealComplement
        (Ideal.piOrderIso (I.1.map (e : R →+* ((i : Fin n) → S i))))) := by
  rw [piIdealComplement_def, Ideal.map_map]
  have hcomp :
      (e : R →+* ((i : Fin n) → S i)).comp (e.symm : ((i : Fin n) → S i) →+* R) =
        RingHom.id _ := by
    ext x
    simp
  rw [hcomp, Ideal.map_id]

/-- Any proper nonzero ideal `I` has trivial intersection with `piIdealComplement e I`. -/
@[simp]
theorem inf_piIdealComplement {n : ℕ} {R : Type*} [Semiring R] {S : Fin n → Type*}
    [∀ i, Semiring (S i)] (e : R ≃+* ((i : Fin n) → S i))
    (I : Ideal.nonTrivialIdeals R) :
    I.1 ⊓ piIdealComplement e I = ⊥ := by
  apply e.idealComapOrderIso.symm.injective
  have hmap_inf :
      e.idealComapOrderIso.symm (I.1 ⊓ piIdealComplement e I) =
        I.1.map (e : R →+* ((i : Fin n) → S i)) ⊓
          (piIdealComplement e I).map (e : R →+* ((i : Fin n) → S i)) :=
    OrderIso.map_inf e.idealComapOrderIso.symm I.1 (piIdealComplement e I)
  have hbot : e.idealComapOrderIso.symm (⊥ : Ideal R) = ⊥ :=
    OrderIso.map_bot e.idealComapOrderIso.symm
  rw [hmap_inf, hbot, piIdealComplement_map]
  set A := Ideal.piOrderIso (I.1.map (e : R →+* ((i : Fin n) → S i)))
  have hIA : I.1.map (e : R →+* ((i : Fin n) → S i)) = Ideal.pi A :=
    (Ideal.piOrderIso.symm_apply_apply _).symm
  rw [hIA, Ideal.pi_inf, Ideal.inf_idealComplement, Ideal.pi_bot]

/-- Symmetric form of `inf_piIdealComplement`. -/
@[simp]
theorem piIdealComplement_inf {n : ℕ} {R : Type*} [Semiring R] {S : Fin n → Type*}
    [∀ i, Semiring (S i)] (e : R ≃+* ((i : Fin n) → S i))
    (I : Ideal.nonTrivialIdeals R) :
    piIdealComplement e I ⊓ I.1 = ⊥ := by
  rw [inf_comm, inf_piIdealComplement]

/-- If `I` vanishes at some component under `e` over nontrivial rings `S i`, then
`piIdealComplement e I` is a proper nonzero ideal of `R`. -/
theorem piIdealComplement_mem_nonTrivialIdeals {n : ℕ} {R : Type*} [Semiring R]
    {S : Fin n → Type*} [∀ i, Semiring (S i)] [∀ i, Nontrivial (S i)]
    (e : R ≃+* ((i : Fin n) → S i)) (I : Ideal.nonTrivialIdeals R)
    (hbot : ∃ i, Ideal.piOrderIso (I.1.map (e : R →+* ((i : Fin n) → S i))) i = ⊥) :
    piIdealComplement e I ∈ Ideal.nonTrivialIdeals R := by
  set A := Ideal.piOrderIso (I.1.map (e : R →+* ((i : Fin n) → S i)))
  have hIA : I.1.map (e : R →+* ((i : Fin n) → S i)) = Ideal.pi A :=
    (Ideal.piOrderIso.symm_apply_apply _).symm
  have hne_bot : ∃ j, A j ≠ ⊥ := by
    by_contra hnot
    push Not at hnot
    have hA_bot : A = ⊥ := funext hnot
    have hmap_bot : I.1.map (e : R →+* ((i : Fin n) → S i)) = ⊥ := by
      rw [hIA, hA_bot, Ideal.pi_bot]
    have hI_bot : I.1 = ⊥ := e.idealComapOrderIso.symm.injective
      (hmap_bot.trans (OrderIso.map_bot e.idealComapOrderIso.symm).symm)
    exact I.2.1 hI_bot
  have hpi_mem :
      Ideal.pi (Ideal.idealComplement A) ∈ Ideal.nonTrivialIdeals ((i : Fin n) → S i) :=
    Ideal.pi_idealComplement_mem_nonTrivialIdeals hbot hne_bot
  have hsymm := (Ideal.ringEquivIntersectionGraphCongr e.symm ⟨_, hpi_mem⟩).2
  simpa [piIdealComplement_def] using hsymm

/-- Over a finite product of fields, `piIdealComplement e I` is unconditionally a proper nonzero
ideal of `R` for every `I : Ideal.nonTrivialIdeals R`. -/
theorem piIdealComplement_field_mem_nonTrivialIdeals {n : ℕ} {R : Type*} [CommRing R]
    {F : Fin n → Type*} [∀ i, Field (F i)] (e : R ≃+* ((i : Fin n) → F i))
    (I : Ideal.nonTrivialIdeals R) :
    piIdealComplement e I ∈ Ideal.nonTrivialIdeals R := by
  set A := Ideal.piOrderIso (I.1.map (e : R →+* ((i : Fin n) → F i)))
  have hbot : ∃ i, A i = ⊥ := by
    by_contra hnot
    push Not at hnot
    have hA_top : A = ⊤ := funext fun i ↦ (Ideal.eq_bot_or_top (A i)).resolve_left (hnot i)
    have hIA : I.1.map (e : R →+* ((i : Fin n) → F i)) = Ideal.pi A :=
      (Ideal.piOrderIso.symm_apply_apply _).symm
    have hmap_top : I.1.map (e : R →+* ((i : Fin n) → F i)) = ⊤ := by
      rw [hIA, hA_top, Ideal.pi_top]
    have hI_top : I.1 = ⊤ := e.idealComapOrderIso.symm.injective
      (hmap_top.trans (OrderIso.map_top e.idealComapOrderIso.symm).symm)
    exact I.2.2 hI_top
  exact piIdealComplement_mem_nonTrivialIdeals e I hbot

private noncomputable def piIdealComplementVertex {n : ℕ} {R : Type*} [CommRing R]
    {F : Fin n → Type*} [∀ i, Field (F i)] (e : R ≃+* ((i : Fin n) → F i))
    (I : Ideal.nonTrivialIdeals R) :
    Ideal.nonTrivialIdeals R :=
  ⟨piIdealComplement e I, piIdealComplement_field_mem_nonTrivialIdeals e I⟩

end ProductComplement

/-! ### 4. Strong Resolving Graph of a Finite Product of Fields -/

section ProductOfFieldsGraph

private lemma not_adj_intersectionGraph_fin_two_field (F : Fin 2 → Type*) [∀ i, Field (F i)]
    (u v : Ideal.nonTrivialIdeals ((i : Fin 2) → F i)) :
    ¬ (Ideal.intersectionGraph ((i : Fin 2) → F i)).Adj u v := by
  rintro ⟨huv, hinf⟩
  set A := Ideal.piOrderIso u.1
  set B := Ideal.piOrderIso v.1
  have huA : u.1 = Ideal.pi A := (Ideal.piOrderIso.symm_apply_apply u.1).symm
  have hvB : v.1 = Ideal.pi B := (Ideal.piOrderIso.symm_apply_apply v.1).symm
  rw [huA, hvB, Ideal.pi_inf_ne_bot_iff] at hinf
  obtain ⟨i, hi⟩ := hinf
  have hAi_ne : A i ≠ ⊥ := fun h ↦ by simp [h] at hi
  have hBi_ne : B i ≠ ⊥ := fun h ↦ by simp [h] at hi
  have hAi_top : A i = ⊤ := (Ideal.eq_bot_or_top (A i)).resolve_left hAi_ne
  have hBi_top : B i = ⊤ := (Ideal.eq_bot_or_top (B i)).resolve_left hBi_ne
  obtain ⟨j, hj⟩ := Fintype.exists_ne_of_one_lt_card (by decide : 1 < Fintype.card (Fin 2)) i
  have hAj_ne : A j ≠ ⊤ := by
    intro hAj_top
    apply u.2.2
    rw [huA, Ideal.pi_eq_top_iff]
    funext k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
  have hBj_ne : B j ≠ ⊤ := by
    intro hBj_top
    apply v.2.2
    rw [hvB, Ideal.pi_eq_top_iff]
    funext k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
  have hAj_bot : A j = ⊥ := (Ideal.eq_bot_or_top (A j)).resolve_right hAj_ne
  have hBj_bot : B j = ⊥ := (Ideal.eq_bot_or_top (B j)).resolve_right hBj_ne
  apply huv
  ext1
  rw [huA, hvB, Ideal.pi_inj]
  funext k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all

private lemma edist_eq_two_of_ne_of_not_adj_pi {n : ℕ} (hn3 : 3 ≤ n) (F : Fin n → Type*)
    [∀ i, Field (F i)] {x y : Ideal.nonTrivialIdeals ((i : Fin n) → F i)}
    (hne : x ≠ y) (hnadj : ¬ (Ideal.intersectionGraph ((i : Fin n) → F i)).Adj x y) :
    (Ideal.intersectionGraph ((i : Fin n) → F i)).edist x y = 2 := by
  have hle := (Ideal.intersectionGraph_pi_connected_and_edist_le_two F
    (Or.inl (by simp [hn3]))).2 x y
  have hne0 : (Ideal.intersectionGraph ((i : Fin n) → F i)).edist x y ≠ 0 :=
    fun h ↦ hne (SimpleGraph.edist_eq_zero_iff.mp h)
  have hne1 : (Ideal.intersectionGraph ((i : Fin n) → F i)).edist x y ≠ 1 :=
    fun h ↦ hnadj (SimpleGraph.edist_eq_one_iff_adj.mp h)
  have hne_top : (Ideal.intersectionGraph ((i : Fin n) → F i)).edist x y ≠ ⊤ := fun htop ↦ by
    rw [htop] at hle
    exact absurd hle (by decide)
  set d := (Ideal.intersectionGraph ((i : Fin n) → F i)).edist x y
  have hcoe2 : ((d.toNat : ℕ) : ℕ∞) ≤ (2 : ℕ) := by
    simpa [ENat.natCast_toNat hne_top] using hle
  have hle_nat : d.toNat ≤ 2 := Nat.cast_le.mp hcoe2
  have hne0_nat : d.toNat ≠ 0 := fun h0 ↦ hne0 (by rw [← ENat.natCast_toNat hne_top, h0]; rfl)
  have hne1_nat : d.toNat ≠ 1 := fun h1 ↦ hne1 (by rw [← ENat.natCast_toNat hne_top, h1]; rfl)
  have hd2 : d.toNat = 2 := by omega
  rw [← ENat.natCast_toNat hne_top, hd2]
  rfl

private lemma exists_adj_complement_of_adj_pi {n : ℕ} (F : Fin n → Type*) [∀ i, Field (F i)]
    {x y : Ideal.nonTrivialIdeals ((i : Fin n) → F i)}
    (hadj : (Ideal.intersectionGraph ((i : Fin n) → F i)).Adj x y) :
    (Ideal.intersectionGraph ((i : Fin n) → F i)).Adj x
        (piIdealComplementVertex (RingEquiv.refl ((i : Fin n) → F i)) y) ∨
      (Ideal.intersectionGraph ((i : Fin n) → F i)).Adj y
        (piIdealComplementVertex (RingEquiv.refl ((i : Fin n) → F i)) x) := by
  have hxy : x ≠ y := hadj.ne
  set A := Ideal.piOrderIso x.1
  set B := Ideal.piOrderIso y.1
  have hxA : x.1 = Ideal.pi A := (Ideal.piOrderIso.symm_apply_apply x.1).symm
  have hyB : y.1 = Ideal.pi B := (Ideal.piOrderIso.symm_apply_apply y.1).symm
  by_cases h1 : ∃ i, A i = ⊤ ∧ B i = ⊥
  · obtain ⟨i, hAi, hBi⟩ := h1
    left
    let yc := piIdealComplementVertex (RingEquiv.refl ((i : Fin n) → F i)) y
    have hne_yc : x ≠ yc := by
      intro heq
      have hbot : y.1 ⊓ yc.1 = ⊥ :=
        inf_piIdealComplement (RingEquiv.refl ((i : Fin n) → F i)) y
      rw [← heq] at hbot
      exact hadj.2 (inf_comm y.1 x.1 ▸ hbot)
    refine ⟨hne_yc, ?_⟩
    have hyc_eq : yc.1 = Ideal.pi (Ideal.idealComplement B) := by
      change (Ideal.pi (Ideal.idealComplement
        (Ideal.piOrderIso (y.1.map (RingHom.id _))))).map (RingHom.id _) = _
      simp [B]
    rw [hxA, hyc_eq, Ideal.pi_inf_ne_bot_iff]
    exact ⟨i, by simp [hAi, hBi]⟩
  · push Not at h1
    have h2 : ∃ i, B i = ⊤ ∧ A i = ⊥ := by
      by_contra hnot
      push Not at hnot
      apply hxy
      ext1
      rw [hxA, hyB, Ideal.pi_inj]
      funext i
      rcases Ideal.eq_bot_or_top (A i) with hAi | hAi <;>
        rcases Ideal.eq_bot_or_top (B i) with hBi | hBi
      · rw [hAi, hBi]
      · exact absurd hAi (hnot i hBi)
      · exact absurd hBi (h1 i hAi)
      · rw [hAi, hBi]
    obtain ⟨i, hBi, hAi⟩ := h2
    right
    let xc := piIdealComplementVertex (RingEquiv.refl ((i : Fin n) → F i)) x
    have hne_xc : y ≠ xc := by
      intro heq
      have hbot : x.1 ⊓ xc.1 = ⊥ :=
        inf_piIdealComplement (RingEquiv.refl ((i : Fin n) → F i)) x
      rw [← heq] at hbot
      exact hadj.symm.2 (inf_comm x.1 y.1 ▸ hbot)
    refine ⟨hne_xc, ?_⟩
    have hxc_eq : xc.1 = Ideal.pi (Ideal.idealComplement A) := by
      change (Ideal.pi (Ideal.idealComplement
        (Ideal.piOrderIso (x.1.map (RingHom.id _))))).map (RingHom.id _) = _
      simp [A]
    rw [hyB, hxc_eq, Ideal.pi_inf_ne_bot_iff]
    exact ⟨i, by simp [hAi, hBi]⟩

private lemma mutuallyMaximallyDistant_pi_iff {n : ℕ} (hn : 2 ≤ n) (F : Fin n → Type*)
    [∀ i, Field (F i)] (x y : Ideal.nonTrivialIdeals ((i : Fin n) → F i)) :
    (Ideal.intersectionGraph ((i : Fin n) → F i)).MutuallyMaximallyDistant x y ↔
      x ≠ y ∧ ¬ (Ideal.intersectionGraph ((i : Fin n) → F i)).Adj x y := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · rw [SimpleGraph.mutuallyMaximallyDistant_iff]
    have hnadj : ∀ u v, ¬ (Ideal.intersectionGraph ((i : Fin 2) → F i)).Adj u v :=
      not_adj_intersectionGraph_fin_two_field F
    simp only [hnadj, false_implies, implies_true, and_true, not_false_eq_true]
  · have hn3' : 3 ≤ n := hn3
    let H := Ideal.intersectionGraph ((i : Fin n) → F i)
    have hdiam : H.ediam ≤ 2 := SimpleGraph.ediam_le_of_edist_le
      (Ideal.intersectionGraph_pi_connected_and_edist_le_two F (Or.inl (by simp [hn3']))).2
    refine ⟨fun hmmd ↦ ⟨hmmd.ne, fun hadj ↦ ?_⟩, fun ⟨hne, hnadj⟩ ↦ ?_⟩
    · rcases exists_adj_complement_of_adj_pi F hadj with hxyc | hyxc
      · let yc := piIdealComplementVertex (RingEquiv.refl ((i : Fin n) → F i)) y
        have hyyc_ne : y ≠ yc := by
          intro heq
          have hbot : y.1 ⊓ yc.1 = ⊥ :=
            inf_piIdealComplement (RingEquiv.refl ((i : Fin n) → F i)) y
          rw [← heq, inf_idem] at hbot
          exact y.2.1 hbot
        have hyyc_nadj : ¬ H.Adj y yc := fun h ↦
          h.2 (inf_piIdealComplement (RingEquiv.refl ((i : Fin n) → F i)) y)
        have hed : H.edist y yc = 2 :=
          edist_eq_two_of_ne_of_not_adj_pi hn3' F hyyc_ne hyyc_nadj
        exact SimpleGraph.not_mutuallyMaximallyDistant_of_adj_of_edist_eq_two
          hadj hxyc hed hmmd
      · let xc := piIdealComplementVertex (RingEquiv.refl ((i : Fin n) → F i)) x
        have hxxc_ne : x ≠ xc := by
          intro heq
          have hbot : x.1 ⊓ xc.1 = ⊥ :=
            inf_piIdealComplement (RingEquiv.refl ((i : Fin n) → F i)) x
          rw [← heq, inf_idem] at hbot
          exact x.2.1 hbot
        have hxxc_nadj : ¬ H.Adj x xc := fun h ↦
          h.2 (inf_piIdealComplement (RingEquiv.refl ((i : Fin n) → F i)) x)
        have hed : H.edist x xc = 2 :=
          edist_eq_two_of_ne_of_not_adj_pi hn3' F hxxc_ne hxxc_nadj
        exact SimpleGraph.not_mutuallyMaximallyDistant_of_adj_of_edist_eq_two
          hadj.symm hyxc hed hmmd.symm
    · exact SimpleGraph.MutuallyMaximallyDistant.of_edist_eq_two_of_ediam_le_two
        (edist_eq_two_of_ne_of_not_adj_pi hn3' F hne hnadj) hdiam

/-- For `2 ≤ n` and `R ≃+* ((i : Fin n) → F i)` with each `F i` a field, every vertex of
`Ideal.intersectionGraph R` is a strong resolving vertex. -/
theorem lemma2g_vertex {n : ℕ} (hn : 2 ≤ n) (F : Fin n → Type*) [∀ i, Field (F i)]
    (R : Type*) [CommRing R] (hR : Nonempty (R ≃+* ((i : Fin n) → F i))) :
    (Ideal.intersectionGraph R).strongResolvingVertex = Set.univ := by
  obtain ⟨e⟩ := hR
  let f := Ideal.ringEquivIntersectionGraphCongr e
  refine Set.eq_univ_iff_forall.mpr fun I ↦ ?_
  rw [← f.mem_strongResolvingVertex_iff I, SimpleGraph.mem_strongResolvingVertex]
  let y := piIdealComplementVertex (RingEquiv.refl ((i : Fin n) → F i)) (f I)
  have hne : f I ≠ y := by
    intro heq
    have hbot : (f I).1 ⊓ y.1 = ⊥ :=
      inf_piIdealComplement (RingEquiv.refl ((i : Fin n) → F i)) (f I)
    rw [← heq, inf_idem] at hbot
    exact (f I).2.1 hbot
  have hnadj : ¬ (Ideal.intersectionGraph ((i : Fin n) → F i)).Adj (f I) y := fun h ↦
    h.2 (inf_piIdealComplement (RingEquiv.refl ((i : Fin n) → F i)) (f I))
  exact ⟨y, (mutuallyMaximallyDistant_pi_iff hn F (f I) y).mpr ⟨hne, hnadj⟩⟩

/-- For `2 ≤ n` and `R ≃+* ((i : Fin n) → F i)` with each `F i` a field, two strong resolving
vertices are adjacent in `(Ideal.intersectionGraph R).strongResolvingVertexGraph` if and only if
they are distinct and non-adjacent in `Ideal.intersectionGraph R`. -/
theorem lemma2g_adj {n : ℕ} (hn : 2 ≤ n) (F : Fin n → Type*) [∀ i, Field (F i)]
    (R : Type*) [CommRing R] (hR : Nonempty (R ≃+* ((i : Fin n) → F i))) :
    ∀ I J : (Ideal.intersectionGraph R).strongResolvingVertex,
      (Ideal.intersectionGraph R).strongResolvingVertexGraph.Adj I J ↔
        I ≠ J ∧ ¬ (Ideal.intersectionGraph R).Adj I.1 J.1 := by
  obtain ⟨e⟩ := hR
  let f := Ideal.ringEquivIntersectionGraphCongr e
  intro I J
  rw [SimpleGraph.strongResolvingVertexGraph_adj, ← f.mutuallyMaximallyDistant_iff I.1 J.1,
    mutuallyMaximallyDistant_pi_iff hn F (f I.1) (f J.1), f.injective.ne_iff,
    f.map_rel_iff, Subtype.coe_ne_coe]

/-- Explicit graph isomorphism `(Ideal.intersectionGraph R).strongResolvingVertexGraph ≃g
(Ideal.intersectionGraph R)ᶜ` when `R ≃+* ((i : Fin n) → F i)` is a finite product of `n ≥ 2`
fields. -/
@[expose] def cor1_iso {n : ℕ} (hn : 2 ≤ n) (F : Fin n → Type*) [∀ i, Field (F i)]
    (R : Type*) [CommRing R] (e : R ≃+* ((i : Fin n) → F i)) :
    (Ideal.intersectionGraph R).strongResolvingVertexGraph ≃g (Ideal.intersectionGraph R)ᶜ where
  toFun := Subtype.val
  invFun I := ⟨I, (lemma2g_vertex hn F R ⟨e⟩).symm ▸ Set.mem_univ I⟩
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv := fun _ ↦ rfl
  map_rel_iff' := by
    intro I J
    change (Ideal.intersectionGraph R)ᶜ.Adj I.1 J.1 ↔
      (Ideal.intersectionGraph R).strongResolvingVertexGraph.Adj I J
    rw [SimpleGraph.compl_adj, lemma2g_adj hn F R ⟨e⟩, Subtype.coe_ne_coe]

/-- Forward evaluation of `cor1_iso` on underlying ideals. -/
@[simp]
theorem cor1_iso_apply {n : ℕ} (hn : 2 ≤ n) (F : Fin n → Type*) [∀ i, Field (F i)]
    (R : Type*) [CommRing R] (e : R ≃+* ((i : Fin n) → F i))
    (I : (Ideal.intersectionGraph R).strongResolvingVertex) :
    cor1_iso hn F R e I = I.1 :=
  rfl

/-- Inverse evaluation of `cor1_iso` on underlying ideals. -/
@[simp]
theorem cor1_iso_symm_apply {n : ℕ} (hn : 2 ≤ n) (F : Fin n → Type*) [∀ i, Field (F i)]
    (R : Type*) [CommRing R] (e : R ≃+* ((i : Fin n) → F i))
    (I : Ideal.nonTrivialIdeals R) :
    ((cor1_iso hn F R e).symm I : Ideal.nonTrivialIdeals R) = I :=
  rfl

/-- Existence of a graph isomorphism `(Ideal.intersectionGraph R).strongResolvingVertexGraph ≃g
(Ideal.intersectionGraph R)ᶜ` under `Nonempty (R ≃+* ((i : Fin n) → F i))`. -/
theorem cor1_nonempty {n : ℕ} (hn : 2 ≤ n) (F : Fin n → Type*) [∀ i, Field (F i)]
    (R : Type*) [CommRing R] (hR : Nonempty (R ≃+* ((i : Fin n) → F i))) :
    Nonempty ((Ideal.intersectionGraph R).strongResolvingVertexGraph ≃g
      (Ideal.intersectionGraph R)ᶜ) := by
  obtain ⟨e⟩ := hR
  exact ⟨cor1_iso hn F R e⟩

end ProductOfFieldsGraph

/-! ### 5. Independence Number and Strong Metric Dimension for Products of Fields -/

section ProductOfFieldsDimension

private noncomputable def idealPiFieldEquivFinTwo (K : Type*) [Field K] : Ideal K ≃ Fin 2 where
  toFun I := by
    classical
    exact if I = ⊥ then 0 else 1
  invFun
    | 0 => ⊥
    | 1 => ⊤
  left_inv I := by
    classical
    rcases Ideal.eq_bot_or_top I with rfl | rfl
    · simp
    · simp [top_ne_bot]
  right_inv b := by
    classical
    fin_cases b
    · simp
    · simp [top_ne_bot]

private lemma finite_nonTrivialIdeals_pi_field {n : ℕ} (F : Fin n → Type*) [∀ i, Field (F i)] :
    Finite (Ideal.nonTrivialIdeals ((i : Fin n) → F i)) := by
  have hfin_factor : ∀ i : Fin n, Finite (Ideal (F i)) :=
    fun i ↦ Finite.of_equiv (Fin 2) (idealPiFieldEquivFinTwo (F i)).symm
  have hfin_pi : Finite (Ideal ((i : Fin n) → F i)) :=
    Finite.of_equiv _ Ideal.piOrderIso.symm.toEquiv
  exact Subtype.finite

private lemma natCard_nonTrivialIdeals_pi_field {n : ℕ} (hn : 2 ≤ n) (F : Fin n → Type*)
    [∀ i, Field (F i)] :
    Nat.card (Ideal.nonTrivialIdeals ((i : Fin n) → F i)) = 2 ^ n - 2 := by
  have hfin_factor : ∀ i : Fin n, Finite (Ideal (F i)) :=
    fun i ↦ Finite.of_equiv (Fin 2) (idealPiFieldEquivFinTwo (F i)).symm
  have hcard_factor : ∀ i : Fin n, Nat.card (Ideal (F i)) = 2 := fun i ↦ by
    rw [Nat.card_congr (idealPiFieldEquivFinTwo (F i)), Nat.card_fin]
  have h2 : 2 ≤ ∏ i : Fin n, Nat.card (Ideal (F i)) := by
    simp_rw [hcard_factor, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    calc
      2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
  rw [Ideal.card_nonTrivialIdeals_pi F h2]
  simp [hcard_factor]

private noncomputable def idealSupport {n : ℕ} (F : Fin n → Type*) [∀ i, Field (F i)]
    (I : Ideal.nonTrivialIdeals ((i : Fin n) → F i)) : Finset (Fin n) :=
  @Finset.filter (Fin n) (fun i ↦ Ideal.piOrderIso I.1 i ≠ ⊥)
    (Classical.decPred _) Finset.univ

private lemma mem_idealSupport {n : ℕ} (F : Fin n → Type*) [∀ i, Field (F i)]
    (I : Ideal.nonTrivialIdeals ((i : Fin n) → F i)) (i : Fin n) :
    i ∈ idealSupport F I ↔ Ideal.piOrderIso I.1 i ≠ ⊥ := by
  rw [idealSupport, @Finset.mem_filter _ _ (Classical.decPred _)]
  exact and_iff_right (Finset.mem_univ i)

private lemma pi_idealSupport {n : ℕ} (F : Fin n → Type*) [∀ i, Field (F i)]
    (I : Ideal.nonTrivialIdeals ((i : Fin n) → F i)) :
    Ideal.pi (fun i ↦ if i ∈ idealSupport F I then (⊤ : Ideal (F i)) else ⊥) = I.1 := by
  classical
  have hIA : I.1 = Ideal.pi (Ideal.piOrderIso I.1) := (Ideal.piOrderIso.symm_apply_apply I.1).symm
  conv_rhs => rw [hIA]
  rw [Ideal.pi_inj]
  funext i
  split_ifs with his
  · have hne : Ideal.piOrderIso I.1 i ≠ ⊥ := (mem_idealSupport F I i).mp his
    exact ((Ideal.eq_bot_or_top (Ideal.piOrderIso I.1 i)).resolve_left hne).symm
  · have heq : Ideal.piOrderIso I.1 i = ⊥ := by
      by_contra hne
      exact his ((mem_idealSupport F I i).mpr hne)
    exact heq.symm

private lemma idealSupport_injective {n : ℕ} (F : Fin n → Type*) [∀ i, Field (F i)] :
    Function.Injective (idealSupport F) := by
  intro I J hij
  ext1
  rw [← pi_idealSupport F I, ← pi_idealSupport F J, hij]

private lemma idealSupport_ne_empty {n : ℕ} (F : Fin n → Type*) [∀ i, Field (F i)]
    (I : Ideal.nonTrivialIdeals ((i : Fin n) → F i)) :
    idealSupport F I ≠ ∅ := by
  intro hempty
  have hbot : I.1 = ⊥ := by
    rw [← pi_idealSupport F I]
    simp only [hempty, Finset.notMem_empty, ↓reduceIte]
    exact Ideal.pi_bot
  exact I.2.1 hbot

private lemma idealSupport_ne_univ {n : ℕ} (F : Fin n → Type*) [∀ i, Field (F i)]
    (I : Ideal.nonTrivialIdeals ((i : Fin n) → F i)) :
    idealSupport F I ≠ Finset.univ := by
  intro huniv
  have htop : I.1 = ⊤ := by
    rw [← pi_idealSupport F I]
    simp only [huniv, Finset.mem_univ, ↓reduceIte]
    exact Ideal.pi_top
  exact I.2.2 htop

private lemma idealOfSupport_mem_nonTrivialIdeals {n : ℕ} (F : Fin n → Type*) [∀ i, Field (F i)]
    {s : Finset (Fin n)} (hne : s ≠ ∅) (huniv : s ≠ Finset.univ) :
    Ideal.pi (fun i ↦ if i ∈ s then (⊤ : Ideal (F i)) else ⊥) ∈
      Ideal.nonTrivialIdeals ((i : Fin n) → F i) := by
  classical
  refine ⟨?_, ?_⟩
  · rw [ne_eq, Ideal.pi_eq_bot_iff]
    intro hbot
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hci := congrFun hbot i
    simp [hi] at hci
  · rw [ne_eq, Ideal.pi_eq_top_iff]
    intro htop
    have hnot : ∃ i, i ∉ s := by
      by_contra hall
      push Not at hall
      exact huniv (Finset.eq_univ_of_forall hall)
    obtain ⟨i, hi⟩ := hnot
    have hci := congrFun htop i
    simp [hi] at hci

private lemma compl_intersectionGraph_pi_adj_iff {n : ℕ} (F : Fin n → Type*) [∀ i, Field (F i)]
    (I J : Ideal.nonTrivialIdeals ((i : Fin n) → F i)) :
    (Ideal.intersectionGraph ((i : Fin n) → F i))ᶜ.Adj I J ↔
      Disjoint (idealSupport F I) (idealSupport F J) := by
  classical
  rw [SimpleGraph.compl_adj, Ideal.intersectionGraph_adj]
  have hIA : I.1 = Ideal.pi (Ideal.piOrderIso I.1) := (Ideal.piOrderIso.symm_apply_apply I.1).symm
  have hJB : J.1 = Ideal.pi (Ideal.piOrderIso J.1) := (Ideal.piOrderIso.symm_apply_apply J.1).symm
  refine ⟨fun ⟨_, hnadj⟩ ↦ ?_, fun hdisj ↦ ⟨fun heq ↦ ?_, fun ⟨_, hinf⟩ ↦ ?_⟩⟩
  · have hbot : I.1 ⊓ J.1 = ⊥ := by tauto
    rw [hIA, hJB, Ideal.pi_inf, Ideal.pi_eq_bot_iff] at hbot
    rw [Finset.disjoint_left]
    intro i hiI hiJ
    rw [mem_idealSupport] at hiI hiJ
    have hAi : Ideal.piOrderIso I.1 i = ⊤ := (Ideal.eq_bot_or_top _).resolve_left hiI
    have hBi : Ideal.piOrderIso J.1 i = ⊤ := (Ideal.eq_bot_or_top _).resolve_left hiJ
    have hci := congrFun hbot i
    simp [hAi, hBi] at hci
  · subst heq
    exact idealSupport_ne_empty F I (disjoint_self.mp hdisj)
  · apply hinf
    rw [hIA, hJB, Ideal.pi_inf, Ideal.pi_eq_bot_iff]
    funext i
    by_cases hiI : Ideal.piOrderIso I.1 i = ⊥
    · simp [hiI]
    · have hiJ : Ideal.piOrderIso J.1 i = ⊥ := by
        by_contra hiJ
        have h1 : i ∈ idealSupport F I := (mem_idealSupport F I i).mpr hiI
        have h2 : i ∈ idealSupport F J := (mem_idealSupport F J i).mpr hiJ
        exact Finset.disjoint_left.mp hdisj h1 h2
      simp [hiJ]

/-- For `2 ≤ n` and `R ≃+* ((i : Fin n) → F i)` with each `F i` a field, the independence number
of `(Ideal.intersectionGraph R).strongResolvingVertexGraph` equals `2 ^ (n - 1) - 1`. -/
theorem dimprod2 {n : ℕ} (hn : 2 ≤ n) (F : Fin n → Type*) [∀ i, Field (F i)]
    (R : Type*) [CommRing R] (hR : Nonempty (R ≃+* ((i : Fin n) → F i))) :
    (Ideal.intersectionGraph R).strongResolvingVertexGraph.indepNum = 2 ^ (n - 1) - 1 := by
  classical
  obtain ⟨e⟩ := hR
  let T := (i : Fin n) → F i
  have hfin_T : Finite (Ideal.nonTrivialIdeals T) := finite_nonTrivialIdeals_pi_field F
  have hft_T : Fintype (Ideal.nonTrivialIdeals T) := Fintype.ofFinite _
  let f := Ideal.ringEquivIntersectionGraphCongr e
  have hiso_compl : (Ideal.intersectionGraph R)ᶜ ≃g (Ideal.intersectionGraph T)ᶜ :=
    { toEquiv := f.toEquiv
      map_rel_iff' := by
        intro I J
        rw [SimpleGraph.compl_adj, SimpleGraph.compl_adj]
        change f I ≠ f J ∧ ¬ (Ideal.intersectionGraph T).Adj (f I) (f J) ↔
          I ≠ J ∧ ¬ (Ideal.intersectionGraph R).Adj I J
        rw [f.map_rel_iff, f.injective.ne_iff] }
  have hiso :
      (Ideal.intersectionGraph R).strongResolvingVertexGraph ≃g (Ideal.intersectionGraph T)ᶜ :=
    (cor1_iso hn F R e).trans hiso_compl
  rw [SimpleGraph.indepNum_eq_of_iso hiso]
  apply le_antisymm
  · obtain ⟨S, hS_ind, hS_card⟩ := (Ideal.intersectionGraph T)ᶜ.exists_isNIndepSet_indepNum
    let ℱ : Finset (Finset (Fin n)) := S.image (idealSupport F)
    have hcard_ℱ : ℱ.card = S.card := Finset.card_image_of_injective S (idealSupport_injective F)
    have hn_card : 1 < Fintype.card (Fin n) := by
      rw [Fintype.card_fin]
      omega
    have hproper : ∀ s ∈ ℱ, s ≠ Finset.univ := by
      intro s hs
      obtain ⟨I, _, rfl⟩ := Finset.mem_image.mp hs
      exact idealSupport_ne_univ F I
    have hinter : (ℱ : Set (Finset (Fin n))).Pairwise fun s t ↦ (s ∩ t).Nonempty := by
      intro s hs t ht hst
      obtain ⟨I, hIS, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨J, hJS, rfl⟩ := Finset.mem_image.mp ht
      have hIJ : I ≠ J := fun h ↦ hst (congrArg (idealSupport F) h)
      have hnadj : ¬ (Ideal.intersectionGraph T)ᶜ.Adj I J := hS_ind hIS hJS hIJ
      rw [compl_intersectionGraph_pi_adj_iff] at hnadj
      exact Finset.not_disjoint_iff_nonempty_inter.mp hnadj
    have hle := Finset.card_le_two_pow_sub_one_of_pairwise_not_disjoint
      hn_card ℱ hproper hinter
    rw [Fintype.card_fin, hcard_ℱ, hS_card] at hle
    exact hle
  · let a : Fin n := ⟨0, by omega⟩
    let S₀ : Finset (Ideal.nonTrivialIdeals T) :=
      Finset.univ.filter fun I ↦ a ∈ idealSupport F I
    have hS₀_ind :
        (Ideal.intersectionGraph T)ᶜ.IsIndepSet (S₀ : Set (Ideal.nonTrivialIdeals T)) := by
      intro I hIS J hJS _
      rw [Finset.mem_coe, Finset.mem_filter] at hIS hJS
      rw [compl_intersectionGraph_pi_adj_iff]
      exact Finset.not_disjoint_iff.mpr ⟨a, hIS.2, hJS.2⟩
    let ℱ₀ : Finset (Finset (Fin n)) :=
      (Finset.univ : Finset (Finset (Fin n))).filter fun s ↦ a ∈ s ∧ s ≠ Finset.univ
    have himg : S₀.image (idealSupport F) = ℱ₀ := by
      ext s
      simp only [Finset.mem_image, S₀, Finset.mem_filter, Finset.mem_univ, true_and, ℱ₀]
      refine ⟨?_, ?_⟩
      · rintro ⟨I, haI, rfl⟩
        exact ⟨haI, idealSupport_ne_univ F I⟩
      · rintro ⟨has, hs_univ⟩
        have hs_ne : s ≠ ∅ := Finset.ne_empty_of_mem has
        let I : Ideal.nonTrivialIdeals T :=
          ⟨Ideal.pi (fun i ↦ if i ∈ s then (⊤ : Ideal (F i)) else ⊥),
            idealOfSupport_mem_nonTrivialIdeals F hs_ne hs_univ⟩
        have hsupp_I : idealSupport F I = s := by
          ext i
          rw [mem_idealSupport]
          simp only [I, Ideal.piOrderIso_apply]
          have hpi :
              (Ideal.pi (fun j ↦ if j ∈ s then (⊤ : Ideal (F j)) else ⊥)).map
                  (Pi.evalRingHom F i) =
                if i ∈ s then (⊤ : Ideal (F i)) else ⊥ :=
            congrFun
              (Ideal.piOrderIso.apply_symm_apply
                (fun j ↦ if j ∈ s then (⊤ : Ideal (F j)) else ⊥)) i
          rw [hpi]
          split_ifs with his
          · simp [his, top_ne_bot]
          · simp [his]
        exact ⟨I, hsupp_I.symm ▸ has, hsupp_I⟩
    have hcard_S₀ : S₀.card = 2 ^ (n - 1) - 1 := by
      rw [← Finset.card_image_of_injective S₀ (idealSupport_injective F), himg]
      simpa [Fintype.card_fin] using Finset.card_filter_mem_ne_univ a
    exact hcard_S₀ ▸ hS₀_ind.card_le_indepNum

/-- For `2 ≤ n` and `R ≃+* ((i : Fin n) → F i)` with each `F i` a field, the strong metric
dimension of `Ideal.intersectionGraph R` equals `2 ^ n - 2 ^ (n - 1) - 1`. -/
theorem dimprod22 {n : ℕ} (hn : 2 ≤ n) (F : Fin n → Type*) [∀ i, Field (F i)]
    (R : Type*) [CommRing R] (hR : Nonempty (R ≃+* ((i : Fin n) → F i))) :
    (Ideal.intersectionGraph R).strongMetricDim = 2 ^ n - 2 ^ (n - 1) - 1 := by
  classical
  obtain ⟨e⟩ := hR
  let T := (i : Fin n) → F i
  let f := Ideal.ringEquivIntersectionGraphCongr e
  have hfin_T : Finite (Ideal.nonTrivialIdeals T) := finite_nonTrivialIdeals_pi_field F
  have hfin_R : Finite (Ideal.nonTrivialIdeals R) := Finite.of_equiv _ f.symm.toEquiv
  have hft_R : Fintype (Ideal.nonTrivialIdeals R) := Fintype.ofFinite _
  have hcard_R : Fintype.card (Ideal.nonTrivialIdeals R) = 2 ^ n - 2 := by
    rw [Fintype.card_eq_nat_card, Nat.card_congr f.toEquiv,
      natCard_nonTrivialIdeals_pi_field hn F]
  rcases eq_or_lt_of_le hn with rfl | hn3
  · have hcard2 : Fintype.card (Ideal.nonTrivialIdeals R) = 2 := by simpa using hcard_R
    obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card (Ideal.nonTrivialIdeals R))
    have hle1 : (Ideal.intersectionGraph R).strongMetricDim ≤ 1 := by
      have hsr :
          (Ideal.intersectionGraph R).IsStrongResolvingSet
            (({v₀} : Finset (Ideal.nonTrivialIdeals R)) : Set (Ideal.nonTrivialIdeals R)) := by
        intro u v huv
        refine ⟨v₀, Finset.mem_singleton_self v₀, ?_⟩
        have huniv : ({u, v} : Finset (Ideal.nonTrivialIdeals R)) = Finset.univ :=
          Finset.eq_univ_of_card _ (by rw [Finset.card_pair huv, hcard2])
        have hv₀_mem : v₀ ∈ ({u, v} : Finset (Ideal.nonTrivialIdeals R)) :=
          huniv ▸ Finset.mem_univ v₀
        rcases Finset.mem_insert.mp hv₀_mem with rfl | hv₀_v
        · exact (Ideal.intersectionGraph R).stronglyResolves_self_left v₀ v
        · rw [Finset.mem_singleton.mp hv₀_v]
          exact (Ideal.intersectionGraph R).stronglyResolves_self_right u v
      simpa using (Ideal.intersectionGraph R).strongMetricDim_le_of_isStrongResolvingSet hsr
    have hge1 : 1 ≤ (Ideal.intersectionGraph R).strongMetricDim := by
      obtain ⟨W, hW_card, hW⟩ :=
        (Ideal.intersectionGraph R).exists_finset_card_eq_strongMetricDim
      have : Nonempty (Ideal.nonTrivialIdeals R) := ⟨v₀⟩
      have hne_pair : ∃ u v : Ideal.nonTrivialIdeals R, u ≠ v :=
        Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card (Ideal.nonTrivialIdeals R))
      obtain ⟨u, v, huv⟩ := hne_pair
      obtain ⟨w, hw, -⟩ := hW huv
      exact hW_card ▸ Finset.card_pos.mpr ⟨w, hw⟩
    have hsdim1 : (Ideal.intersectionGraph R).strongMetricDim = 1 := le_antisymm hle1 hge1
    simp [hsdim1]
  · have hconn_T : (Ideal.intersectionGraph T).Connected :=
      (Ideal.intersectionGraph_pi_connected_and_edist_le_two F (Or.inl (by simp; omega))).1
    have hconn_R : (Ideal.intersectionGraph R).Connected := by
      obtain ⟨u₀⟩ := hconn_T.nonempty
      refine @SimpleGraph.Connected.mk _ _ (fun u v ↦ ?_) ⟨f.symm u₀⟩
      obtain ⟨w⟩ := hconn_T (f u) (f v)
      exact ⟨(w.map f.symm.toHom).copy (f.symm_apply_apply u) (f.symm_apply_apply v)⟩
    have hoell :
        (Ideal.intersectionGraph R).strongMetricDim =
          (Ideal.intersectionGraph R).strongResolvingVertexGraph.vertexCoverNum.toNat :=
      oellermann_strongMetricDim hconn_R
    have hfin_srv : Finite (Ideal.intersectionGraph R).strongResolvingVertex := Subtype.finite
    have hft_srv : Fintype (Ideal.intersectionGraph R).strongResolvingVertex := Fintype.ofFinite _
    have hgallai := gallai_theorem (Ideal.intersectionGraph R).strongResolvingVertexGraph
    have hind := dimprod2 hn F R ⟨e⟩
    have hsrv_univ : (Ideal.intersectionGraph R).strongResolvingVertex = Set.univ :=
      lemma2g_vertex hn F R ⟨e⟩
    have hcard_srv :
        Fintype.card (Ideal.intersectionGraph R).strongResolvingVertex = 2 ^ n - 2 := by
      have heqv :
          (Ideal.intersectionGraph R).strongResolvingVertex ≃ Ideal.nonTrivialIdeals R :=
        (Equiv.subtypeEquivRight fun _ ↦ by rw [hsrv_univ]).trans
          (Equiv.Set.univ (Ideal.nonTrivialIdeals R))
      rw [Fintype.card_congr heqv, hcard_R]
    set p := 2 ^ (n - 1)
    have hp : 2 ≤ p := by
      calc
        2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hpow : 2 ^ n = 2 * p := by
      have hsplit : n = (n - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
      conv_lhs => rw [hsplit, pow_succ']
    omega

end ProductOfFieldsDimension

end Papers.arxiv_2309_13284
