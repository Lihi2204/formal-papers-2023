module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fritz Grimpen, Anastasios Stefanou,
   "Cofiltrations of spanning trees in multiparameter persistent homology", arXiv:2312.00235,
   https://arxiv.org/abs/2312.00235v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_00235.SpanningTrees

/-!
# Higher-Dimensional Spanning Complexes

This module formalizes Section 7 (`\label{sect:n-span}`, lines 1063–1136) and Section 1.5
(lines 143–145) of Fritz Grimpen and Anastasios Stefanou, *Cofiltrations of spanning trees in
multiparameter persistent homology* (`arXiv:2312.00235v1`, <https://arxiv.org/abs/2312.00235v1>).

## Main declarations

- **Higher-dimensional spanning complexes**:
  - `Papers.arxiv_2312_00235.IsNSpanningComplex`: predicate characterizing an `n`-spanning
    complex `A ≤ X` over a ring `k` via `A.skeleton (n - 1) = X.skeleton (n - 1)`, injectivity
    of `∂_n : C_n(A; k) → C_{n-1}(A; k)`, and `B_{n-1}(A; k) = B_{n-1}(X; k)`.
  - `Papers.arxiv_2312_00235.isHomologicalSpanningTree_iff_isNSpanningComplex_one`: equivalence
    between `1`-spanning complexes and homological spanning trees.
- **Cycle quotient isomorphism**:
  - `Papers.arxiv_2312_00235.nSpanningComplexCycleIso`,
    `Papers.arxiv_2312_00235.nSpanningComplexCycleIso_apply`: for every `n ≥ 1` and every
    `n`-spanning complex `A` of `X` over `k`, the quotient map
    `Z_n(X; k) ≃ₗ[k] C_n(X; k) ⧸ C_n(A; k)` sending `z ↦ z + C_n(A; k)` is a `k`-linear
    isomorphism.
  - `Papers.arxiv_2312_00235.not_nSpanningComplex_subcomplex_cycle_iso`: counterexample on the
    boundary of the `2`-simplex over `ℚ` showing that `Z_1(A; ℚ)` is not isomorphic to
    `C_1(X; ℚ) ⧸ C_1(A; ℚ)`.
- **Existence over fields**:
  - `Papers.arxiv_2312_00235.exists_nSpanningComplex_of_field`: over any field `k` and for
    every `n ≥ 1`, every simplicial complex `X` admits an `n`-spanning complex via Zorn's lemma.

## Source correspondence

* `arXiv:2312.00235v1` (`stp.tex`, Section 1.5, lines 143–145, and
  Section 7 `\label{sect:n-span}`, lines 1063–1136):
  - Definition 7.1 (`\label{def:n-span}`, lines 1070–1079): `IsNSpanningComplex`.
  - Remark 7.2 (lines 1083–1085): `isHomologicalSpanningTree_iff_isNSpanningComplex_one`.
  - Proposition 7.3 (`\label{prop:n-span-main}`, lines 1087–1101): `nSpanningComplexCycleIso`,
    `nSpanningComplexCycleIso_apply`, `not_nSpanningComplex_subcomplex_cycle_iso`.
  - Theorem 1.4 (lines 143–145) & Theorem 7.4 (`\label{thm:exist-n-span}`, lines 1103–1135):
    `exists_nSpanningComplex_of_field` (and `not_exists_twoSpanningComplex_over_int` in
    `Papers.arxiv_2312_00235.HigherSpanningCounterexample`).

## Formalization Notes

* **Misstated domain `Z_n(A)` vs. `Z_n(X)` in Proposition 7.3 (`\label{prop:n-span-main}`,
  lines 1087–1101 of `stp.tex`, `arXiv:2312.00235v1`)**: Proposition 7.3 writes the quotient map
  as `j : Z_n(A) → C_n(X, A)`, `z ↦ z + C_n(A)`. By Definition 7.1(ii),
  `∂_n : C_n(A) → C_{n-1}(A)` is injective so `Z_n(A) = 0` (and every `z ∈ Z_n(A) ⊆ C_n(A)` maps
  to `0` in `C_n(X, A)`), as witnessed by `not_nSpanningComplex_subcomplex_cycle_iso`. On the
  intended domain `Z_n(X)` matching Proposition 3.5, `nSpanningComplexCycleIso` proves the
  `k`-linear isomorphism `Z_n(X; k) ≃ₗ[k] C_n(X; k) ⧸ C_n(A; k)` for every `n ≥ 1`.
* **Existence of `n`-spanning complexes over PIDs vs. fields in Theorem 7.4
  (`\label{thm:exist-n-span}`, lines 1103–1135, and Section 1.5, lines 143–145 of `stp.tex`,
  `arXiv:2312.00235v1`)**: Line 1130 of the proof claims that a nonzero `n`-cycle `z = μ σ + c`
  in `A ∪ {σ}` has `μ ∈ {1, -1}` over the standing principal ideal domain `k` (line 163). Over
  `k = ℤ` and in dimension `n = 2`, torsion in `H_1` obstructs unit leading coefficients:
  `not_exists_twoSpanningComplex_over_int` on `rp2MooreComplex` (in
  `HigherSpanningCounterexample`) shows that `ℝP²_6 ∪_{S¹} M_3` admits no `2`-spanning complex
  over `ℤ`. Over any field (`[Field k]`), every nonzero `μ ∈ k` is invertible, and
  `exists_nSpanningComplex_of_field` proves existence for all `n ≥ 1`. Note also that `n = 0` is
  excluded by Definition 7.1's explicit `n > 0` guard (line 1072), since `skel_{n-1}(X)`,
  `∂_n : C_n(A) → C_{n-1}(A)`, and `B_{n-1}(X)` are defined only for `n ≥ 1` (while Theorems 1.4
  and 7.4 write `n ∈ ℕ` as shorthand for `n`-spanning complexes in the sense of Definition 7.1).
-/

public section

noncomputable section

namespace Papers.arxiv_2312_00235

open Finsupp PreAbstractSimplicialComplex

universe u v

section HigherSpanningDef

variable {V : Type u} [LinearOrder V]

/-- For `n > 0`, a subcomplex `A` of `X` is an `n`-spanning complex of `X` over `k` if:
1. `A ≤ X`,
2. `A.skeleton (n - 1) = X.skeleton (n - 1)`,
3. `∂_n : C_n(A; k) → C_{n-1}(A; k)` is injective (`Z_n(A; k) = 0`), and
4. `B_{n-1}(A; k) = B_{n-1}(X; k)` as submodules of `C_{n-1}(X; k)`. -/
structure IsNSpanningComplex (X : PreAbstractSimplicialComplex V) (k : Type v) [Ring k]
    (n : ℕ) (A : PreAbstractSimplicialComplex V) : Prop where
  /-- `A` is a subcomplex of `X`. -/
  le : A ≤ X
  /-- `A` and `X` have the same `(n - 1)`-skeleton. -/
  skeleton_pred_eq : A.skeleton (n - 1) = X.skeleton (n - 1)
  /-- The `n`-dimensional boundary operator `∂_n : C_n(A; k) → C_{n-1}(A; k)` is injective. -/
  boundary_injective : Function.Injective (simplicialBoundary A k (n - 1))
  /-- `B_{n-1}(A; k) = B_{n-1}(X; k)` inside `C_{n-1}(X; k)`. -/
  boundary_pred_range_eq :
    Submodule.map (subcomplexChainIncl le k (n - 1)) (boundarySubmodule A k (n - 1)) =
      boundarySubmodule X k (n - 1)

/-- For `n = 1`, `1`-spanning complexes coincide with homological spanning trees. -/
theorem isHomologicalSpanningTree_iff_isNSpanningComplex_one
    {X A : PreAbstractSimplicialComplex V} {k : Type v} [Ring k] :
    IsHomologicalSpanningTree X k A ↔ IsNSpanningComplex X k 1 A := by
  constructor
  · intro h
    refine ⟨h.le, ?_, h.boundary_one_injective, h.boundary_zero_range_eq⟩
    apply SetLike.ext
    intro σ
    simp only [PreAbstractSimplicialComplex.mem_skeleton]
    constructor
    · rintro ⟨hσA, hcard⟩
      exact ⟨h.le hσA, hcard⟩
    · rintro ⟨hσX, hcard⟩
      have hpos : 1 ≤ σ.card := Finset.card_pos.mpr (X.isRelLowerSet_faces hσX).1
      have hcard1 : σ.card = 1 := by omega
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hcard1
      exact ⟨(h.zero_simplices_eq v).mpr hσX, hcard⟩
  · intro h
    refine ⟨h.le, ?_, h.boundary_injective, h.boundary_pred_range_eq⟩
    intro v
    have hmem : ({v} : Finset V) ∈ A.skeleton 0 ↔ ({v} : Finset V) ∈ X.skeleton 0 := by
      rw [h.skeleton_pred_eq]
    simp only [PreAbstractSimplicialComplex.mem_skeleton, Finset.card_singleton, le_refl,
      and_true] at hmem
    exact hmem

/-- For any `n ≥ 1` and any `n`-spanning complex `A` of `X` over `k`, the quotient map
`j : Z_n(X; k) →ₗ[k] C_n(X; k) ⧸ C_n(A; k)` sending `z ↦ z + C_n(A; k)` is a `k`-linear
isomorphism. -/
@[expose] def nSpanningComplexCycleIso {X A : PreAbstractSimplicialComplex V}
    {k : Type v} [Ring k] : {n : ℕ} → (hn : 0 < n) → (hA : IsNSpanningComplex X k n A) →
    cycleSubmodule X k n ≃ₗ[k]
      (SimplicialChain X k n ⧸ subcomplexChainSubmodule hA.le k n)
  | 0, hn, _ => (Nat.not_lt_zero 0 hn).elim
  | m + 1, _, hA => by
    have hm : m + 1 - 1 = m := Nat.add_sub_cancel m 1
    let j : cycleSubmodule X k (m + 1) →ₗ[k]
        (SimplicialChain X k (m + 1) ⧸ subcomplexChainSubmodule hA.le k (m + 1)) :=
      (Submodule.mkQ (subcomplexChainSubmodule hA.le k (m + 1))).comp
        (cycleSubmodule X k (m + 1)).subtype
    refine LinearEquiv.ofBijective j ⟨?_, ?_⟩
    · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro z hz
      rw [LinearMap.mem_ker] at hz
      change Submodule.Quotient.mk z.1 =
        (0 : SimplicialChain X k (m + 1) ⧸ subcomplexChainSubmodule hA.le k (m + 1)) at hz
      rw [Submodule.Quotient.mk_eq_zero] at hz
      obtain ⟨a, ha⟩ := hz
      have hcomm := congrFun (congrArg DFunLike.coe
        (simplicialBoundary_comp_subcomplexChainIncl hA.le k m)) a
      have hz_ker : simplicialBoundary X k m z.1 = 0 := by
        have hmem : z.1 ∈ LinearMap.ker (simplicialBoundary X k m) := by
          rw [← cycleSubmodule_succ]
          exact z.2
        exact hmem
      rw [← ha] at hz_ker
      change (simplicialBoundary X k m ∘ₗ subcomplexChainIncl hA.le k (m + 1)) a = 0 at hz_ker
      rw [hcomm] at hz_ker
      have ha0 : simplicialBoundary A k m a = 0 :=
        subcomplexChainIncl_injective hA.le k m (hz_ker.trans (map_zero _).symm)
      have hinj : Function.Injective (simplicialBoundary A k m) := hm ▸ hA.boundary_injective
      have ha_zero : a = 0 := hinj (ha0.trans (map_zero _).symm)
      apply Subtype.ext
      rw [← ha, ha_zero, map_zero]
      rfl
    · rw [← LinearMap.range_eq_top, Submodule.eq_top_iff']
      intro q
      obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      have hbd : simplicialBoundary X k m c ∈ boundarySubmodule X k m := ⟨c, rfl⟩
      have hrange := hA.boundary_pred_range_eq
      rw [hm] at hrange
      rw [← hrange] at hbd
      obtain ⟨_, ⟨a, rfl⟩, ha⟩ := hbd
      have hcomm := congrFun (congrArg DFunLike.coe
        (simplicialBoundary_comp_subcomplexChainIncl hA.le k m)) a
      have hz_mem : c - subcomplexChainIncl hA.le k (m + 1) a ∈ cycleSubmodule X k (m + 1) := by
        rw [cycleSubmodule_succ, LinearMap.mem_ker, map_sub]
        change simplicialBoundary X k m c -
          (simplicialBoundary X k m ∘ₗ subcomplexChainIncl hA.le k (m + 1)) a = 0
        rw [hcomm, LinearMap.comp_apply, ha, sub_self]
      refine ⟨⟨c - subcomplexChainIncl hA.le k (m + 1) a, hz_mem⟩, ?_⟩
      change Submodule.Quotient.mk (c - subcomplexChainIncl hA.le k (m + 1) a) =
        Submodule.Quotient.mk c
      rw [Submodule.Quotient.eq]
      have hneg : -(subcomplexChainIncl hA.le k (m + 1) a) ∈
          subcomplexChainSubmodule hA.le k (m + 1) :=
        Submodule.neg_mem _ ⟨a, rfl⟩
      simpa [sub_eq_add_neg, add_comm] using hneg

/-- Evaluation of `nSpanningComplexCycleIso hn hA` on an `n`-cycle `z`. -/
@[simp]
lemma nSpanningComplexCycleIso_apply {X A : PreAbstractSimplicialComplex V}
    {k : Type v} [Ring k] {n : ℕ} (hn : 0 < n) (hA : IsNSpanningComplex X k n A)
    (z : cycleSubmodule X k n) :
    nSpanningComplexCycleIso hn hA z = Submodule.Quotient.mk z.1 := by
  cases n with
  | zero => exact (Nat.not_lt_zero 0 hn).elim
  | succ m => rfl

/-- For the boundary `X` of the `2`-simplex on `Fin 3`, `n = 1`, and `k = ℚ`, the subcomplex `A`
with edges `{0, 1}` and `{1, 2}` is a `1`-spanning complex of `X`, yet `Z_1(A; ℚ) = 0` while
`C_1(X; ℚ) ⧸ C_1(A; ℚ)` is nontrivial, so no `ℚ`-linear isomorphism
`Z_1(A; ℚ) ≃ₗ[ℚ] C_1(X; ℚ) ⧸ C_1(A; ℚ)` exists. -/
theorem not_nSpanningComplex_subcomplex_cycle_iso :
    ∃ (X A : PreAbstractSimplicialComplex (Fin 3)) (hA : IsNSpanningComplex X ℚ 1 A),
      IsEmpty (cycleSubmodule A ℚ 1 ≃ₗ[ℚ]
        (SimplicialChain X ℚ 1 ⧸ subcomplexChainSubmodule hA.le ℚ 1)) := by
  let X : PreAbstractSimplicialComplex (Fin 3) :=
    { faces := {σ : Finset (Fin 3) | σ.Nonempty ∧ σ.card ≤ 2}
      isRelLowerSet_faces := fun _ ⟨hne, hle⟩ ↦
        ⟨hne, fun _ hsub hη ↦ ⟨hη, (Finset.card_le_card hsub).trans hle⟩⟩ }
  let Afaces : Finset (Finset (Fin 3)) := {{0}, {1}, {2}, {0, 1}, {1, 2}}
  have hA_down : ∀ ρ ∈ Afaces, ρ.Nonempty ∧ ∀ η, η ⊆ ρ → η.Nonempty → η ∈ Afaces := by decide
  let A : PreAbstractSimplicialComplex (Fin 3) :=
    { faces := ↑Afaces
      isRelLowerSet_faces := fun {_} hρ ↦ hA_down _ (Finset.mem_coe.mp hρ) }
  have hAX_fin : ∀ σ ∈ Afaces, σ.Nonempty ∧ σ.card ≤ 2 := by decide
  have hAX : A ≤ X := fun σ hσ ↦ hAX_fin σ (Finset.mem_coe.mp hσ)
  have h0_eq : ∀ v : Fin 3, ({v} : Finset (Fin 3)) ∈ A ↔ ({v} : Finset (Fin 3)) ∈ X := by
    intro v
    change ({v} : Finset (Fin 3)) ∈ (↑Afaces : Set (Finset (Fin 3))) ↔
      ({v} : Finset (Fin 3)).Nonempty ∧ ({v} : Finset (Fin 3)).card ≤ 2
    rw [Finset.mem_coe]
    fin_cases v <;> decide
  have hemb_pair : ∀ (K : PreAbstractSimplicialComplex (Fin 3)) (a b : Fin 3) (hab : a < b)
      (e : K.Simplex 1) (he : e.1 = {a, b}),
      Simplex.vertexEmbedding e 0 = a ∧ Simplex.vertexEmbedding e 1 = b := by
    intro K a b hab e he
    have h01 : Simplex.vertexEmbedding e 0 < Simplex.vertexEmbedding e 1 :=
      (Simplex.vertexEmbedding e).strictMono (by decide)
    have h0m : Simplex.vertexEmbedding e 0 ∈ ({a, b} : Finset (Fin 3)) :=
      he ▸ Simplex.vertexEmbedding_mem e 0
    have h1m : Simplex.vertexEmbedding e 1 ∈ ({a, b} : Finset (Fin 3)) :=
      he ▸ Simplex.vertexEmbedding_mem e 1
    simp only [Finset.mem_insert, Finset.mem_singleton] at h0m h1m
    rcases h0m with h0 | h0 <;> rcases h1m with h1 | h1 <;> simp_all [lt_asymm hab]
  have hinjA : Function.Injective (simplicialBoundary A ℚ 0) := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have he01_mem : ({0, 1} : Finset (Fin 3)) ∈ A := by
      change ({0, 1} : Finset (Fin 3)) ∈ (↑Afaces : Set (Finset (Fin 3)))
      rw [Finset.mem_coe]; decide
    have he12_mem : ({1, 2} : Finset (Fin 3)) ∈ A := by
      change ({1, 2} : Finset (Fin 3)) ∈ (↑Afaces : Set (Finset (Fin 3)))
      rw [Finset.mem_coe]; decide
    let e01 : A.Simplex 1 := ⟨{0, 1}, ⟨he01_mem, by decide⟩⟩
    let e12 : A.Simplex 1 := ⟨{1, 2}, ⟨he12_mem, by decide⟩⟩
    have hc_sum : c = single e01 (c e01) + single e12 (c e12) := by
      ext e
      have he_cases : e = e01 ∨ e = e12 := by
        obtain ⟨σ, hσA, hcard⟩ := e
        change σ ∈ (↑Afaces : Set (Finset (Fin 3))) at hσA
        rw [Finset.mem_coe] at hσA
        have hmem : ∀ s ∈ Afaces, s.card = 2 → s = {0, 1} ∨ s = {1, 2} := by decide
        rcases hmem σ hσA hcard with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases he_cases with rfl | rfl <;>
        simp [e01, e12, show ({0, 1} : Finset (Fin 3)) ≠ {1, 2} by decide,
          show ({1, 2} : Finset (Fin 3)) ≠ {0, 1} by decide]
    obtain ⟨h01_0, h01_1⟩ := hemb_pair A 0 1 (by decide) e01 rfl
    obtain ⟨h12_0, h12_1⟩ := hemb_pair A 1 2 (by decide) e12 rfl
    have hs01 : single e01 (c e01) = c e01 • single e01 1 := by
      rw [smul_single, smul_eq_mul, mul_one]
    have hs12 : single e12 (c e12) = c e12 • single e12 1 := by
      rw [smul_single, smul_eq_mul, mul_one]
    rw [hc_sum, hs01, hs12, map_add, map_smul, map_smul, simplicialBoundary_zero_single,
      simplicialBoundary_zero_single] at hc
    have hcoeff0 := congrFun (congrArg DFunLike.coe hc)
      ⟨{0}, ⟨(h0_eq 0).mpr ⟨by decide, by decide⟩, by decide⟩⟩
    have hcoeff2 := congrFun (congrArg DFunLike.coe hc)
      ⟨{2}, ⟨(h0_eq 2).mpr ⟨by decide, by decide⟩, by decide⟩⟩
    simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.sub_apply, Finsupp.zero_apply,
      single_apply, Subtype.ext_iff, Simplex.face_zero_one_val, Simplex.face_one_one_val,
      h01_0, h01_1, h12_0, h12_1] at hcoeff0 hcoeff2
    simp only [show ({1} : Finset (Fin 3)) ≠ {0} by decide,
      show ({0} : Finset (Fin 3)) ≠ {2} by decide,
      show ({1} : Finset (Fin 3)) ≠ {2} by decide, ↓reduceIte] at hcoeff0 hcoeff2
    norm_num [e01, e12] at hcoeff0 hcoeff2
    rw [hc_sum, hcoeff0, hcoeff2]
    simp
  have hB0 : Submodule.map (subcomplexChainIncl hAX ℚ 0) (boundarySubmodule A ℚ 0) =
      boundarySubmodule X ℚ 0 := by
    apply le_antisymm
    · rintro _ ⟨_, ⟨d, rfl⟩, rfl⟩
      have hcomm := congrFun (congrArg DFunLike.coe
        (simplicialBoundary_comp_subcomplexChainIncl hAX ℚ 0)) d
      exact ⟨subcomplexChainIncl hAX ℚ 1 d, hcomm⟩
    · rintro _ ⟨d, rfl⟩
      have he01A : ({0, 1} : Finset (Fin 3)) ∈ A := by
        change ({0, 1} : Finset (Fin 3)) ∈ (↑Afaces : Set (Finset (Fin 3)))
        rw [Finset.mem_coe]; decide
      have he12A : ({1, 2} : Finset (Fin 3)) ∈ A := by
        change ({1, 2} : Finset (Fin 3)) ∈ (↑Afaces : Set (Finset (Fin 3)))
        rw [Finset.mem_coe]; decide
      let e01 : A.Simplex 1 := ⟨{0, 1}, ⟨he01A, by decide⟩⟩
      let e12 : A.Simplex 1 := ⟨{1, 2}, ⟨he12A, by decide⟩⟩
      let x01 : X.Simplex 1 := ⟨{0, 1}, ⟨⟨by decide, by decide⟩, by decide⟩⟩
      let x12 : X.Simplex 1 := ⟨{1, 2}, ⟨⟨by decide, by decide⟩, by decide⟩⟩
      let x02 : X.Simplex 1 := ⟨{0, 2}, ⟨⟨by decide, by decide⟩, by decide⟩⟩
      have hd_sum : d = single x01 (d x01) + single x12 (d x12) + single x02 (d x02) := by
        ext e
        have he_cases : e = x01 ∨ e = x12 ∨ e = x02 := by
          obtain ⟨σ, _, hcard⟩ := e
          have hmem : ∀ s : Finset (Fin 3), s.card = 2 →
              s = {0, 1} ∨ s = {1, 2} ∨ s = {0, 2} := by decide
          rcases hmem σ hcard with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        rcases he_cases with rfl | rfl | rfl <;>
          simp [x01, x12, x02, show ({0, 1} : Finset (Fin 3)) ≠ {1, 2} by decide,
            show ({1, 2} : Finset (Fin 3)) ≠ {0, 1} by decide,
            show ({0, 1} : Finset (Fin 3)) ≠ {0, 2} by decide,
            show ({0, 2} : Finset (Fin 3)) ≠ {0, 1} by decide,
            show ({1, 2} : Finset (Fin 3)) ≠ {0, 2} by decide,
            show ({0, 2} : Finset (Fin 3)) ≠ {1, 2} by decide]
      obtain ⟨hx01_0, hx01_1⟩ := hemb_pair X 0 1 (by decide) x01 rfl
      obtain ⟨hx12_0, hx12_1⟩ := hemb_pair X 1 2 (by decide) x12 rfl
      obtain ⟨hx02_0, hx02_1⟩ := hemb_pair X 0 2 (by decide) x02 rfl
      let dA : SimplicialChain A ℚ 1 := single e01 (d x01 + d x02) + single e12 (d x12 + d x02)
      refine ⟨simplicialBoundary A ℚ 0 dA, ⟨dA, rfl⟩, ?_⟩
      ext v
      have hcomm := congrFun (congrArg DFunLike.coe
        (simplicialBoundary_comp_subcomplexChainIncl hAX ℚ 0)) dA
      change ((subcomplexChainIncl hAX ℚ 0 ∘ₗ simplicialBoundary A ℚ 0) dA) v = _
      rw [← hcomm]
      have hincl : subcomplexChainIncl hAX ℚ 1 dA =
          (d x01 + d x02) • single x01 1 + (d x12 + d x02) • single x12 1 := by
        simp only [dA, map_add, subcomplexChainIncl_single, smul_single, smul_eq_mul, mul_one]
        rfl
      have hdx01 : single x01 (d x01) = d x01 • single x01 1 := by
        rw [smul_single, smul_eq_mul, mul_one]
      have hdx12 : single x12 (d x12) = d x12 • single x12 1 := by
        rw [smul_single, smul_eq_mul, mul_one]
      have hdx02 : single x02 (d x02) = d x02 • single x02 1 := by
        rw [smul_single, smul_eq_mul, mul_one]
      change (simplicialBoundary X ℚ 0 (subcomplexChainIncl hAX ℚ 1 dA)) v = _
      rw [hincl, hd_sum, hdx01, hdx12, hdx02]
      simp only [map_add, map_smul, simplicialBoundary_zero_single, Finsupp.add_apply,
        Finsupp.smul_apply, Finsupp.sub_apply, single_apply, Subtype.ext_iff,
        Simplex.face_zero_one_val, Simplex.face_one_one_val,
        hx01_0, hx01_1, hx12_0, hx12_1, hx02_0, hx02_1]
      obtain ⟨τ, _, hcard⟩ := v
      have hmem0 : ∀ s : Finset (Fin 3), s.card = 1 → s = {0} ∨ s = {1} ∨ s = {2} := by decide
      rcases hmem0 τ hcard with rfl | rfl | rfl <;>
        simp [x01, x12, x02, show ({0} : Finset (Fin 3)) ≠ {1} by decide,
          show ({1} : Finset (Fin 3)) ≠ {0} by decide,
          show ({0} : Finset (Fin 3)) ≠ {2} by decide,
          show ({2} : Finset (Fin 3)) ≠ {0} by decide,
          show ({1} : Finset (Fin 3)) ≠ {2} by decide,
          show ({2} : Finset (Fin 3)) ≠ {1} by decide,
          show ({0, 1} : Finset (Fin 3)) ≠ {1, 2} by decide,
          show ({1, 2} : Finset (Fin 3)) ≠ {0, 1} by decide,
          show ({0, 1} : Finset (Fin 3)) ≠ {0, 2} by decide,
          show ({0, 2} : Finset (Fin 3)) ≠ {0, 1} by decide,
          show ({1, 2} : Finset (Fin 3)) ≠ {0, 2} by decide,
          show ({0, 2} : Finset (Fin 3)) ≠ {1, 2} by decide]; ring
  have htree : IsHomologicalSpanningTree X ℚ A := ⟨hAX, h0_eq, hinjA, hB0⟩
  have hA : IsNSpanningComplex X ℚ 1 A :=
    isHomologicalSpanningTree_iff_isNSpanningComplex_one.mp htree
  refine ⟨X, A, hA, ⟨fun e ↦ ?_⟩⟩
  have hsubA : Subsingleton (cycleSubmodule A ℚ 1) := by
    refine ⟨fun a b ↦ Subtype.ext ?_⟩
    have ha : simplicialBoundary A ℚ 0 a.1 = 0 := a.2
    have hb : simplicialBoundary A ℚ 0 b.1 = 0 := b.2
    exact hinjA (ha.trans hb.symm)
  let x02 : X.Simplex 1 := ⟨{0, 2}, ⟨⟨by decide, by decide⟩, by decide⟩⟩
  let q0 : SimplicialChain X ℚ 1 ⧸ subcomplexChainSubmodule hA.le ℚ 1 :=
    Submodule.Quotient.mk (single x02 1)
  have hq0_ne : q0 ≠ 0 := by
    intro h0
    rw [Submodule.Quotient.mk_eq_zero] at h0
    obtain ⟨c, hc⟩ := h0
    have hcoeff := congrFun (congrArg DFunLike.coe hc) x02
    have hnotA : x02.1 ∉ A := by
      change ({0, 2} : Finset (Fin 3)) ∉ (↑Afaces : Set (Finset (Fin 3)))
      rw [Finset.mem_coe]; decide
    rw [subcomplexChainIncl_apply_of_notMem hA.le ℚ c hnotA] at hcoeff
    simp at hcoeff
  have heq : q0 = 0 := by
    rw [← e.apply_symm_apply q0, Subsingleton.elim (e.symm q0) 0, map_zero]
  exact hq0_ne heq

end HigherSpanningDef

section ExistenceOverField

variable {V : Type u} [LinearOrder V]

/-- Theorem 7.4 (`\label{thm:exist-n-span}`, over a field): Over any field `k` and for every
`n ≥ 1`, every simplicial complex `X` admits an `n`-spanning complex. -/
theorem exists_nSpanningComplex_of_field (X : PreAbstractSimplicialComplex V) (k : Type v) [Field k]
    {n : ℕ} (hn : 0 < n) :
    ∃ A : PreAbstractSimplicialComplex V, IsNSpanningComplex X k n A := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let 𝒜 : Set (PreAbstractSimplicialComplex V) :=
    { A | A ≤ X ∧ A.skeleton m = X.skeleton m ∧ Function.Injective (simplicialBoundary A k m) }
  have hskel_mem : X.skeleton m ∈ 𝒜 := by
    refine ⟨PreAbstractSimplicialComplex.skeleton_le X m,
      (PreAbstractSimplicialComplex.skeleton_skeleton X m m).trans (by simp), ?_⟩
    have : IsEmpty ((X.skeleton m).Simplex (m + 1)) := ⟨fun σ ↦ by
      have hle := (PreAbstractSimplicialComplex.mem_skeleton.mp σ.2.1).2
      have hcard := σ.2.2
      omega⟩
    exact Function.injective_of_subsingleton _
  obtain ⟨A, hA_mem, hA_max⟩ := zorn_le₀ 𝒜 (by
    intro C hC_sub hC_chain
    by_cases hC_ne : C.Nonempty
    · let U : PreAbstractSimplicialComplex V :=
        { faces := ⋃ B ∈ C, B.faces
          isRelLowerSet_faces := by
            intro ρ hρ
            simp only [Set.mem_iUnion, exists_prop] at hρ
            obtain ⟨B, hBC, hρB⟩ := hρ
            refine ⟨(B.isRelLowerSet_faces hρB).1, fun η hηρ hη_ne ↦ ?_⟩
            simp only [Set.mem_iUnion, exists_prop]
            exact ⟨B, hBC, B.isRelLowerSet_faces.mem_of_le hρB hηρ hη_ne⟩ }
      have hBU : ∀ B ∈ C, B ≤ U := by
        intro B hBC σ hσB
        simp only [U, Set.mem_iUnion, exists_prop]
        exact ⟨B, hBC, hσB⟩
      have hUX : U ≤ X := by
        intro σ hσU
        simp only [U, Set.mem_iUnion, exists_prop] at hσU
        obtain ⟨B, hBC, hσB⟩ := hσU
        exact (hC_sub hBC).1 hσB
      have hU_skel : U.skeleton m = X.skeleton m := by
        obtain ⟨B₀, hB₀C⟩ := hC_ne
        apply le_antisymm (PreAbstractSimplicialComplex.skeleton_mono hUX le_rfl)
        rw [← (hC_sub hB₀C).2.1]
        exact PreAbstractSimplicialComplex.skeleton_mono (hBU B₀ hB₀C) le_rfl
      have hU_inj : Function.Injective (simplicialBoundary U k m) := by
        rw [injective_iff_map_eq_zero]
        intro z hz
        have hfin_cover : ∀ s : Finset (U.Simplex (m + 1)),
            ∃ B ∈ C, ∀ σ ∈ s, σ.1 ∈ B := by
          intro s
          classical
          induction s using Finset.induction_on with
          | empty =>
            obtain ⟨B₀, hB₀C⟩ := hC_ne
            exact ⟨B₀, hB₀C, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
          | @insert a s' _ ih =>
            obtain ⟨B₁, hB₁C, hB₁⟩ := ih
            have haU : (↑a : Finset V) ∈ ⋃ B ∈ C, B.faces := a.2.1
            simp only [Set.mem_iUnion, exists_prop] at haU
            obtain ⟨B₂, hB₂C, haB₂⟩ := haU
            by_cases h12 : B₁ = B₂
            · subst h12
              refine ⟨B₁, hB₁C, fun σ hσ ↦ ?_⟩
              rcases Finset.mem_insert.mp hσ with rfl | hσ'
              · exact haB₂
              · exact hB₁ σ hσ'
            · rcases hC_chain hB₁C hB₂C h12 with hle12 | hle21
              · refine ⟨B₂, hB₂C, fun σ hσ ↦ ?_⟩
                rcases Finset.mem_insert.mp hσ with rfl | hσ'
                · exact haB₂
                · exact hle12 (hB₁ σ hσ')
              · refine ⟨B₁, hB₁C, fun σ hσ ↦ ?_⟩
                rcases Finset.mem_insert.mp hσ with rfl | hσ'
                · exact hle21 haB₂
                · exact hB₁ σ hσ'
        obtain ⟨B, hBC, hB_supp⟩ := hfin_cover z.support
        have hBU' : B ≤ U := hBU B hBC
        let embB : B.Simplex (m + 1) → U.Simplex (m + 1) :=
          fun τ ↦ ⟨τ.1, ⟨hBU' τ.2.1, τ.2.2⟩⟩
        have hembB_inj : Function.Injective embB :=
          fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : U.Simplex (m + 1) → Finset V) h)
        let fB : B.Simplex (m + 1) → k := fun τ ↦ z (embB τ)
        have hsuppB : (Function.support fB).Finite := by
          refine ((Finset.finite_toSet z.support).preimage hembB_inj.injOn).subset ?_
          intro τ hτ
          simp only [Function.mem_support, ne_eq, fB] at hτ
          exact Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr hτ)
        let zB : SimplicialChain B k (m + 1) := Finsupp.ofSupportFinite fB hsuppB
        have hincl_zB : subcomplexChainIncl hBU' k (m + 1) zB = z := by
          ext σ
          by_cases hσB : σ.1 ∈ B
          · have h1 := subcomplexChainIncl_apply_of_mem hBU' k zB ⟨σ.1, ⟨hσB, σ.2.2⟩⟩
            have heq1 :
                PreAbstractSimplicialComplex.Simplex.mapOfLE hBU' ⟨σ.1, ⟨hσB, σ.2.2⟩⟩ = σ :=
              Subtype.ext rfl
            rw [heq1] at h1
            rw [h1]
            simp [zB, fB, embB]
          · rw [subcomplexChainIncl_apply_of_notMem hBU' k zB hσB]
            by_contra hne
            exact hσB (hB_supp σ (Finsupp.mem_support_iff.mpr (Ne.symm hne)))
        have hcomm := congrFun (congrArg DFunLike.coe
          (simplicialBoundary_comp_subcomplexChainIncl hBU' k m)) zB
        have hbdB : simplicialBoundary B k m zB = 0 := by
          apply subcomplexChainIncl_injective hBU' k m
          change (subcomplexChainIncl hBU' k m ∘ₗ simplicialBoundary B k m) zB = _
          rw [← hcomm, LinearMap.comp_apply, hincl_zB, hz, map_zero]
        have hzB0 : zB = 0 := (hC_sub hBC).2.2 (hbdB.trans (map_zero _).symm)
        rw [← hincl_zB, hzB0, map_zero]
      exact ⟨U, ⟨hUX, hU_skel, hU_inj⟩, hBU⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hC_ne
      subst hC_ne
      exact ⟨X.skeleton m, hskel_mem, fun _ h ↦ h.elim⟩)
  obtain ⟨hAX, hA_skel, hA_inj⟩ := hA_mem
  refine ⟨A, hAX, by simpa using hA_skel, by simpa using hA_inj, ?_⟩
  rw [Nat.succ_sub_one]
  apply le_antisymm
  · rintro _ ⟨_, ⟨d, rfl⟩, rfl⟩
    have hcomm := congrFun (congrArg DFunLike.coe
      (simplicialBoundary_comp_subcomplexChainIncl hAX k m)) d
    exact ⟨subcomplexChainIncl hAX k (m + 1) d, hcomm⟩
  · rintro _ ⟨d, rfl⟩
    have hd_sum : d = ∑ σ ∈ d.support, single σ (d σ) := (Finsupp.sum_single d).symm
    rw [hd_sum, map_sum]
    refine Submodule.sum_mem _ fun σ _ ↦ ?_
    have hsingle_mem :
        simplicialBoundary X k m (single σ 1) ∈
          Submodule.map (subcomplexChainIncl hAX k m) (boundarySubmodule A k m) →
        simplicialBoundary X k m (single σ (d σ)) ∈
          Submodule.map (subcomplexChainIncl hAX k m) (boundarySubmodule A k m) := by
      rintro ⟨_, ⟨c₀, rfl⟩, hc₀⟩
      refine ⟨simplicialBoundary A k m (d σ • c₀), ⟨d σ • c₀, rfl⟩, ?_⟩
      have hsmul : single σ (d σ) = d σ • single σ 1 := by
        rw [smul_single, smul_eq_mul, mul_one]
      rw [hsmul, map_smul, map_smul, map_smul, hc₀]
    apply hsingle_mem
    by_cases hσA : σ.1 ∈ A
    · let σA : A.Simplex (m + 1) := ⟨σ.1, ⟨hσA, σ.2.2⟩⟩
      refine ⟨simplicialBoundary A k m (single σA 1), ⟨single σA 1, rfl⟩, ?_⟩
      have hcomm := congrFun (congrArg DFunLike.coe
        (simplicialBoundary_comp_subcomplexChainIncl hAX k m)) (single σA 1)
      simp only [LinearMap.comp_apply, subcomplexChainIncl_single] at hcomm
      have hmap : Simplex.mapOfLE hAX σA = σ := Subtype.ext rfl
      rw [hmap] at hcomm
      exact hcomm.symm
    · let A' : PreAbstractSimplicialComplex V :=
        { faces := A.faces ∪ {σ.1}
          isRelLowerSet_faces := by
            intro ρ hρ
            rcases hρ with hρA | rfl
            · refine ⟨(A.isRelLowerSet_faces hρA).1, fun η hηρ hη_ne ↦ ?_⟩
              exact Or.inl (A.isRelLowerSet_faces.mem_of_le hρA hηρ hη_ne)
            · refine ⟨(X.isRelLowerSet_faces σ.2.1).1, fun η hησ hη_ne ↦ ?_⟩
              by_cases heq : η = σ.1
              · exact Or.inr heq
              · apply Or.inl
                have hlt : η.card < σ.1.card :=
                  Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hησ, heq⟩)
                have hσ_card := σ.2.2
                have hη_skel : η ∈ X.skeleton m :=
                  PreAbstractSimplicialComplex.mem_skeleton.mpr
                    ⟨X.isRelLowerSet_faces.mem_of_le σ.2.1 hησ hη_ne, by omega⟩
                rw [← hA_skel] at hη_skel
                exact (PreAbstractSimplicialComplex.mem_skeleton.mp hη_skel).1 }
      have hAA' : A ≤ A' := fun _ h ↦ Or.inl h
      have hA'X : A' ≤ X := by
        intro ρ hρ
        rcases hρ with hρA | rfl
        · exact hAX hρA
        · exact σ.2.1
      have hA'_skel : A'.skeleton m = X.skeleton m := by
        apply le_antisymm (PreAbstractSimplicialComplex.skeleton_mono hA'X le_rfl)
        rw [← hA_skel]
        exact PreAbstractSimplicialComplex.skeleton_mono hAA' le_rfl
      have hnot_inj : ¬ Function.Injective (simplicialBoundary A' k m) := by
        intro hinj'
        have hA'_eq : A' = A := le_antisymm (hA_max ⟨hA'X, hA'_skel, hinj'⟩ hAA') hAA'
        have : σ.1 ∈ A := by
          rw [← hA'_eq]
          exact Or.inr rfl
        exact hσA this
      rw [injective_iff_map_eq_zero, not_forall] at hnot_inj
      obtain ⟨z', hz'⟩ := hnot_inj
      rw [not_imp] at hz'
      obtain ⟨hz'_bd, hz'_ne⟩ := hz'
      let σ' : A'.Simplex (m + 1) := ⟨σ.1, ⟨Or.inr rfl, σ.2.2⟩⟩
      let μ : k := z' σ'
      classical
      let embA : A.Simplex (m + 1) → A'.Simplex (m + 1) :=
        fun τ ↦ ⟨τ.1, ⟨Or.inl τ.2.1, τ.2.2⟩⟩
      have hembA_inj : Function.Injective embA :=
        fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : A'.Simplex (m + 1) → Finset V) h)
      let fA : A.Simplex (m + 1) → k := fun τ ↦ z' (embA τ)
      have hsuppA : fA.support.Finite := by
        refine ((Finset.finite_toSet z'.support).preimage hembA_inj.injOn).subset ?_
        intro τ hτ
        simp only [Function.mem_support, ne_eq, fA] at hτ
        exact Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr hτ)
      let c : SimplicialChain A k (m + 1) := Finsupp.ofSupportFinite fA hsuppA
      have hz'_decomp : z' = single σ' μ + subcomplexChainIncl hAA' k (m + 1) c := by
        ext τ
        by_cases hτσ : τ = σ'
        · subst hτσ
          have hσ'_notMem : ((σ' : A'.Simplex (m + 1)) : Finset V) ∉ A := hσA
          rw [Finsupp.add_apply, subcomplexChainIncl_apply_of_notMem hAA' k c hσ'_notMem,
            single_eq_same, add_zero]
        · have hne_val : τ.1 ≠ σ.1 := fun h ↦ hτσ (Subtype.ext h)
          have hτA : τ.1 ∈ A := (τ.2.1).resolve_right hne_val
          have h1 := subcomplexChainIncl_apply_of_mem hAA' k c ⟨τ.1, ⟨hτA, τ.2.2⟩⟩
          have heq1 : Simplex.mapOfLE hAA' ⟨τ.1, ⟨hτA, τ.2.2⟩⟩ = τ := Subtype.ext rfl
          rw [heq1] at h1
          simp [h1, c, fA, embA, Ne.symm hτσ]
      have hμ_ne : μ ≠ 0 := by
        intro hμ0
        rw [hz'_decomp, hμ0, single_zero, zero_add] at hz'_bd
        have hcomm := congrFun (congrArg DFunLike.coe
          (simplicialBoundary_comp_subcomplexChainIncl hAA' k m)) c
        have hbd_c : simplicialBoundary A k m c = 0 :=
          subcomplexChainIncl_injective hAA' k m (hcomm.symm.trans hz'_bd)
        have hc0 : c = 0 := hA_inj (hbd_c.trans (map_zero _).symm)
        apply hz'_ne
        rw [hz'_decomp, hμ0, hc0, single_zero, map_zero, add_zero]
      let cScaled : SimplicialChain A k (m + 1) := (-μ⁻¹) • c
      refine ⟨simplicialBoundary A k m cScaled, ⟨cScaled, rfl⟩, ?_⟩
      have hcommA := congrFun (congrArg DFunLike.coe
        (simplicialBoundary_comp_subcomplexChainIncl hAX k m)) cScaled
      have hcommA' := congrFun (congrArg DFunLike.coe
        (simplicialBoundary_comp_subcomplexChainIncl hA'X k m)) z'
      change (subcomplexChainIncl hAX k m ∘ₗ simplicialBoundary A k m) cScaled = _
      rw [← hcommA]
      have hbd_X : simplicialBoundary X k m (subcomplexChainIncl hA'X k (m + 1) z') = 0 := by
        change (simplicialBoundary X k m ∘ₗ subcomplexChainIncl hA'X k (m + 1)) z' = 0
        rw [hcommA']
        simp only [LinearMap.comp_apply, hz'_bd, map_zero]
      have hcomp_c := congrFun (congrArg DFunLike.coe
        (subcomplexChainIncl_trans hAA' hA'X k (m + 1))) c
      rw [hz'_decomp, map_add, map_add, subcomplexChainIncl_single] at hbd_X
      change simplicialBoundary X k m (single (Simplex.mapOfLE hA'X σ') μ) +
        simplicialBoundary X k m
          ((subcomplexChainIncl hA'X k (m + 1) ∘ₗ subcomplexChainIncl hAA' k (m + 1)) c) = 0
        at hbd_X
      rw [hcomp_c] at hbd_X
      have hmap_σ : Simplex.mapOfLE hA'X σ' = σ := Subtype.ext rfl
      rw [hmap_σ] at hbd_X
      have hsingle_μ : single σ μ = μ • single σ 1 := by
        rw [smul_single, smul_eq_mul, mul_one]
      rw [hsingle_μ, map_smul, add_eq_zero_iff_eq_neg] at hbd_X
      have hinv := congrArg ((-μ⁻¹) • ·) hbd_X
      rw [smul_smul, neg_mul, inv_mul_cancel₀ hμ_ne, neg_one_smul, smul_neg, neg_inj] at hinv
      dsimp only [cScaled]
      rw [map_smul]
      exact hinv.symm

end ExistenceOverField

end Papers.arxiv_2312_00235
