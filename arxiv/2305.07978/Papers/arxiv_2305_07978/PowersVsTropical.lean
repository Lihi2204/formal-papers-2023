module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Silvia Noschese and Lothar Reichel, "Network analysis with the aid of the path length matrix",
arXiv:2305.07978 (staged 2023-05-13), https://arxiv.org/abs/2305.07978. Original paper
copyright (c) 2023 Silvia Noschese and Lothar Reichel, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements,
algorithms, and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2305_07978.MinPlusPathLength
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

import Papers.arxiv_2305_07978.BellmanFordAndGraphDist
import Mathlib.Analysis.Matrix.Normed

/-!
# Powers versus Tropical Powers, Modified Matrix Exponential, and Communicability

This module formalizes the core theory of Section 2 ("Powers versus tropical powers") of Silvia
Noschese and Lothar Reichel, *Network analysis with the aid of the path length matrix*
(`arXiv:2305.07978v1`):

1. **Modified matrix exponential and communicability** (`modifiedExp`):
   defining `\exp_0(A) := \exp(A) - I`, establishing its power series without the `k = 0` term,
   entrywise series representation, coefficient nonnegativity and antitonicity
   (`0 ≤ c_{k+1} ≤ c_k` for `k ≥ 1`), transposition, symmetry preservation, nonnegativity for
   nonnegative weight matrices, and strict positivity of communicability between distinct
   reachable vertices of a simple graph.
2. **Walk counting and weighted walk-product expansion**:
   real-valued walk counting `adjMatrix_real_pow_apply_eq_card_walk`, the general weighted
   walk-product formula `pow_apply_eq_sum_fin_walk` for arbitrary real matrices, and the
   `TauCeti.ArrowWalk` weight-product bridge `pow_apply_eq_sum_arrowWalkProd` for nonnegative
   matrices and simple weight matrices.
3. **First positive power versus tropical stabilization**
   (`pathLengthMatrix_of_least_pos_adjMatrix_pow`): if `kHat` is the least positive integer power
   such that `(G.adjMatrix ℝ ^ kHat) i j = p > 0` for distinct vertices `i ≠ j`, then
   `pathLengthMatrix (G.adjMatrix ℝ) h i j = ⊤` for `h < kHat`,
   `pathLengthMatrix (G.adjMatrix ℝ) h i j = kHat` for `h ≥ kHat`, `G.dist i j = kHat`, and `p` is
   the exact number of shortest paths connecting `i` and `j`.

## Main declarations

- `modifiedExp`, `modifiedExp_def`, `hasSum_modifiedExp`, `hasSum_modifiedExp_apply`,
  `summable_modifiedExp_apply`, `modifiedExp_apply_eq_tsum`, `modifiedExp_transpose`,
  `isSymm_modifiedExp`, `modifiedExp_nonneg`, `modifiedExp_coeff_nonneg_and_antitone`
- `arrowWalkProd`, `arrowWalkProd_nil`, `arrowWalkProd_cons`, `arrowWalkProd_comp`,
  `arrowWalkProd_pos`, `arrowWalkProd_adjMatrix`
- `pow_apply_eq_sum_fin_walk`, `arrowWalkLengthEquivFin`, `arrowWalkLengthEquivFin_apply`,
  `fintypeSetArrowWalkLength`, `pow_apply_eq_sum_arrowWalkProd`,
  `IsSimpleWeightMatrix.pow_apply_eq_sum_arrowWalkProd`
- `adjMatrix_real_pow_apply_eq_card_walk`, `modifiedExp_adjMatrix_apply_eq_tsum`,
  `modifiedExp_adjMatrix_pos_of_reachable`, `pathLengthMatrix_of_least_pos_adjMatrix_pow`

## Source correspondence

- `main.tex` (`\label{s2}`, lines 285–343 and 449–452):
  - Walk counting (lines 287–289): `adjMatrix_real_pow_apply_eq_card_walk`.
  - Modified matrix exponential `\exp_0(A)`, coefficient monotonicity, and communicability
    (lines 292–319): `modifiedExp`, `hasSum_modifiedExp`, `modifiedExp_apply_eq_tsum`,
    `modifiedExp_transpose`, `isSymm_modifiedExp`, `modifiedExp_nonneg`,
    `modifiedExp_coeff_nonneg_and_antitone`, `modifiedExp_adjMatrix_pos_of_reachable`.
  - Proposition 1 `\label{fnnz}` (lines 331–343):
    `pathLengthMatrix_of_least_pos_adjMatrix_pow`.
  - Weighted walk-product interpretation in Remark 2 (lines 449–452):
    `pow_apply_eq_sum_fin_walk`, `arrowWalkProd`, `pow_apply_eq_sum_arrowWalkProd`,
    `IsSimpleWeightMatrix.pow_apply_eq_sum_arrowWalkProd`.

## Formalization Notes

- Lines 331–343 omit the hypothesis `i ≠ j`. For `i = j` at a non-isolated
  vertex, `(G.adjMatrix ℝ ^ 1) i i = 0` and `(G.adjMatrix ℝ ^ 2) i i = G.degree i > 0` give
  `kHat = 2`, whereas `G.dist i i = 0 ≠ 2` and `pathLengthMatrix (G.adjMatrix ℝ) h i i = 0` for
  all `h`. `pathLengthMatrix_of_least_pos_adjMatrix_pow` supplies `hij : i ≠ j`, from which
  `1 ≤ kHat` and `kHat < Fintype.card V` follow automatically and are proved in the conclusion.
-/

public section

namespace Papers.arxiv_2305_07978

open Matrix SimpleGraph

/-! ### Modified matrix exponential and communicability -/

/-- The Maclaurin coefficients `c_k = 1 / k!` of the modified matrix exponential satisfy
`0 ≤ c_{k+1} ≤ c_k` for all `k ≥ 1`. -/
theorem modifiedExp_coeff_nonneg_and_antitone {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ ((k + 1).factorial : ℝ)⁻¹ ∧ ((k + 1).factorial : ℝ)⁻¹ ≤ (k.factorial : ℝ)⁻¹ := by
  refine ⟨by positivity, inv_anti₀ (by positivity) ?_⟩
  have hk1 : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.le_succ_of_le hk
  rw [Nat.factorial_succ, Nat.cast_mul]
  exact le_mul_of_one_le_left (by positivity) hk1

section ModifiedExp

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The modified matrix exponential `\exp_0(A) := \exp(A) - I`. -/
noncomputable def modifiedExp (A : Matrix V V ℝ) : Matrix V V ℝ := NormedSpace.exp A - 1

/-- Definitional unfolding of `modifiedExp`. -/
theorem modifiedExp_def (A : Matrix V V ℝ) : modifiedExp A = NormedSpace.exp A - 1 := by rfl

/-- HasSum expansion of `modifiedExp A` starting from `k = 1`, indexing by `k + 1`. -/
theorem hasSum_modifiedExp (A : Matrix V V ℝ) :
    HasSum (fun k : ℕ ↦ ((k + 1).factorial : ℝ)⁻¹ • A ^ (k + 1)) (modifiedExp A) := by
  have hexp : HasSum (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ • A ^ n) (NormedSpace.exp A) := by
    open scoped Matrix.Norms.Operator in
    exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A
  have hs := (hasSum_nat_add_iff' (G := Matrix V V ℝ) 1
    (f := fun n ↦ (n.factorial : ℝ)⁻¹ • A ^ n)).2 hexp
  simpa [modifiedExp_def, Finset.sum_range_one] using hs

/-- Entrywise `HasSum` expansion of `modifiedExp A`. -/
theorem hasSum_modifiedExp_apply (A : Matrix V V ℝ) (i j : V) :
    HasSum (fun k : ℕ ↦ ((k + 1).factorial : ℝ)⁻¹ * (A ^ (k + 1)) i j) (modifiedExp A i j) := by
  have h : HasSum (fun k : ℕ ↦ fun r c ↦ (((k + 1).factorial : ℝ)⁻¹ • A ^ (k + 1)) r c)
      (fun r c ↦ modifiedExp A r c) := hasSum_modifiedExp A
  simpa [smul_eq_mul] using Pi.hasSum.mp (Pi.hasSum.mp h i) j

/-- Summability of the entrywise series for `modifiedExp A`. -/
theorem summable_modifiedExp_apply (A : Matrix V V ℝ) (i j : V) :
    Summable fun k : ℕ ↦ ((k + 1).factorial : ℝ)⁻¹ * (A ^ (k + 1)) i j :=
  (hasSum_modifiedExp_apply A i j).summable

/-- Entrywise infinite-series formula for `modifiedExp A` (communicability for `i ≠ j`). -/
theorem modifiedExp_apply_eq_tsum (A : Matrix V V ℝ) (i j : V) :
    modifiedExp A i j = ∑' k : ℕ, ((k + 1).factorial : ℝ)⁻¹ * (A ^ (k + 1)) i j :=
  (hasSum_modifiedExp_apply A i j).tsum_eq.symm

/-- Transposition commutes with `modifiedExp`. -/
@[simp] theorem modifiedExp_transpose (A : Matrix V V ℝ) :
    modifiedExp Aᵀ = (modifiedExp A)ᵀ := by simp [modifiedExp_def, Matrix.exp_transpose]

/-- The modified matrix exponential of a symmetric matrix is symmetric. -/
theorem isSymm_modifiedExp {A : Matrix V V ℝ} (hA : A.IsSymm) : (modifiedExp A).IsSymm := by
  rw [Matrix.IsSymm, ← modifiedExp_transpose, hA]

/-- Every entry of `modifiedExp A` is nonnegative when every entry of `A` is nonnegative. -/
theorem modifiedExp_nonneg {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j) (i j : V) :
    0 ≤ modifiedExp A i j := by
  rw [modifiedExp_apply_eq_tsum]
  exact tsum_nonneg fun k ↦ mul_nonneg (by positivity) (Matrix.pow_apply_nonneg hA (k + 1) i j)

end ModifiedExp

/-! ### Directed walk weight products -/

section ArrowWalkProd

variable {V : Type*}

/-- Edge-weight product along a directed walk in `A.supportDigraph`. -/
def arrowWalkProd (A : Matrix V V ℝ) {u : V} :
    ∀ {v : V}, TauCeti.ArrowWalk A.supportDigraph.AdjHom u v → ℝ
  | _, @Quiver.Path.nil _ .(_) _ => 1
  | _, @Quiver.Path.cons _ .(_) _ x y p _ => arrowWalkProd A p * A x y

/-- The empty directed walk has weight product `1`. -/
@[simp, grind =]
theorem arrowWalkProd_nil (A : Matrix V V ℝ) (u : V) :
    arrowWalkProd A (TauCeti.ArrowWalk.nil u) = 1 := by rfl

/-- Extending a directed walk by one arc multiplies its weight product by that arc's weight. -/
@[simp, grind =]
theorem arrowWalkProd_cons (A : Matrix V V ℝ) {u x y : V}
    (p : TauCeti.ArrowWalk A.supportDigraph.AdjHom u x) (e : A.supportDigraph.AdjHom x y) :
    arrowWalkProd A (p.cons e) = arrowWalkProd A p * A x y := by rfl

/-- Concatenating directed walks multiplies their weight products. -/
theorem arrowWalkProd_comp (A : Matrix V V ℝ) {u v w : V}
    (p : TauCeti.ArrowWalk A.supportDigraph.AdjHom u v)
    (q : TauCeti.ArrowWalk A.supportDigraph.AdjHom v w) :
    arrowWalkProd A (p.comp q) = arrowWalkProd A p * arrowWalkProd A q := by
  induction q with
  | nil => simp [TauCeti.ArrowWalk.comp]
  | @cons x y q e ih =>
    change arrowWalkProd A (TauCeti.ArrowWalk.cons (p.comp q) e) =
      arrowWalkProd A p * arrowWalkProd A (TauCeti.ArrowWalk.cons q e)
    rw [arrowWalkProd_cons, arrowWalkProd_cons, ih, mul_assoc]

/-- Every directed walk in `A.supportDigraph` has strictly positive weight product. -/
theorem arrowWalkProd_pos (A : Matrix V V ℝ) {u v : V}
    (p : TauCeti.ArrowWalk A.supportDigraph.AdjHom u v) : 0 < arrowWalkProd A p := by
  induction p with
  | nil => simp
  | @cons x y p e ih => rw [arrowWalkProd_cons]; exact mul_pos ih e.down

/-- In the unweighted adjacency matrix `G.adjMatrix ℝ`, every directed walk has weight product
`1`. -/
theorem arrowWalkProd_adjMatrix (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V}
    (p : TauCeti.ArrowWalk (G.adjMatrix ℝ).supportDigraph.AdjHom u v) :
    arrowWalkProd (G.adjMatrix ℝ) p = 1 := by
  induction p with
  | nil => simp
  | @cons x y p e ih =>
    have hadj : G.Adj x y := by
      have hpos : 0 < (G.adjMatrix ℝ) x y := e.down
      rw [SimpleGraph.adjMatrix_apply] at hpos
      by_contra hnot
      simp [hnot] at hpos
    rw [arrowWalkProd_cons, ih, one_mul, SimpleGraph.adjMatrix_apply, ite_eq_left_iff]
    exact fun h ↦ (h hadj).elim

private lemma arrowWalk_vertices_length {A : Matrix V V ℝ} {i j : V}
    (p : TauCeti.ArrowWalk A.supportDigraph.AdjHom i j) :
    (TauCeti.ArrowWalk.vertices p).length = TauCeti.ArrowWalk.length p + 1 :=
  @Quiver.Path.vertices_length V ⟨A.supportDigraph.AdjHom⟩ i j p

private lemma arrowWalk_getElem_zero {A : Matrix V V ℝ} {i j : V}
    (p : TauCeti.ArrowWalk A.supportDigraph.AdjHom i j) :
    (TauCeti.ArrowWalk.vertices p)[0]'(by
      rw [arrowWalk_vertices_length]; exact Nat.succ_pos _) = i := by
  have hne : TauCeti.ArrowWalk.vertices p ≠ [] :=
    @Quiver.Path.vertices_ne_nil V ⟨A.supportDigraph.AdjHom⟩ i j p
  have hhd := @Quiver.Path.vertices_head? V ⟨A.supportDigraph.AdjHom⟩ i j p
  rw [List.head?_eq_some_head hne, Option.some.injEq] at hhd
  simp [← List.head_eq_getElem_zero hne]

private lemma arrowWalk_getElem_last {A : Matrix V V ℝ} {i j : V}
    (p : TauCeti.ArrowWalk A.supportDigraph.AdjHom i j) :
    (TauCeti.ArrowWalk.vertices p)[TauCeti.ArrowWalk.length p]'(by
      rw [arrowWalk_vertices_length]; exact Nat.lt_succ_self _) = j := by
  have hne : TauCeti.ArrowWalk.vertices p ≠ [] :=
    @Quiver.Path.vertices_ne_nil V ⟨A.supportDigraph.AdjHom⟩ i j p
  have hlt := TauCeti.ArrowWalk.vertices_getLast? p
  rw [List.getLast?_eq_some_getLast hne, Option.some.injEq, List.getLast_eq_getElem hne] at hlt
  have hlen : (TauCeti.ArrowWalk.vertices p).length - 1 = TauCeti.ArrowWalk.length p := by
    rw [arrowWalk_vertices_length]; rfl
  simpa [hlen] using hlt

end ArrowWalkProd

/-! ### Weighted walk-product expansion -/

section WalkProduct

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
private def finWalkSigmaEquiv (i j : V) (k : ℕ) :
    (Σ u : V, { g : Fin (k + 1) → V // g 0 = i ∧ g ⟨k, Nat.lt_succ_self k⟩ = u }) ≃
      { f : Fin (k + 2) → V // f 0 = i ∧ f ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ = j } where
  toFun
    | ⟨_, g, hg0, _⟩ => ⟨Fin.snoc g j, by simpa using hg0, by
        simpa [Fin.last] using Fin.snoc_last (α := fun _ ↦ V) j g⟩
  invFun f := ⟨f.1 (Fin.last k).castSucc, Fin.init f.1, by simp [Fin.init, f.2.1], rfl⟩
  left_inv
    | ⟨u, g, hg0, hgu⟩ => by
      have hu : Fin.snoc (α := fun _ ↦ V) g j (Fin.last k).castSucc = u :=
        (Fin.snoc_castSucc (α := fun _ ↦ V) j g (Fin.last k)).trans hgu
      refine Sigma.ext hu ((Subtype.heq_iff_coe_eq (fun _ ↦ by simp [hu])).2 (by simp))
  right_inv f := Subtype.ext (by
    have hlast : f.1 (Fin.last (k + 1)) = j := f.2.2
    simpa [hlast] using Fin.snoc_init_self f.1)

/-- **Weighted walk-product expansion**: for any square real matrix `A`, the `(i, j)`-entry of
`A ^ k` equals the sum over all length-`k` vertex sequences from `i` to `j` of the product of
weights along consecutive steps. -/
theorem pow_apply_eq_sum_fin_walk (A : Matrix V V ℝ) (k : ℕ) (i j : V) :
    (A ^ k) i j =
      ∑ f : { f : Fin (k + 1) → V // f 0 = i ∧ f ⟨k, Nat.lt_succ_self k⟩ = j },
        ∏ t : Fin k, A (f.1 t.castSucc) (f.1 t.succ) := by
  induction k generalizing j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      have huniv : (Finset.univ :
          Finset { f : Fin 1 → V // f 0 = i ∧ f ⟨0, Nat.lt_succ_self 0⟩ = i }) =
          {⟨fun _ ↦ i, rfl, rfl⟩} := by
        ext f
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Subtype.ext_iff, funext_iff]
        exact fun t ↦ (Fin.eq_zero t).symm ▸ f.2.1
      rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
      change (1 : ℝ) = ∑ f ∈ Finset.univ, _
      rw [huniv, Finset.sum_singleton, Fin.prod_univ_zero]
    · have huniv : (Finset.univ :
          Finset { f : Fin 1 → V // f 0 = i ∧ f ⟨0, Nat.lt_succ_self 0⟩ = j }) = ∅ := by
        ext f; simp only [Finset.mem_univ, Finset.notMem_empty, iff_false]
        exact fun _ ↦ hij (f.2.1.symm.trans f.2.2)
      rw [ite_eq_right_iff.mpr fun h ↦ (hij h).elim]
      change (0 : ℝ) = ∑ f ∈ Finset.univ, _
      rw [huniv, Finset.sum_empty]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]; simp_rw [ih, Finset.sum_mul]; rw [← Fintype.sum_sigma']
    refine Fintype.sum_equiv (finWalkSigmaEquiv i j k) _ _ ?_
    rintro ⟨u, g, hg0, hgu⟩
    rw [Fin.prod_univ_castSucc]; dsimp [finWalkSigmaEquiv]; congr 1
    · refine Finset.prod_congr rfl fun t _ ↦ ?_
      simp only [Fin.snoc_castSucc, ← Fin.castSucc_succ]
    · simp only [Fin.snoc_castSucc, Fin.snoc_last]; rw [show g (Fin.last k) = u from hgu]

omit [Fintype V] [DecidableEq V] in
/-- Equivalence between length-`k` directed walks in `A.supportDigraph` from `i` to `j` and
positive-weight vertex sequences `Fin (k + 1) → V`. -/
noncomputable def arrowWalkLengthEquivFin (A : Matrix V V ℝ) (i j : V) (k : ℕ) :
    { p : TauCeti.ArrowWalk A.supportDigraph.AdjHom i j | p.length = k } ≃
      { f : Fin (k + 1) → V //
        f 0 = i ∧ f ⟨k, Nat.lt_succ_self k⟩ = j ∧
          ∀ t : Fin k, A.supportDigraph.Adj (f t.castSucc) (f t.succ) } :=
  Equiv.ofBijective
    (fun p ↦
      ⟨fun t ↦ (TauCeti.ArrowWalk.vertices p.1)[t.val]'(by
        have hp : TauCeti.ArrowWalk.length p.1 = k := p.2
        rw [arrowWalk_vertices_length, hp]; exact t.isLt),
        by
          have hp : TauCeti.ArrowWalk.length p.1 = k := p.2
          refine ⟨arrowWalk_getElem_zero p.1, by simpa [hp] using arrowWalk_getElem_last p.1,
            fun t ↦ ?_⟩
          have hch := Digraph.isChain_vertices p.1
          rw [List.isChain_iff_getElem] at hch
          exact hch t.val (by rw [arrowWalk_vertices_length, hp]; omega)⟩)
    (by
      refine ⟨fun ⟨p, hp⟩ ⟨q, hq⟩ heq ↦ Subtype.ext ?_, ?_⟩
      · have hp' : TauCeti.ArrowWalk.length p = k := hp
        have hq' : TauCeti.ArrowWalk.length q = k := hq
        refine TauCeti.ArrowWalk.vertices_injective (List.ext_getElem
          (by rw [arrowWalk_vertices_length, arrowWalk_vertices_length, hp', hq'])
          fun n hn _ ↦ ?_)
        have hn' : n < k + 1 := by rwa [arrowWalk_vertices_length, hp'] at hn
        exact congrArg (fun f ↦ f.1 ⟨n, hn'⟩) heq
      · revert j
        induction k with
        | zero =>
          intro j ⟨f, hf0, hfj, _⟩
          obtain rfl : i = j := hf0.symm.trans hfj
          refine ⟨⟨TauCeti.ArrowWalk.nil i, rfl⟩, Subtype.ext <| funext fun t ↦ ?_⟩
          obtain rfl : t = 0 := Fin.eq_zero t; exact hf0.symm
        | succ k ih =>
          intro j ⟨f, hf0, hfj, hfad⟩
          let u := f ⟨k, by omega⟩
          obtain ⟨⟨q, hq⟩, hqf⟩ := ih u ⟨Fin.init f, hf0, by simp [Fin.init, u], fun t ↦ by
            simpa [Fin.init, Fin.castSucc_succ] using hfad t.castSucc⟩
          have hq' : TauCeti.ArrowWalk.length q = k := hq
          have hadj : A.supportDigraph.Adj u j := by
            simpa [u, Fin.last, hfj] using hfad (Fin.last k)
          have hvc : (TauCeti.ArrowWalk.cons q ⟨hadj⟩).vertices = q.vertices ++ [j] := by
            rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append]
          have hqlen : q.vertices.length = k + 1 := by rw [arrowWalk_vertices_length, hq']
          refine ⟨⟨TauCeti.ArrowWalk.cons q ⟨hadj⟩, congrArg (· + 1) hq'⟩,
            Subtype.ext <| funext fun t ↦ ?_⟩
          refine Fin.lastCases ?_ (fun t' ↦ ?_) t
          · dsimp only
            have hlast : f (Fin.last (k + 1)) = j := hfj
            rw [hlast]; simp only [Fin.val_last, hvc]
            rw [List.getElem_append_right (by rw [hqlen])]; simp [hqlen]
          · have hcon := congrArg (fun g ↦ g.1 t') hqf
            have hlt : t'.val < q.vertices.length := by rw [hqlen]; exact t'.isLt
            simpa [hvc, List.getElem_append_left hlt, Fin.init] using hcon)

omit [Fintype V] [DecidableEq V] in
/-- Entrywise evaluation of `arrowWalkLengthEquivFin`. -/
@[simp]
theorem arrowWalkLengthEquivFin_apply (A : Matrix V V ℝ) (i j : V) (k : ℕ)
    (p : { p : TauCeti.ArrowWalk A.supportDigraph.AdjHom i j | p.length = k })
    (t : Fin (k + 1)) :
    (arrowWalkLengthEquivFin A i j k p).1 t =
      (TauCeti.ArrowWalk.vertices p.1)[t.val]'(by
        have hp : TauCeti.ArrowWalk.length p.1 = k := p.2
        rw [arrowWalk_vertices_length, hp]; exact t.isLt) := by rfl

omit [DecidableEq V] in
/-- `Fintype` instance on length-`k` directed walks in `A.supportDigraph` from `i` to `j`. -/
noncomputable scoped instance fintypeSetArrowWalkLength (A : Matrix V V ℝ) (i j : V) (k : ℕ) :
    Fintype { p : TauCeti.ArrowWalk A.supportDigraph.AdjHom i j | p.length = k } := by
  classical
  exact Fintype.ofEquiv _ (arrowWalkLengthEquivFin A i j k).symm

omit [Fintype V] [DecidableEq V] in
private theorem arrowWalkProd_eq_fin_prod_step (A : Matrix V V ℝ) {i u j : V} {k : ℕ}
    (q : TauCeti.ArrowWalk A.supportDigraph.AdjHom i u) (e : A.supportDigraph.AdjHom u j)
    (hq : TauCeti.ArrowWalk.length q = k)
    (ih : arrowWalkProd A q = ∏ t : Fin k,
      A ((arrowWalkLengthEquivFin A i u k ⟨q, hq⟩).1 t.castSucc)
        ((arrowWalkLengthEquivFin A i u k ⟨q, hq⟩).1 t.succ)) :
    arrowWalkProd A (TauCeti.ArrowWalk.cons q e) =
      ∏ t : Fin (k + 1),
        A ((arrowWalkLengthEquivFin A i j (k + 1) ⟨TauCeti.ArrowWalk.cons q e,
            congrArg (· + 1) hq⟩).1 t.castSucc)
          ((arrowWalkLengthEquivFin A i j (k + 1) ⟨TauCeti.ArrowWalk.cons q e,
            congrArg (· + 1) hq⟩).1 t.succ) := by
  rw [arrowWalkProd_cons, ih, Fin.prod_univ_castSucc]
  simp_rw [arrowWalkLengthEquivFin_apply, TauCeti.ArrowWalk.vertices_cons]
  have hlen : (TauCeti.ArrowWalk.vertices q).length = k + 1 := by
    rw [arrowWalk_vertices_length, hq]
  congr 1
  · refine Finset.prod_congr rfl fun t _ ↦ ?_
    have h1 : t.val < (TauCeti.ArrowWalk.vertices q).length := by rw [hlen]; omega
    have h2 : t.val + 1 < (TauCeti.ArrowWalk.vertices q).length := by rw [hlen]; omega
    simp only [List.concat_eq_append, Fin.val_castSucc, Fin.val_succ,
      List.getElem_append_left h1, List.getElem_append_left h2]
  · have hk1 : k < (TauCeti.ArrowWalk.vertices q).length := by rw [hlen]; omega
    have hk2 : (TauCeti.ArrowWalk.vertices q).length ≤ k + 1 := by rw [hlen]
    have h1eq : (TauCeti.ArrowWalk.vertices q)[k]'hk1 = u := by
      have hlast := arrowWalk_getElem_last (A := A) q; simp only [hq] at hlast; exact hlast
    simp only [List.concat_eq_append, List.getElem_append_left hk1, List.getElem_append_right hk2,
      hlen, List.getElem_singleton, h1eq, Fin.val_last, Fin.val_castSucc, Fin.val_succ]

omit [Fintype V] [DecidableEq V] in
private theorem arrowWalkProd_eq_fin_prod_aux (A : Matrix V V ℝ) (i : V) (k : ℕ) :
    ∀ {j : V} (p : TauCeti.ArrowWalk A.supportDigraph.AdjHom i j)
      (hp : TauCeti.ArrowWalk.length p = k),
      arrowWalkProd A p =
        ∏ t : Fin k,
          A ((arrowWalkLengthEquivFin A i j k ⟨p, hp⟩).1 t.castSucc)
            ((arrowWalkLengthEquivFin A i j k ⟨p, hp⟩).1 t.succ) := by
  induction k with
  | zero => intro j p hp; cases p with | nil => simp | cons _ _ => simp at hp
  | succ k ih =>
    intro j p hp; cases p with
    | nil => simp at hp
    | @cons u _ q e =>
      have hq : TauCeti.ArrowWalk.length q = k := by simpa using hp
      exact arrowWalkProd_eq_fin_prod_step A q e hq (ih q hq)

/-- **Directed walk-product expansion for nonnegative matrices**: when every entry of `A` is
nonnegative, `(A ^ k) i j` equals the sum of `arrowWalkProd A p` over all directed walks `p` of
length `k` from `i` to `j` in `A.supportDigraph`, dropping zero-weight non-edges. -/
theorem pow_apply_eq_sum_arrowWalkProd {A : Matrix V V ℝ} (hA : ∀ x y, 0 ≤ A x y)
    (k : ℕ) (i j : V) :
    (A ^ k) i j =
      ∑ p : { p : TauCeti.ArrowWalk A.supportDigraph.AdjHom i j | p.length = k },
        arrowWalkProd A p.1 := by
  classical
  rw [pow_apply_eq_sum_fin_walk A k i j]
  let S : Finset { f : Fin (k + 1) → V // f 0 = i ∧ f ⟨k, Nat.lt_succ_self k⟩ = j } :=
    Finset.univ.filter fun f ↦ ∀ t : Fin k, A.supportDigraph.Adj (f.1 t.castSucc) (f.1 t.succ)
  have hzero :
      ∀ f ∈ (Finset.univ :
          Finset { f : Fin (k + 1) → V // f 0 = i ∧ f ⟨k, Nat.lt_succ_self k⟩ = j }),
        f ∉ S → ∏ t : Fin k, A (f.1 t.castSucc) (f.1 t.succ) = 0 := by
    intro f _ hfS
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hfS
    obtain ⟨t, ht⟩ := hfS; rw [supportDigraph_adj] at ht
    exact Finset.prod_eq_zero (Finset.mem_univ t) (le_antisymm (not_lt.mp ht) (hA _ _))
  rw [← Finset.sum_subset (Finset.subset_univ S) hzero]
  let e : { p : TauCeti.ArrowWalk A.supportDigraph.AdjHom i j | p.length = k } ≃ S :=
    (arrowWalkLengthEquivFin A i j k).trans
      { toFun := fun f ↦
          ⟨⟨f.1, f.2.1, f.2.2.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, f.2.2.2⟩⟩
        invFun := fun f ↦ ⟨f.1.1, f.1.2.1, f.1.2.2, (Finset.mem_filter.mp f.2).2⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  symm; rw [← Finset.sum_coe_sort S]
  refine Fintype.sum_equiv e _ _ fun p ↦ ?_
  simpa [e] using arrowWalkProd_eq_fin_prod_aux A i k p.1 p.2

/-- Specialization of `pow_apply_eq_sum_arrowWalkProd` to simple weight matrices. -/
theorem IsSimpleWeightMatrix.pow_apply_eq_sum_arrowWalkProd {A : Matrix V V ℝ}
    (hA : IsSimpleWeightMatrix A) (k : ℕ) (i j : V) :
    (A ^ k) i j =
      ∑ p : { p : TauCeti.ArrowWalk A.supportDigraph.AdjHom i j | p.length = k },
        arrowWalkProd A p.1 :=
  Papers.arxiv_2305_07978.pow_apply_eq_sum_arrowWalkProd hA.nonneg k i j

end WalkProduct

/-! ### Real walk counting, communicability, and Proposition 1 -/

section WalkCountingAndProp1

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Real-valued walk counting: `(G.adjMatrix ℝ ^ k) i j` equals the number of walks of length `k`
from `i` to `j` in `G`. -/
theorem adjMatrix_real_pow_apply_eq_card_walk (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (i j : V) :
    (G.adjMatrix ℝ ^ k) i j = (Fintype.card { p : G.Walk i j | p.length = k } : ℝ) :=
  SimpleGraph.adjMatrix_pow_apply_eq_card_walk (α := ℝ) k i j

/-- Entrywise series representation of `modifiedExp (G.adjMatrix ℝ)` in terms of walk counts. -/
theorem modifiedExp_adjMatrix_apply_eq_tsum (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    modifiedExp (G.adjMatrix ℝ) i j =
      ∑' k : ℕ,
        ((k + 1).factorial : ℝ)⁻¹ *
          (Fintype.card { p : G.Walk i j | p.length = k + 1 } : ℝ) := by
  rw [modifiedExp_apply_eq_tsum]
  refine tsum_congr fun k ↦ ?_
  rw [adjMatrix_real_pow_apply_eq_card_walk]

/-- **Strict positivity of communicability**: for distinct reachable vertices `i ≠ j` of a finite
simple graph `G`, `0 < modifiedExp (G.adjMatrix ℝ) i j`. -/
theorem modifiedExp_adjMatrix_pos_of_reachable (G : SimpleGraph V) [DecidableRel G.Adj]
    {i j : V} (hij : i ≠ j) (hreach : G.Reachable i j) :
    0 < modifiedExp (G.adjMatrix ℝ) i j := by
  have hd_pos : 1 ≤ G.dist i j := hreach.pos_dist_of_ne hij
  obtain ⟨w, hw⟩ := hreach.exists_walk_length_eq_dist
  have hw' : w.length = (G.dist i j - 1) + 1 := hw.trans (Nat.sub_add_cancel hd_pos).symm
  have hpow_pos : 0 < (G.adjMatrix ℝ ^ ((G.dist i j - 1) + 1)) i j := by
    rw [adjMatrix_real_pow_apply_eq_card_walk]
    exact Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨⟨w, hw'⟩⟩)
  have hterm_pos :
      0 < (((G.dist i j - 1) + 1).factorial : ℝ)⁻¹ *
        (G.adjMatrix ℝ ^ ((G.dist i j - 1) + 1)) i j := mul_pos (by positivity) hpow_pos
  refine lt_of_lt_of_le hterm_pos ?_
  rw [modifiedExp_apply_eq_tsum]
  refine Summable.le_tsum (summable_modifiedExp_apply (G.adjMatrix ℝ) i j) (G.dist i j - 1)
    fun k _ ↦ mul_nonneg (by positivity)
      (Matrix.pow_apply_nonneg (isSimpleWeightMatrix_adjMatrix G).nonneg (k + 1) i j)

/-- **First positive power versus tropical stabilization**: if `kHat` is the smallest positive
integer power of `G.adjMatrix ℝ` whose `(i, j)`-entry (`i ≠ j`) is strictly positive, say
`p > 0`, then `1 ≤ kHat < Fintype.card V`, `pathLengthMatrix (G.adjMatrix ℝ) h i j = ⊤` for all
`h < kHat`, `pathLengthMatrix (G.adjMatrix ℝ) h i j = kHat` for all `h ≥ kHat`,
`G.dist i j = kHat`, and `p` equals the exact number of shortest paths connecting `i` and `j`. -/
theorem pathLengthMatrix_of_least_pos_adjMatrix_pow (G : SimpleGraph V) [DecidableRel G.Adj]
    {i j : V} (hij : i ≠ j) {kHat : ℕ}
    {p : ℝ} (hzero : ∀ h : ℕ, 1 ≤ h → h < kHat → (G.adjMatrix ℝ ^ h) i j = 0)
    (hp : (G.adjMatrix ℝ ^ kHat) i j = p) (hp_pos : 0 < p) :
    1 ≤ kHat ∧ kHat < Fintype.card V ∧
      (∀ h : ℕ, h < kHat → pathLengthMatrix (G.adjMatrix ℝ) h i j = ⊤) ∧
      (∀ h : ℕ, kHat ≤ h → pathLengthMatrix (G.adjMatrix ℝ) h i j = ((kHat : ℝ) : WithTop ℝ)) ∧
      G.dist i j = kHat ∧
      p = (Fintype.card { q : G.Walk i j | q.IsPath ∧ q.length = kHat } : ℝ) := by
  have hno_walk : ∀ h : ℕ, h < kHat → IsEmpty { q : G.Walk i j | q.length = h } := by
    intro h hh; refine ⟨fun q ↦ ?_⟩
    rcases Nat.eq_zero_or_pos h with rfl | hh_pos
    · exact hij (q.1.eq_of_length_eq_zero q.2)
    · have hcard0 : (Fintype.card { r : G.Walk i j | r.length = h } : ℝ) = 0 := by
        rw [← adjMatrix_real_pow_apply_eq_card_walk]; exact hzero h hh_pos hh
      have hcard_nat : Fintype.card { r : G.Walk i j | r.length = h } = 0 :=
        Nat.cast_eq_zero.mp hcard0
      have hpos : 0 < Fintype.card { r : G.Walk i j | r.length = h } :=
        Fintype.card_pos_iff.mpr ⟨q⟩
      omega
  obtain ⟨w₀, hw₀⟩ : ∃ q : G.Walk i j, q.length = kHat := by
    rw [← hp, adjMatrix_real_pow_apply_eq_card_walk] at hp_pos
    obtain ⟨q⟩ := Fintype.card_pos_iff.mp (Nat.cast_pos.mp hp_pos)
    exact ⟨q.1, q.2⟩
  have hreach : G.Reachable i j := ⟨w₀⟩
  have hdist_eq : G.dist i j = kHat := le_antisymm (hw₀ ▸ G.dist_le w₀) (by
    by_contra hlt; obtain ⟨w₁, hw₁⟩ := hreach.exists_walk_length_eq_dist
    exact (hno_walk (G.dist i j) (not_le.mp hlt)).false ⟨w₁, hw₁⟩)
  have hk1 : 1 ≤ kHat := hdist_eq ▸ hreach.pos_dist_of_ne hij
  have hk_lt : kHat < Fintype.card V := by
    obtain ⟨qp, hqpath, hqlen⟩ := hreach.exists_path_of_dist
    rw [← hdist_eq, ← hqlen]
    exact hqpath.length_lt
  have hedist_eq : G.edist i j = (kHat : ℕ∞) := by rw [← hreach.coe_dist_eq_edist, hdist_eq]
  refine ⟨hk1, hk_lt,
    fun h hh ↦ pathLengthMatrix_adjMatrix_eq_top_of_lt G (hedist_eq ▸ Nat.cast_lt.mpr hh),
    fun h hh ↦ ?_, hdist_eq, ?_⟩
  · rw [pathLengthMatrix_adjMatrix_eq_edist_of_le G (hedist_eq ▸ Nat.cast_le.mpr hh), hedist_eq]
    rfl
  · have heq : Fintype.card { q : G.Walk i j | q.length = kHat } =
        Fintype.card { q : G.Walk i j | q.IsPath ∧ q.length = kHat } :=
      Fintype.card_congr
        { toFun := fun q ↦ ⟨q.1, q.1.isPath_of_length_eq_dist (q.2.trans hdist_eq.symm), q.2⟩
          invFun := fun q ↦ ⟨q.1, q.2.2⟩, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [← hp, adjMatrix_real_pow_apply_eq_card_walk, heq]

end WalkCountingAndProp1

end Papers.arxiv_2305_07978
