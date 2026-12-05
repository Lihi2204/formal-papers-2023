module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Wajid Mannan, "Explicit generators for the relation module in the example of Gruenberg-Linnell",
arXiv:2308.12930 (v1), https://arxiv.org/abs/2308.12930. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.AlgebraicTopology.CellComplex.D2Complex.Basic
public import PaperLib.AlgebraicTopology.CellComplex.D2Complex.MultiCell
public import PaperLib.AlgebraicTopology.CellComplex.D2Complex.PresentationBridge
public import Papers.arxiv_2308_12930.RelationModule

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# A Cohomologically 2-Dimensional 3-Complex for the Gruenberg--Linnell Group

This module formalizes Section 3 of W. H. Mannan, *Explicit generators for the relation module in
the example of Gruenberg--Linnell* (`arXiv:2308.12930v1`), including the presentation $2$-complex
$Y$ of Eq. (1), the lifted cellular basis $\hat D_i, \hat E_i$ and elements
$\hat X_1, \dots, \hat X_{n+1}$ and $\alpha_1, \dots, \alpha_{n-1} \in \ker(\partial_2)$ on
$C_2(\widetilde Y; \mathbb{Z})$, Lemma 3.1 showing that
$\alpha_1, \dots, \alpha_{n-1}, \hat X_1, \dots, \hat X_{n+1}$ form a free
$\mathbb{Z}[G]$-basis of $C_2(\widetilde Y; \mathbb{Z})$, and Theorem 3.2 constructing the finite
$3$-complex $Y'$ obtained by attaching $n - 1$ $3$-cells along $\alpha_1, \dots, \alpha_{n-1}$
and proving that $Y'$ is cohomologically $2$-dimensional (`TauCeti.IsD2Complex`), has fundamental
group $G$, and has Euler characteristic $2 - n$.

## Main declarations

* `Papers.arxiv_2308_12930.CayleyComplex`, `Papers.arxiv_2308_12930.cayleyBasepoint`,
  `Papers.arxiv_2308_12930.cayleyFundamentalGroupMulEquiv`,
  `Papers.arxiv_2308_12930.cwEulerChar_cayleyComplex`:
  the presentation $2$-complex $Y$ of $G = \Asterisk_{i=1}^n (C_{r_i} \times \mathbb{Z})$, its
  fundamental group isomorphism $\pi_1(Y, y_0) \simeq^* G$, and its Euler characteristic
  $\chi(Y) = 1 - 2n + 2n = 1$ (for $r_i \ge 1$).
* `Papers.arxiv_2308_12930.C2`, `Papers.arxiv_2308_12930.hatD`,
  `Papers.arxiv_2308_12930.hatE`, `Papers.arxiv_2308_12930.c2IsoFreeRelIdx`,
  `Papers.arxiv_2308_12930.hatX`, `Papers.arxiv_2308_12930.alphaCycle`,
  `Papers.arxiv_2308_12930.alphaCycle_d_eq_zero`, `Papers.arxiv_2308_12930.c2FactorIso`,
  `Papers.arxiv_2308_12930.c2Basis_factor`:
  the cellular $2$-chain module $C_2(\widetilde Y; \mathbb{Z})$ over
  $\mathbb{Z}[\pi_1(Y, y_0)]$, its free basis $\hat D_i, \hat E_i$, the lifted elements
  $\hat X_k$, the explicit $2$-cycles $\alpha_1, \dots, \alpha_{n-1} \in \ker(\partial_2)$, and
  **Lemma 3.1** exhibiting an explicit $\mathbb{Z}[\pi_1(Y, y_0)]$-module
  isomorphism $C_2(\widetilde Y; \mathbb{Z}) \cong A \oplus X$ with basis
  $\alpha_1, \dots, \alpha_{n-1}, \hat X_1, \dots, \hat X_{n+1}$.
* `Papers.arxiv_2308_12930.D2ThreeComplex`, `Papers.arxiv_2308_12930.d2Basepoint`,
  `Papers.arxiv_2308_12930.isD2Complex_d2ThreeComplex`,
  `Papers.arxiv_2308_12930.d2ThreeComplexFundamentalGroupEquiv`,
  `Papers.arxiv_2308_12930.cwEulerChar_d2ThreeComplex`,
  `Papers.arxiv_2308_12930.theorem_d2_three_complex`:
  **Theorem 3.2**: for $n \ge 1$ and pairwise coprime integers $r_1, \dots, r_n \ge 2$ (more
  generally $r_i \ge 1$), the finite $3$-complex $Y'$ obtained by attaching $n - 1$ $3$-cells to
  $Y$ along $\alpha_1, \dots, \alpha_{n-1}$ is a Wall D2 complex (`TauCeti.IsD2Complex`), has
  $\pi_1(Y', y'_0) \simeq^* G$, and has CW Euler characteristic $2 - n$.
* `Papers.arxiv_2308_12930.d2ThreeComplex_two_three_witness`,
  `Papers.arxiv_2308_12930.rTwoThreeFive`,
  `Papers.arxiv_2308_12930.d2ThreeComplex_two_three_five_witness`: concrete intended-domain
  witnesses at $n = 2$, $(r_1, r_2) = (2, 3)$ ($1$ $3$-cell, $\chi = 0$) and $n = 3$,
  $(r_1, r_2, r_3) = (2, 3, 5)$ ($2$ $3$-cells, $\chi = -1$).

## Source correspondence

Corresponds to `relmodule.tex` (`arXiv:2308.12930v1`, Section 3):
* Cayley/presentation $2$-complex $Y$ and $C_*(\widetilde Y)$ (lines 121–150):
  `CayleyComplex`, `cayleyBasepoint`, `cayleyFundamentalGroupMulEquiv`,
  `cwEulerChar_cayleyComplex`, `hatD`, `hatE`, `c2IsoFreeRelIdx`, `hatX`, `alphaCycle`,
  `alphaCycle_d_eq_zero`.
* Lemma 3.1 (lines 152–165): `c2FactorIso`, `c2Basis_factor`.
* Theorem 3.2 (lines 167–172): `D2ThreeComplex`, `isD2Complex_d2ThreeComplex`,
  `d2ThreeComplexFundamentalGroupEquiv`, `cwEulerChar_d2ThreeComplex`,
  `theorem_d2_three_complex`.
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory Limits Set Topology Topology.RelCWComplex
open scoped BigOperators

namespace Papers.arxiv_2308_12930

/-! ### 1. The Cayley / Presentation 2-Complex $Y$ -/

section CayleyComplex

/-- The presentation $2$-complex (Cayley $2$-complex) $Y$ associated to
$\langle a_i, b_i \mid R_i, S_i \rangle$. -/
abbrev CayleyComplex {n : ℕ} (r : Fin n → ℕ) : Type :=
  TauCeti.PresentationComplex (relSet r)

/-- The canonical vertex basepoint $y_0$ of `CayleyComplex r`. -/
abbrev cayleyBasepoint {n : ℕ} (r : Fin n → ℕ) : CayleyComplex r :=
  TauCeti.PresentationComplex.basepoint (relSet r)

/-- `CayleyComplex r` is a finite CW complex for every `r : Fin n → ℕ`. -/
instance instFiniteCayleyComplex {n : ℕ} (r : Fin n → ℕ) :
    RelCWComplex.Finite (univ : Set (CayleyComplex r)) :=
  finite_cwComplex_presentationComplex (relSet r) (finite_relSet r)

/-- Canonical isomorphism $\pi_1(Y, y_0) \simeq^* G$. -/
def cayleyFundamentalGroupMulEquiv {n : ℕ} (r : Fin n → ℕ) :
    FundamentalGroup (CayleyComplex r) (cayleyBasepoint r) ≃* GLGroup r :=
  TauCeti.PresentationComplex.fundamentalGroupMulEquiv (relSet r)

/-- `CayleyComplex r` has $1$ $0$-cell. -/
theorem card_cell_cayleyComplex_zero {n : ℕ} (r : Fin n → ℕ) :
    Nat.card (cell (univ : Set (CayleyComplex r)) 0) = 1 :=
  card_cell_presentationComplex_zero (relSet r)

/-- `CayleyComplex r` has $2n$ $1$-cells. -/
theorem card_cell_cayleyComplex_one {n : ℕ} (r : Fin n → ℕ) :
    Nat.card (cell (univ : Set (CayleyComplex r)) 1) = 2 * n := by
  rw [card_cell_presentationComplex_one, Nat.card_eq_fintype_card, Gen.fintype_card]

/-- When $r_i \ge 1$ for all $i$, `CayleyComplex r` has $2n$ $2$-cells. -/
theorem card_cell_cayleyComplex_two {n : ℕ} {r : Fin n → ℕ} (hr : ∀ i, 1 ≤ r i) :
    Nat.card (cell (univ : Set (CayleyComplex r)) 2) = 2 * n := by
  rw [card_cell_presentationComplex_two (relSet r) (finite_relSet r), ncard_relSet hr]

/-- `CayleyComplex r` has no cells in dimensions $\ge 3$. -/
theorem isEmpty_cell_cayleyComplex {n : ℕ} (r : Fin n → ℕ) {m : ℕ} (hm : 3 ≤ m) :
    IsEmpty (cell (univ : Set (CayleyComplex r)) m) :=
  TauCeti.PresentationComplex.isEmpty_cell (relSet r) hm

/-- When $r_i \ge 1$ for all $i$, the CW Euler characteristic of `CayleyComplex r` is
$1 - 2n + 2n = 1$. -/
theorem cwEulerChar_cayleyComplex {n : ℕ} {r : Fin n → ℕ} (hr : ∀ i, 1 ≤ r i) :
    TauCeti.cwEulerChar (univ : Set (CayleyComplex r)) = 1 := by
  rw [cwEulerChar_presentationComplex (relSet r) (finite_relSet r),
    Nat.card_eq_fintype_card, Gen.fintype_card, ncard_relSet hr]
  ring

end CayleyComplex

/-! ### 2. Lifted Generators and Cellular $2$-Cycles -/

section CellularChains

/-- The equivariant cellular $2$-chain representation $C_2(\widetilde Y; \mathbb{Z})$ over
$\mathbb{Z}[\pi_1(Y, y_0)]$. -/
abbrev C2 {n : ℕ} (r : Fin n → ℕ) :
    Rep.{0} ℤ (FundamentalGroup (CayleyComplex r) (cayleyBasepoint r)) :=
  (TauCeti.universalCoverCellularChainComplexRep (CayleyComplex r) (cayleyBasepoint r) ℤ).X 2

/-- Right-to-left scalar action of `u : ZG r` on any `Rep ℤ π₁(Y, y₀)` via the group-ring
involution `groupRingInvolution r` composed with `PresentationComplex.fundamentalGroupHom`. -/
def actRight {n : ℕ} (r : Fin n → ℕ)
    {A : Rep.{0} ℤ (FundamentalGroup (CayleyComplex r) (cayleyBasepoint r))}
    (u : ZG r) (v : A) : A :=
  (A.ρ.asAlgebraHom
    (MonoidAlgebra.mapDomainRingHom ℤ
      (TauCeti.PresentationComplex.fundamentalGroupHom (relSet r))
      (groupRingInvolution r (MulOpposite.op u)))) v

/-- Definitional unfolding of `actRight`. -/
theorem actRight_def {n : ℕ} (r : Fin n → ℕ)
    {A : Rep.{0} ℤ (FundamentalGroup (CayleyComplex r) (cayleyBasepoint r))}
    (u : ZG r) (v : A) :
    actRight r u v =
      (A.ρ.asAlgebraHom
        (MonoidAlgebra.mapDomainRingHom ℤ
          (TauCeti.PresentationComplex.fundamentalGroupHom (relSet r))
          (groupRingInvolution r (MulOpposite.op u)))) v := (rfl)

private lemma actRight_hom {n : ℕ} (r : Fin n → ℕ)
    {A B : Rep.{0} ℤ (FundamentalGroup (CayleyComplex r) (cayleyBasepoint r))}
    (f : A ⟶ B) (u : ZG r) (v : A) :
    f.hom (actRight r u v) = actRight r u (f.hom v) := by
  dsimp only [actRight]
  generalize MonoidAlgebra.mapDomainRingHom ℤ
    (TauCeti.PresentationComplex.fundamentalGroupHom (relSet r))
    (groupRingInvolution r (MulOpposite.op u)) = w
  induction w using MonoidAlgebra.induction_on with
  | of g =>
    rw [Representation.asAlgebraHom_of, Representation.asAlgebraHom_of]
    exact LinearMap.congr_fun (f.hom.isIntertwining' g) v
  | add w₁ w₂ h₁ h₂ =>
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, h₁, h₂]
  | smul c w hw =>
    rw [map_zsmul, map_zsmul,
      show (c • A.ρ.asAlgebraHom w) v = c • (A.ρ.asAlgebraHom w) v from rfl,
      show (c • B.ρ.asAlgebraHom w) (f.hom v) = c • (B.ρ.asAlgebraHom w) (f.hom v) from rfl,
      map_zsmul, hw]

/-- Free basis element $\hat D_i \in C_2(\widetilde Y; \mathbb{Z})$ corresponding to the commutator
relator $R_i = [a_i, b_i]$. -/
def hatD {n : ℕ} (r : Fin n → ℕ) (i : Fin n) : C2 r :=
  presentationTwoCellBasisElem (relSet r) ⟨relR i, relR_mem_relSet r i⟩

/-- Free basis element $\hat E_i \in C_2(\widetilde Y; \mathbb{Z})$ corresponding to the power
relator $S_i = a_i^{r_i}$. -/
def hatE {n : ℕ} (r : Fin n → ℕ) (i : Fin n) : C2 r :=
  presentationTwoCellBasisElem (relSet r) ⟨relS r i, relS_mem_relSet r i⟩

/-- Definitional unfolding of `hatD`. -/
theorem hatD_def {n : ℕ} (r : Fin n → ℕ) (i : Fin n) :
    hatD r i =
      presentationTwoCellBasisElem (relSet r) ⟨relR i, relR_mem_relSet r i⟩ := (rfl)

/-- Definitional unfolding of `hatE`. -/
theorem hatE_def {n : ℕ} (r : Fin n → ℕ) (i : Fin n) :
    hatE r i =
      presentationTwoCellBasisElem (relSet r) ⟨relS r i, relS_mem_relSet r i⟩ := (rfl)

/-- The $n + 1$ lifted elements $\hat X_1, \dots, \hat X_{n+1} \in C_2(\widetilde Y; \mathbb{Z})$:
$$\hat X_i = \hat E_i + \hat D_i (1 - a_i) \quad (i = 1, \dots, n), \qquad
  \hat X_{n+1} = \sum_{i=1}^n \hat D_i.$$ -/
def hatX {n : ℕ} (r : Fin n → ℕ) : Fin (n + 1) → C2 r :=
  Fin.snoc (fun i : Fin n ↦ hatE r i + actRight r (1 - algA r i) (hatD r i))
    (∑ i : Fin n, hatD r i)

@[simp]
theorem hatX_castSucc {n : ℕ} (r : Fin n → ℕ) (i : Fin n) :
    hatX r i.castSucc = hatE r i + actRight r (1 - algA r i) (hatD r i) :=
  Fin.snoc_castSucc _ _ i

@[simp]
theorem hatX_last {n : ℕ} (r : Fin n → ℕ) :
    hatX r (Fin.last n) = ∑ i : Fin n, hatD r i :=
  Fin.snoc_last _ _

/-- The $n - 1$ explicit cellular $2$-cycles $\alpha_1, \dots, \alpha_{n-1} \in
C_2(\widetilde Y; \mathbb{Z})$: for each $i \in \mathrm{Fin}(n - 1)$ (viewed as
$i' \in \mathrm{Fin}\,n$),
$$\alpha_i = \hat D_i - \sum_{k=1}^{n+1} \hat X_k \cdot c_{i, k},$$
where $c_{i, k} = \mathrm{coeffD}(r, i, k)$ satisfies $D_i = \sum_k X_k \cdot c_{i, k}$ in $M$. -/
def alphaCycle {n : ℕ} (r : Fin n → ℕ) (i : Fin (n - 1)) : C2 r :=
  let i' : Fin n := ⟨i.1, by omega⟩
  hatD r i' - ∑ k : Fin (n + 1), actRight r (coeffD r i' k) (hatX r k)

/-- Definitional unfolding of `alphaCycle`. -/
theorem alphaCycle_def {n : ℕ} (r : Fin n → ℕ) (i : Fin (n - 1)) :
    alphaCycle r i =
      let i' : Fin n := ⟨i.1, by omega⟩
      hatD r i' - ∑ k : Fin (n + 1), actRight r (coeffD r i' k) (hatX r k) := (rfl)

/-- Each $\alpha_i$ ($i \in \mathrm{Fin}(n - 1)$) lies in $\ker(\partial_2) \subseteq
C_2(\widetilde Y; \mathbb{Z})$ whenever $r_1, \dots, r_n$ are pairwise coprime. -/
theorem alphaCycle_d_eq_zero {n : ℕ} {r : Fin n → ℕ}
    (hcop : Pairwise fun i j ↦ Nat.Coprime (r i) (r j)) (i : Fin (n - 1)) :
    ((TauCeti.universalCoverCellularChainComplexRep (CayleyComplex r) (cayleyBasepoint r) ℤ).d 2 1
      ).hom (alphaCycle r i) = 0 := by
  let K := TauCeti.universalCoverCellularChainComplexRep (CayleyComplex r) (cayleyBasepoint r) ℤ
  obtain ⟨ε₀, hε₀⟩ := exists_presentationBoundarySign
  let scaleε : K.X 1 →+ K.X 1 :=
    ((ε₀ : ℤ) • (LinearMap.id : K.X 1 →ₗ[ℤ] K.X 1)).toAddMonoidHom
  have hscale_eq : ∀ v : K.X 1, (ε₀ : ℤ) • v = scaleε v := fun _ ↦ rfl
  have hd_hatD : ∀ j : Fin n,
      (K.d 2 1).hom (hatD r j) =
        scaleε (presentationRelAbToC1 (relSet r) (genD r j)) := fun j ↦ by
    rw [hatD_def, hε₀ (relSet r) ⟨relR j, relR_mem_relSet r j⟩, genD_def]
    rfl
  have hd_hatE : ∀ j : Fin n,
      (K.d 2 1).hom (hatE r j) =
        scaleε (presentationRelAbToC1 (relSet r) (genE r j)) := fun j ↦ by
    rw [hatE_def, hε₀ (relSet r) ⟨relS r j, relS_mem_relSet r j⟩, genE_def]
    rfl
  have hd_actRight : ∀ (u : ZG r) (v : C2 r) (m : RelMod r),
      (K.d 2 1).hom v = scaleε (presentationRelAbToC1 (relSet r) m) →
      (K.d 2 1).hom (actRight r u v) =
        scaleε (presentationRelAbToC1 (relSet r) (MulOpposite.op u • m)) := by
    intro u v m hv
    rw [actRight_hom r (K.d 2 1), hv, ← hscale_eq]
    dsimp only [actRight]
    rw [map_zsmul, op_smul_eq_involution_smul,
      presentationRelAbToC1_smul_alg (relSet r)]
    rfl
  have hd_hatX : ∀ k : Fin (n + 1),
      (K.d 2 1).hom (hatX r k) =
        scaleε (presentationRelAbToC1 (relSet r) (genX r k)) := by
    intro k
    refine Fin.lastCases ?_ (fun j ↦ ?_) k
    · rw [hatX_last, genX_last, map_sum, map_sum, map_sum scaleε]
      exact Finset.sum_congr rfl fun j _ ↦ hd_hatD j
    · rw [hatX_castSucc, genX_castSucc, map_add, map_add, map_add scaleε, hd_hatE j,
        hd_actRight (1 - algA r j) (hatD r j) (genD r j) (hd_hatD j)]
  let i' : Fin n := ⟨i.1, by omega⟩
  rw [alphaCycle_def]
  change (K.d 2 1).hom (hatD r i' - ∑ k : Fin (n + 1), actRight r (coeffD r i' k) (hatX r k)) = 0
  rw [map_sub, map_sum, hd_hatD i']
  have hsum :
      ∑ k : Fin (n + 1), (K.d 2 1).hom (actRight r (coeffD r i' k) (hatX r k)) =
        scaleε (presentationRelAbToC1 (relSet r)
          (∑ k : Fin (n + 1), MulOpposite.op (coeffD r i' k) • genX r k)) := by
    have hterm : ∀ k ∈ (Finset.univ : Finset (Fin (n + 1))),
        (K.d 2 1).hom (actRight r (coeffD r i' k) (hatX r k)) =
          scaleε (presentationRelAbToC1 (relSet r)
            (MulOpposite.op (coeffD r i' k) • genX r k)) :=
      fun k _ ↦ hd_actRight (coeffD r i' k) (hatX r k) (genX r k) (hd_hatX k)
    rw [Finset.sum_congr rfl hterm, ← map_sum scaleε, ← map_sum]
  rw [hsum, ← genD_eq_sum_coeffD_rsmul_genX hcop i', sub_self]

/-! ### 3. Basis Decomposition $C_2(\widetilde Y) \cong A \oplus X$ -/

/-- Canonical equivariant isomorphism identifying $C_2(\widetilde Y; \mathbb{Z})$ with the free
$\mathbb{Z}[\pi_1(Y, y_0)]$-module on `RelIdx n` (basis $\hat D_1, \dots, \hat D_n,
\hat E_1, \dots, \hat E_n$) whenever $r_i \ge 1$ for all $i$. -/
def c2IsoFreeRelIdx {n : ℕ} {r : Fin n → ℕ} (hr : ∀ i, 1 ≤ r i) :
    C2 r ≅ Rep.free ℤ (FundamentalGroup (CayleyComplex r) (cayleyBasepoint r)) (RelIdx n) :=
  let G := FundamentalGroup (CayleyComplex r) (cayleyBasepoint r)
  let e := relIdxEquivRelSet hr
  let reindex : Rep.free ℤ G (relSet r) ≅ Rep.free ℤ G (RelIdx n) :=
    { hom := Rep.freeLift ℤ G (Rep.free ℤ G (RelIdx n))
        fun s ↦ Finsupp.single (e.symm s) (MonoidAlgebra.single 1 1)
      inv := Rep.freeLift ℤ G (Rep.free ℤ G (relSet r))
        fun idx ↦ Finsupp.single (e idx) (MonoidAlgebra.single 1 1)
      hom_inv_id := by
        apply Rep.free_ext
        intro s
        simp [Rep.freeLift, Representation.freeLift_single_single]
      inv_hom_id := by
        apply Rep.free_ext
        intro idx
        simp [Rep.freeLift, Representation.freeLift_single_single] }
  presentationC2IsoFree (relSet r) ≪≫ reindex

@[simp]
theorem c2IsoFreeRelIdx_inv_R {n : ℕ} {r : Fin n → ℕ} (hr : ∀ i, 1 ≤ r i) (i : Fin n) :
    (c2IsoFreeRelIdx hr).inv.hom (Finsupp.single (RelIdx.R i) (MonoidAlgebra.single 1 1)) =
      hatD r i := by
  dsimp only [c2IsoFreeRelIdx, Iso.trans_inv, Rep.hom_comp,
    Representation.IntertwiningMap.comp_apply]
  have h1 : (Rep.freeLift ℤ (FundamentalGroup (CayleyComplex r) (cayleyBasepoint r))
      (Rep.free ℤ (FundamentalGroup (CayleyComplex r) (cayleyBasepoint r)) (relSet r))
      (fun idx ↦ Finsupp.single (relIdxEquivRelSet hr idx) (MonoidAlgebra.single 1 1))).hom
      (Finsupp.single (RelIdx.R i) (MonoidAlgebra.single 1 1)) =
      Finsupp.single (relIdxEquivRelSet hr (RelIdx.R i)) (MonoidAlgebra.single 1 1) := by
    simp [Rep.freeLift, Representation.freeLift_single_single]
  rw [h1, presentationC2IsoFree_inv_single, hatD_def]
  have hidx : relIdxEquivRelSet hr (RelIdx.R i) = ⟨relR i, relR_mem_relSet r i⟩ :=
    Subtype.ext ((relIdxEquivRelSet_apply hr (RelIdx.R i)).trans (relWord_R r i))
  rw [hidx]

@[simp]
theorem c2IsoFreeRelIdx_inv_S {n : ℕ} {r : Fin n → ℕ} (hr : ∀ i, 1 ≤ r i) (i : Fin n) :
    (c2IsoFreeRelIdx hr).inv.hom (Finsupp.single (RelIdx.S i) (MonoidAlgebra.single 1 1)) =
      hatE r i := by
  dsimp only [c2IsoFreeRelIdx, Iso.trans_inv, Rep.hom_comp,
    Representation.IntertwiningMap.comp_apply]
  have h1 : (Rep.freeLift ℤ (FundamentalGroup (CayleyComplex r) (cayleyBasepoint r))
      (Rep.free ℤ (FundamentalGroup (CayleyComplex r) (cayleyBasepoint r)) (relSet r))
      (fun idx ↦ Finsupp.single (relIdxEquivRelSet hr idx) (MonoidAlgebra.single 1 1))).hom
      (Finsupp.single (RelIdx.S i) (MonoidAlgebra.single 1 1)) =
      Finsupp.single (relIdxEquivRelSet hr (RelIdx.S i)) (MonoidAlgebra.single 1 1) := by
    simp [Rep.freeLift, Representation.freeLift_single_single]
  rw [h1, presentationC2IsoFree_inv_single, hatE_def]
  have hidx : relIdxEquivRelSet hr (RelIdx.S i) = ⟨relS r i, relS_mem_relSet r i⟩ :=
    Subtype.ext ((relIdxEquivRelSet_apply hr (RelIdx.S i)).trans (relWord_S r i))
  rw [hidx]

/-- Elementary change-of-basis morphism `Rep.free ℤ π₁(Y) (Fin (n - 1) ⊕ Fin (n + 1)) ⟶ C2 r`
sending `inl i ↦ α_i` and `inr k ↦ X̂_k`. -/
def c2FactorHom {n : ℕ} (r : Fin n → ℕ) :
    Rep.free ℤ (FundamentalGroup (CayleyComplex r) (cayleyBasepoint r))
        (Fin (n - 1) ⊕ Fin (n + 1)) ⟶ C2 r :=
  Rep.freeLift ℤ (FundamentalGroup (CayleyComplex r) (cayleyBasepoint r)) (C2 r)
    (Sum.elim (alphaCycle r) (hatX r))

/-- Definitional unfolding of `c2FactorHom`. -/
theorem c2FactorHom_def {n : ℕ} (r : Fin n → ℕ) :
    c2FactorHom r =
      Rep.freeLift ℤ (FundamentalGroup (CayleyComplex r) (cayleyBasepoint r)) (C2 r)
        (Sum.elim (alphaCycle r) (hatX r)) := (rfl)

private lemma c2FactorHom_inl {n : ℕ} (r : Fin n → ℕ) (i : Fin (n - 1)) :
    (c2FactorHom r).hom (Finsupp.single (Sum.inl i) (MonoidAlgebra.single 1 1)) =
      alphaCycle r i := by
  change (C2 r).ρ.freeLift (Sum.elim (alphaCycle r) (hatX r))
      (Finsupp.single (Sum.inl i) (MonoidAlgebra.single 1 1)) = alphaCycle r i
  rw [Representation.freeLift_single_single, map_one, one_apply_eq_self, Sum.elim_inl]
  exact @one_smul ℤ _ _ DistribMulAction.toMulAction (alphaCycle r i)

private lemma c2FactorHom_inr {n : ℕ} (r : Fin n → ℕ) (k : Fin (n + 1)) :
    (c2FactorHom r).hom (Finsupp.single (Sum.inr k) (MonoidAlgebra.single 1 1)) = hatX r k := by
  change (C2 r).ρ.freeLift (Sum.elim (alphaCycle r) (hatX r))
      (Finsupp.single (Sum.inr k) (MonoidAlgebra.single 1 1)) = hatX r k
  rw [Representation.freeLift_single_single, map_one, one_apply_eq_self, Sum.elim_inr]
  exact @one_smul ℤ _ _ DistribMulAction.toMulAction (hatX r k)

/-- Helper computing the target image of $\hat D_i$ under the inverse basis map. -/
private def dImg {n : ℕ} (r : Fin n → ℕ) (i : Fin n) :
    Rep.free ℤ (FundamentalGroup (CayleyComplex r) (cayleyBasepoint r))
      (Fin (n - 1) ⊕ Fin (n + 1)) :=
  let eInl (j : Fin (n - 1)) : Rep.free ℤ (FundamentalGroup (CayleyComplex r) (cayleyBasepoint r))
      (Fin (n - 1) ⊕ Fin (n + 1)) :=
    Finsupp.single (Sum.inl j) (MonoidAlgebra.single 1 1)
  let eInr (k : Fin (n + 1)) : Rep.free ℤ (FundamentalGroup (CayleyComplex r) (cayleyBasepoint r))
      (Fin (n - 1) ⊕ Fin (n + 1)) :=
    Finsupp.single (Sum.inr k) (MonoidAlgebra.single 1 1)
  if h : i.1 < n - 1 then
    eInl ⟨i.1, h⟩ + ∑ k : Fin (n + 1), actRight r (coeffD r i k) (eInr k)
  else
    eInr (Fin.last n) -
      ∑ j : Fin (n - 1),
        (eInl j + ∑ k : Fin (n + 1), actRight r (coeffD r ⟨j.1, by omega⟩ k) (eInr k))

/-- Explicit inverse of `c2FactorHom` implementing the elementary basis transformations for
$n \ge 1$ and $r_i \ge 1$. -/
private def c2FactorInv {n : ℕ} (_hn : 1 ≤ n) {r : Fin n → ℕ} (hr : ∀ i, 1 ≤ r i) :
    C2 r ⟶
      Rep.free ℤ (FundamentalGroup (CayleyComplex r) (cayleyBasepoint r))
        (Fin (n - 1) ⊕ Fin (n + 1)) :=
  let G := FundamentalGroup (CayleyComplex r) (cayleyBasepoint r)
  let F := Rep.free ℤ G (Fin (n - 1) ⊕ Fin (n + 1))
  let eInr (k : Fin (n + 1)) : F := Finsupp.single (Sum.inr k) (MonoidAlgebra.single 1 1)
  (c2IsoFreeRelIdx hr).hom ≫
    Rep.freeLift ℤ G F fun idx ↦ match idx with
      | .R i => dImg r i
      | .S i => eInr i.castSucc - actRight r (1 - algA r i) (dImg r i)

private lemma c2FactorInv_hatD {n : ℕ} (hn : 1 ≤ n) {r : Fin n → ℕ} (hr : ∀ i, 1 ≤ r i)
    (i : Fin n) :
    (c2FactorInv hn hr).hom (hatD r i) = dImg r i := by
  dsimp only [c2FactorInv, Rep.hom_comp, Representation.IntertwiningMap.comp_apply]
  rw [← c2IsoFreeRelIdx_inv_R hr i]
  have hcancel : (c2IsoFreeRelIdx hr).hom.hom
      ((c2IsoFreeRelIdx hr).inv.hom (Finsupp.single (RelIdx.R i) (MonoidAlgebra.single 1 1))) =
      Finsupp.single (RelIdx.R i) (MonoidAlgebra.single 1 1) :=
    congrArg (fun f ↦ f.hom (Finsupp.single (RelIdx.R i) (MonoidAlgebra.single 1 1)))
      (c2IsoFreeRelIdx hr).inv_hom_id
  rw [hcancel]
  simp [Rep.freeLift, Representation.freeLift_single_single]

private lemma c2FactorInv_hatE {n : ℕ} (hn : 1 ≤ n) {r : Fin n → ℕ} (hr : ∀ i, 1 ≤ r i)
    (i : Fin n) :
    (c2FactorInv hn hr).hom (hatE r i) =
      Finsupp.single (Sum.inr i.castSucc) (MonoidAlgebra.single 1 1) -
        actRight r (1 - algA r i) ((c2FactorInv hn hr).hom (hatD r i)) := by
  rw [c2FactorInv_hatD hn hr i]
  dsimp only [c2FactorInv, Rep.hom_comp, Representation.IntertwiningMap.comp_apply]
  rw [← c2IsoFreeRelIdx_inv_S hr i]
  have hcancel : (c2IsoFreeRelIdx hr).hom.hom
      ((c2IsoFreeRelIdx hr).inv.hom (Finsupp.single (RelIdx.S i) (MonoidAlgebra.single 1 1))) =
      Finsupp.single (RelIdx.S i) (MonoidAlgebra.single 1 1) :=
    congrArg (fun f ↦ f.hom (Finsupp.single (RelIdx.S i) (MonoidAlgebra.single 1 1)))
      (c2IsoFreeRelIdx hr).inv_hom_id
  rw [hcancel]
  simp [Rep.freeLift, Representation.freeLift_single_single]

private lemma c2FactorInv_hatX {n : ℕ} (hn : 1 ≤ n) {r : Fin n → ℕ} (hr : ∀ i, 1 ≤ r i)
    (k : Fin (n + 1)) :
    (c2FactorInv hn hr).hom (hatX r k) =
      Finsupp.single (Sum.inr k) (MonoidAlgebra.single 1 1) := by
  let F := Rep.free ℤ (FundamentalGroup (CayleyComplex r) (cayleyBasepoint r))
    (Fin (n - 1) ⊕ Fin (n + 1))
  let eInl (j : Fin (n - 1)) : F := Finsupp.single (Sum.inl j) (MonoidAlgebra.single 1 1)
  let eInr (m : Fin (n + 1)) : F := Finsupp.single (Sum.inr m) (MonoidAlgebra.single 1 1)
  refine Fin.lastCases ?_ (fun i ↦ ?_) k
  · rw [hatX_last, map_sum]
    let iLast : Fin n := ⟨n - 1, by omega⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ iLast)]
    have hlast : (c2FactorInv hn hr).hom (hatD r iLast) =
        eInr (Fin.last n) -
          ∑ j : Fin (n - 1),
            (eInl j + ∑ m : Fin (n + 1), actRight r (coeffD r ⟨j.1, by omega⟩ m) (eInr m)) := by
      rw [c2FactorInv_hatD hn hr iLast, dImg]
      have hnot : ¬ (iLast.1 < n - 1) := by simp [iLast]
      rw [dite_eq_right hnot]
    have herase :
        ∑ i ∈ Finset.univ.erase iLast, (c2FactorInv hn hr).hom (hatD r i) =
          ∑ j : Fin (n - 1),
            (eInl j +
              ∑ m : Fin (n + 1), actRight r (coeffD r ⟨j.1, by omega⟩ m) (eInr m)) := by
      refine Finset.sum_bij (fun (i : Fin n) (hi : i ∈ Finset.univ.erase iLast) ↦
          (⟨i.1, by
            have hne : i ≠ iLast := Finset.ne_of_mem_erase hi
            have hne' : i.1 ≠ n - 1 := fun h ↦ hne (Fin.ext h)
            omega⟩ : Fin (n - 1)))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun a b _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun j _ ↦ ⟨⟨j.1, by omega⟩, Finset.mem_erase.2
          ⟨fun h ↦ by have hv : j.1 = iLast.1 := congrArg Fin.val h; dsimp [iLast] at hv; omega,
            Finset.mem_univ _⟩, Fin.ext rfl⟩)
        (fun i hi ↦ ?_)
      have hne : i ≠ iLast := Finset.ne_of_mem_erase hi
      have hlt : i.1 < n - 1 := by
        have hne' : i.1 ≠ n - 1 := fun h ↦ hne (Fin.ext h)
        omega
      rw [c2FactorInv_hatD hn hr i, dImg, dite_eq_left hlt]
    rw [hlast, herase, sub_add_cancel]
  · rw [hatX_castSucc, map_add, c2FactorInv_hatE hn hr i, actRight_hom r (c2FactorInv hn hr),
      sub_add_cancel]

private lemma c2FactorInv_alphaCycle {n : ℕ} (hn : 1 ≤ n) {r : Fin n → ℕ} (hr : ∀ i, 1 ≤ r i)
    (i : Fin (n - 1)) :
    (c2FactorInv hn hr).hom (alphaCycle r i) =
      Finsupp.single (Sum.inl i) (MonoidAlgebra.single 1 1) := by
  let i' : Fin n := ⟨i.1, by omega⟩
  rw [alphaCycle_def]
  change (c2FactorInv hn hr).hom
      (hatD r i' - ∑ k : Fin (n + 1), actRight r (coeffD r i' k) (hatX r k)) = _
  rw [map_sub, map_sum, c2FactorInv_hatD hn hr i', dImg, dite_eq_left i.2]
  have hsum :
      ∑ k : Fin (n + 1), (c2FactorInv hn hr).hom (actRight r (coeffD r i' k) (hatX r k)) =
        ∑ k : Fin (n + 1),
          actRight r (coeffD r i' k) (Finsupp.single (Sum.inr k) (MonoidAlgebra.single 1 1)) :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [actRight_hom r (c2FactorInv hn hr), c2FactorInv_hatX hn hr k]
  rw [hsum, add_sub_cancel_right]

/-- For $n \ge 1$ and $r_i \ge 1$, the elements $\alpha_1, \dots, \alpha_{n-1},
\hat X_1, \dots, \hat X_{n+1}$ form a free $\mathbb{Z}[\pi_1(Y, y_0)]$-basis of
$C_2(\widetilde Y; \mathbb{Z})$, packaged as a canonical equivariant isomorphism
$$\mathbb{Z}[\pi_1(Y, y_0)]^{\oplus (n - 1)} \oplus \mathbb{Z}[\pi_1(Y, y_0)]^{\oplus (n + 1)}
  \xrightarrow{\;\sim\;} C_2(\widetilde Y; \mathbb{Z}).$$ -/
def c2FactorIso {n : ℕ} (hn : 1 ≤ n) {r : Fin n → ℕ} (hr : ∀ i, 1 ≤ r i) :
    Rep.free ℤ (FundamentalGroup (CayleyComplex r) (cayleyBasepoint r))
        (Fin (n - 1) ⊕ Fin (n + 1)) ≅ C2 r where
  hom := c2FactorHom r
  inv := c2FactorInv hn hr
  hom_inv_id := by
    apply Rep.free_ext
    intro x
    rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, Rep.hom_id,
      Representation.IntertwiningMap.id_apply]
    cases x with
    | inl i => rw [c2FactorHom_inl, c2FactorInv_alphaCycle hn hr i]
    | inr k => rw [c2FactorHom_inr, c2FactorInv_hatX hn hr k]
  inv_hom_id := by
    apply (cancel_epi (c2IsoFreeRelIdx hr).inv).1
    rw [Category.comp_id, ← Category.assoc]
    apply Rep.free_ext
    intro idx
    rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply]
    let F := Rep.free ℤ (FundamentalGroup (CayleyComplex r) (cayleyBasepoint r))
      (Fin (n - 1) ⊕ Fin (n + 1))
    let eInl (j : Fin (n - 1)) : F := Finsupp.single (Sum.inl j) (MonoidAlgebra.single 1 1)
    let eInr (k : Fin (n + 1)) : F := Finsupp.single (Sum.inr k) (MonoidAlgebra.single 1 1)
    have hD_hom : ∀ i : Fin n, (c2FactorHom r).hom ((c2FactorInv hn hr).hom (hatD r i)) =
        hatD r i := by
      intro i
      rw [c2FactorInv_hatD hn hr i, dImg]
      by_cases hlt : i.1 < n - 1
      · rw [dite_eq_left hlt, map_add, map_sum, c2FactorHom_inl]
        have hsum :
            ∑ k : Fin (n + 1), (c2FactorHom r).hom (actRight r (coeffD r i k) (eInr k)) =
              ∑ k : Fin (n + 1), actRight r (coeffD r i k) (hatX r k) :=
          Finset.sum_congr rfl fun k _ ↦ by
            rw [actRight_hom r (c2FactorHom r), c2FactorHom_inr]
        rw [hsum, alphaCycle_def]
        exact sub_add_cancel _ _
      · rw [dite_eq_right hlt, map_sub, map_sum, c2FactorHom_inr, hatX_last]
        let iLast : Fin n := ⟨n - 1, by omega⟩
        have hi_val : i.1 = n - 1 := by omega
        have hi_eq : i = iLast := Fin.ext hi_val
        have hsum_split :
            ∑ j : Fin n, hatD r j =
              hatD r i +
                ∑ j ∈ Finset.univ.erase iLast, hatD r j := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ iLast), hi_eq]
        rw [hsum_split]
        have hsum :
            ∑ j : Fin (n - 1),
                (c2FactorHom r).hom (eInl j +
                  ∑ k : Fin (n + 1), actRight r (coeffD r ⟨j.1, by omega⟩ k) (eInr k)) =
              ∑ j ∈ Finset.univ.erase iLast, hatD r j := by
          refine (Finset.sum_bij (fun (j : Fin (n - 1)) _ ↦ (⟨j.1, by omega⟩ : Fin n))
            (fun j _ ↦ Finset.mem_erase.2
              ⟨fun h ↦ by have hv : j.1 = iLast.1 := congrArg Fin.val h; dsimp [iLast] at hv; omega,
                Finset.mem_univ _⟩)
            (fun a b _ _ h ↦ Fin.ext (Fin.mk.inj h))
            (fun j hj ↦ by
              have hne : j ≠ iLast := Finset.ne_of_mem_erase hj
              have hne' : j.1 ≠ n - 1 := fun h ↦ hne (Fin.ext h)
              exact ⟨⟨j.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            (fun j _ ↦ ?_))
          rw [map_add, map_sum, c2FactorHom_inl]
          have hs :
              ∑ k : Fin (n + 1),
                  (c2FactorHom r).hom (actRight r (coeffD r ⟨j.1, by omega⟩ k) (eInr k)) =
                ∑ k : Fin (n + 1), actRight r (coeffD r ⟨j.1, by omega⟩ k) (hatX r k) :=
            Finset.sum_congr rfl fun k _ ↦ by
              rw [actRight_hom r (c2FactorHom r), c2FactorHom_inr]
          rw [hs, alphaCycle_def]
          exact sub_add_cancel _ _
        rw [hsum, add_sub_cancel_right]
    cases idx with
    | R i =>
      rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, c2IsoFreeRelIdx_inv_R hr i]
      exact hD_hom i
    | S i =>
      rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, c2IsoFreeRelIdx_inv_S hr i,
        c2FactorInv_hatE hn hr i, map_sub, c2FactorHom_inr, hatX_castSucc,
        actRight_hom r (c2FactorHom r), hD_hom i, add_sub_cancel_right]

/-- `c2FactorIso` sends the `Fin (n - 1)` basis vectors to $\alpha_1, \dots, \alpha_{n-1}$ and the
`Fin (n + 1)` basis vectors to $\hat X_1, \dots, \hat X_{n+1}$. -/
theorem c2Basis_factor {n : ℕ} (hn : 1 ≤ n) {r : Fin n → ℕ} (hr : ∀ i, 1 ≤ r i) :
    (∀ i : Fin (n - 1),
      (c2FactorIso hn hr).hom.hom (Finsupp.single (Sum.inl i) (MonoidAlgebra.single 1 1)) =
        alphaCycle r i) ∧
    (∀ k : Fin (n + 1),
      (c2FactorIso hn hr).hom.hom (Finsupp.single (Sum.inr k) (MonoidAlgebra.single 1 1)) =
        hatX r k) :=
  ⟨c2FactorHom_inl r, c2FactorHom_inr r⟩

/-- The equivariant retraction `C2 r ⟶ Rep.free ℤ π₁(Y) (Fin (n - 1))` projecting onto the
$A$-summand in $C_2(\widetilde Y) \cong A \oplus X$. -/
def alphaRetraction {n : ℕ} (hn : 1 ≤ n) {r : Fin n → ℕ} (hr : ∀ i, 1 ≤ r i) :
    C2 r ⟶ Rep.free ℤ (FundamentalGroup (CayleyComplex r) (cayleyBasepoint r)) (Fin (n - 1)) :=
  let G := FundamentalGroup (CayleyComplex r) (cayleyBasepoint r)
  (c2FactorIso hn hr).inv ≫
    Rep.freeLift ℤ G (Rep.free ℤ G (Fin (n - 1)))
      (Sum.elim (fun i ↦ Finsupp.single i (MonoidAlgebra.single 1 1)) (fun _ ↦ 0))

/-- Definitional unfolding of `alphaRetraction`. -/
theorem alphaRetraction_def {n : ℕ} (hn : 1 ≤ n) {r : Fin n → ℕ} (hr : ∀ i, 1 ≤ r i) :
    alphaRetraction hn hr =
      let G := FundamentalGroup (CayleyComplex r) (cayleyBasepoint r)
      (c2FactorIso hn hr).inv ≫
        Rep.freeLift ℤ G (Rep.free ℤ G (Fin (n - 1)))
          (Sum.elim (fun i ↦ Finsupp.single i (MonoidAlgebra.single 1 1)) (fun _ ↦ 0)) := (rfl)

/-- `alphaRetraction` maps each $\alpha_i$ to the $i$-th basis generator of
$\mathbb{Z}[\pi_1(Y)]^{\oplus (n - 1)}$. -/
theorem alphaRetraction_apply {n : ℕ} (hn : 1 ≤ n) {r : Fin n → ℕ} (hr : ∀ i, 1 ≤ r i)
    (i : Fin (n - 1)) :
    (alphaRetraction hn hr).hom (alphaCycle r i) =
      Finsupp.single i (MonoidAlgebra.single 1 1) := by
  dsimp only [alphaRetraction, Rep.hom_comp, Representation.IntertwiningMap.comp_apply]
  change (Rep.freeLift ℤ _ _ _).hom ((c2FactorInv hn hr).hom (alphaCycle r i)) = _
  rw [c2FactorInv_alphaCycle hn hr i]
  simp [Rep.freeLift, Representation.freeLift_single_single]

end CellularChains

/-! ### 4. The Cohomologically 2-Dimensional 3-Complex $Y'$ -/

section D2ThreeComplexSection

/-- The equivariant cycle morphism `Rep.free ℤ π₁(Y) (Fin (n - 1)) ⟶ C2 r` sending the $i$-th
basis element to $\alpha_i$. -/
def alphaFreeHom {n : ℕ} (r : Fin n → ℕ) :
    Rep.free ℤ (FundamentalGroup (CayleyComplex r) (cayleyBasepoint r)) (Fin (n - 1)) ⟶ C2 r :=
  multiDyerFreeHom (cayleyBasepoint r) (alphaCycle r)

/-- Definitional unfolding of `alphaFreeHom`. -/
theorem alphaFreeHom_def {n : ℕ} (r : Fin n → ℕ) :
    alphaFreeHom r = multiDyerFreeHom (cayleyBasepoint r) (alphaCycle r) := (rfl)

/-- `alphaFreeHom` composes with $\partial_2$ to zero when $r_1, \dots, r_n$ are pairwise
coprime. -/
theorem alphaFreeHom_comp_d_eq_zero {n : ℕ} {r : Fin n → ℕ}
    (hcop : Pairwise fun i j ↦ Nat.Coprime (r i) (r j)) :
    alphaFreeHom r ≫
      (TauCeti.universalCoverCellularChainComplexRep (CayleyComplex r) (cayleyBasepoint r) ℤ).d 2 1
      = 0 :=
  multiDyerFreeHom_comp_d_eq_zero (cayleyBasepoint r) (alphaCycle_d_eq_zero hcop)

/-- `alphaFreeHom` is a split monomorphism in `Rep ℤ π₁(Y, y₀)` when $n \ge 1$ and $r_i \ge 1$. -/
theorem isSplitMono_alphaFreeHom {n : ℕ} (hn : 1 ≤ n) {r : Fin n → ℕ} (hr : ∀ i, 1 ≤ r i) :
    IsSplitMono (alphaFreeHom r) :=
  isSplitMono_multiDyerFreeHom (cayleyBasepoint r) (alphaRetraction_apply hn hr)

/-- The finite $3$-complex $Y'$ obtained from the Cayley $2$-complex $Y$ by attaching $n - 1$
$3$-cells $B_1, \dots, B_{n-1}$ with attaching maps representing
$\alpha_1, \dots, \alpha_{n-1} \in \ker(\partial_2) = \pi_2(Y)$. -/
abbrev D2ThreeComplex {n : ℕ} {r : Fin n → ℕ}
    (hcop : Pairwise fun i j ↦ Nat.Coprime (r i) (r j)) : Type :=
  multiDyerThreeComplex (cayleyBasepoint r) (alphaFreeHom r)
    (alphaFreeHom_comp_d_eq_zero hcop)

/-- The canonical vertex basepoint $y'_0$ of `D2ThreeComplex hcop`. -/
abbrev d2Basepoint {n : ℕ} {r : Fin n → ℕ}
    (hcop : Pairwise fun i j ↦ Nat.Coprime (r i) (r j)) : D2ThreeComplex hcop :=
  multiDyerIncl (cayleyBasepoint r) (alphaFreeHom r)
    (alphaFreeHom_comp_d_eq_zero hcop) (cayleyBasepoint r)

/-- Canonical CW complex structure on `D2ThreeComplex hcop`. -/
instance instCWComplexD2ThreeComplex {n : ℕ} {r : Fin n → ℕ}
    (hcop : Pairwise fun i j ↦ Nat.Coprime (r i) (r j)) :
    CWComplex (univ : Set (D2ThreeComplex hcop)) :=
  cwComplexMultiDyerThreeComplex (cayleyBasepoint r)
    (fun _ hm ↦ isEmpty_cell_cayleyComplex r hm)
    (alphaFreeHom r) (alphaFreeHom_comp_d_eq_zero hcop)

/-- `D2ThreeComplex hcop` is a finite CW complex. -/
instance instFiniteD2ThreeComplex {n : ℕ} {r : Fin n → ℕ}
    (hcop : Pairwise fun i j ↦ Nat.Coprime (r i) (r j)) :
    RelCWComplex.Finite (univ : Set (D2ThreeComplex hcop)) :=
  finite_cwComplexMultiDyerThreeComplex (cayleyBasepoint r)
    (fun _ hm ↦ isEmpty_cell_cayleyComplex r hm)
    (alphaFreeHom r) (alphaFreeHom_comp_d_eq_zero hcop)

/-- `D2ThreeComplex hcop` is path-connected. -/
instance instPathConnectedD2ThreeComplex {n : ℕ} {r : Fin n → ℕ}
    (hcop : Pairwise fun i j ↦ Nat.Coprime (r i) (r j)) :
    PathConnectedSpace (D2ThreeComplex hcop) :=
  pathConnectedSpace_multiDyerThreeComplex (cayleyBasepoint r)
    (alphaFreeHom r) (alphaFreeHom_comp_d_eq_zero hcop)

/-- `D2ThreeComplex hcop` has no cells in dimensions $\ge 4$. -/
theorem isEmpty_cell_d2ThreeComplex {n : ℕ} {r : Fin n → ℕ}
    (hcop : Pairwise fun i j ↦ Nat.Coprime (r i) (r j)) {m : ℕ} (hm : 4 ≤ m) :
    IsEmpty (cell (univ : Set (D2ThreeComplex hcop)) m) :=
  isEmpty_cell_multiDyerThreeComplex_of_four_le (cayleyBasepoint r)
    (fun _ hk ↦ isEmpty_cell_cayleyComplex r hk)
    (alphaFreeHom r) (alphaFreeHom_comp_d_eq_zero hcop) hm

/-- `D2ThreeComplex hcop` has $n - 1$ $3$-cells. -/
theorem card_cell_d2ThreeComplex_three {n : ℕ} {r : Fin n → ℕ}
    (hcop : Pairwise fun i j ↦ Nat.Coprime (r i) (r j)) :
    Nat.card (cell (univ : Set (D2ThreeComplex hcop)) 3) = n - 1 := by
  rw [card_cell_multiDyerThreeComplex_three, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Canonical isomorphism $\pi_1(Y', y'_0) \simeq^* G$. -/
def d2ThreeComplexFundamentalGroupEquiv {n : ℕ} {r : Fin n → ℕ}
    (hcop : Pairwise fun i j ↦ Nat.Coprime (r i) (r j)) :
    FundamentalGroup (D2ThreeComplex hcop) (d2Basepoint hcop) ≃* GLGroup r :=
  (multiDyerFundamentalGroupMulEquiv (cayleyBasepoint r) (alphaFreeHom r)
    (alphaFreeHom_comp_d_eq_zero hcop)).trans (cayleyFundamentalGroupMulEquiv r)

/-- For $n \ge 1$ and pairwise coprime $r_i \ge 1$, `D2ThreeComplex hcop` is a Wall D2 complex
(cohomologically $2$-dimensional). -/
theorem isD2Complex_d2ThreeComplex {n : ℕ} (hn : 1 ≤ n) {r : Fin n → ℕ}
    (hr : ∀ i, 1 ≤ r i) (hcop : Pairwise fun i j ↦ Nat.Coprime (r i) (r j)) :
    TauCeti.IsD2Complex (D2ThreeComplex hcop) :=
  isD2Complex_multiDyerThreeComplex (cayleyBasepoint r)
    (fun _ hm ↦ isEmpty_cell_cayleyComplex r hm)
    (alphaFreeHom r) (alphaFreeHom_comp_d_eq_zero hcop) (isSplitMono_alphaFreeHom hn hr)

/-- For $n \ge 1$ and pairwise coprime $r_i \ge 1$, the CW Euler characteristic of
`D2ThreeComplex hcop` is $1 - 2n + 2n - (n - 1) = 2 - n$. -/
theorem cwEulerChar_d2ThreeComplex {n : ℕ} (hn : 1 ≤ n) {r : Fin n → ℕ}
    (hr : ∀ i, 1 ≤ r i) (hcop : Pairwise fun i j ↦ Nat.Coprime (r i) (r j)) :
    TauCeti.cwEulerChar (univ : Set (D2ThreeComplex hcop)) = 2 - (n : ℤ) := by
  rw [cwEulerChar_multiDyerThreeComplex (cayleyBasepoint r)
      (fun _ hm ↦ isEmpty_cell_cayleyComplex r hm)
      (alphaFreeHom r) (alphaFreeHom_comp_d_eq_zero hcop),
    cwEulerChar_cayleyComplex hr, Nat.card_eq_fintype_card, Fintype.card_fin]
  omega

/-- For $n \ge 1$ and pairwise coprime integers $r_1, \dots, r_n \ge 1$ (in particular
$r_i \ge 2$), the finite $3$-complex $Y' = \mathrm{D2ThreeComplex}\,h_{\mathrm{cop}}$ is
cohomologically $2$-dimensional (`TauCeti.IsD2Complex`), has fundamental group isomorphic to
$G \cong \Asterisk_{i=1}^n (C_{r_i} \times \mathbb{Z})$, has $n - 1$ $3$-cells and no cells in
dimensions $\ge 4$, and has CW Euler characteristic $2 - n$. -/
theorem theorem_d2_three_complex {n : ℕ} (hn : 1 ≤ n) {r : Fin n → ℕ}
    (hr : ∀ i, 1 ≤ r i) (hcop : Pairwise fun i j ↦ Nat.Coprime (r i) (r j)) :
    TauCeti.IsD2Complex (D2ThreeComplex hcop) ∧
    (∀ ⦃m : ℕ⦄, 4 ≤ m → IsEmpty (cell (univ : Set (D2ThreeComplex hcop)) m)) ∧
    Nat.card (cell (univ : Set (D2ThreeComplex hcop)) 3) = n - 1 ∧
    Nonempty (FundamentalGroup (D2ThreeComplex hcop) (d2Basepoint hcop) ≃*
      FreeProdCyclicInt r) ∧
    TauCeti.cwEulerChar (univ : Set (D2ThreeComplex hcop)) = 2 - (n : ℤ) :=
  ⟨isD2Complex_d2ThreeComplex hn hr hcop,
   fun _ hm ↦ isEmpty_cell_d2ThreeComplex hcop hm,
   card_cell_d2ThreeComplex_three hcop,
   ⟨(d2ThreeComplexFundamentalGroupEquiv hcop).trans (glGroupEquivFreeProd r)⟩,
   cwEulerChar_d2ThreeComplex hn hr hcop⟩

/-! ### 5. Concrete Intended-Domain Witnesses ($n = 2$ and $n = 3$) -/

private theorem rTwoThree_ge_one (i : Fin 2) : 1 ≤ rTwoThree i := by
  rw [rTwoThree_def]
  fin_cases i <;> decide

/-- Pairwise coprimality of `(2, 3)` for the concrete intended-domain witness. -/
theorem rTwoThree_coprime :
    Pairwise fun i j : Fin 2 ↦ Nat.Coprime (rTwoThree i) (rTwoThree j) := by
  rw [rTwoThree_def]
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · decide
  · decide
  · exact (hij rfl).elim

/-- Concrete intended-domain witness at $n = 2$, $(r_1, r_2) = (2, 3)$:
`D2ThreeComplex rTwoThree_coprime` is a nontrivial finite $3$-dimensional D2 complex with
$1$ $3$-cell, $\pi_1 \simeq^* (C_2 \times \mathbb{Z}) * (C_3 \times \mathbb{Z})$, and
CW Euler characteristic $2 - 2 = 0$. -/
theorem d2ThreeComplex_two_three_witness :
    Nontrivial (D2ThreeComplex rTwoThree_coprime) ∧
    TauCeti.IsD2Complex (D2ThreeComplex rTwoThree_coprime) ∧
    Nat.card (cell (univ : Set (D2ThreeComplex rTwoThree_coprime)) 3) = 1 ∧
    Nonempty (FundamentalGroup (D2ThreeComplex rTwoThree_coprime)
      (d2Basepoint rTwoThree_coprime) ≃* FreeProdCyclicInt rTwoThree) ∧
    TauCeti.cwEulerChar (univ : Set (D2ThreeComplex rTwoThree_coprime)) = 0 := by
  have hmain := theorem_d2_three_complex (by decide : 1 ≤ 2) rTwoThree_ge_one rTwoThree_coprime
  have hnt : Nontrivial (D2ThreeComplex rTwoThree_coprime) := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    have _ : Subsingleton (FundamentalGroup (D2ThreeComplex rTwoThree_coprime)
        (d2Basepoint rTwoThree_coprime)) := inferInstance
    have hsubG : Subsingleton (GLGroup rTwoThree) :=
      (d2ThreeComplexFundamentalGroupEquiv rTwoThree_coprime).symm.toEquiv.subsingleton
    exact @false_of_nontrivial_of_subsingleton (GLGroup rTwoThree)
      nontrivial_glGroup_two_three hsubG
  exact ⟨hnt, hmain.1, hmain.2.2.1, hmain.2.2.2.1, by simpa using hmain.2.2.2.2⟩

/-- The pairwise-coprime parameter tuple $(2, 3, 5)$ for $n = 3$. -/
def rTwoThreeFive : Fin 3 → ℕ := ![2, 3, 5]

/-- Definitional unfolding of `rTwoThreeFive`. -/
theorem rTwoThreeFive_def : rTwoThreeFive = ![2, 3, 5] := (rfl)

private theorem rTwoThreeFive_ge_one (i : Fin 3) : 1 ≤ rTwoThreeFive i := by
  rw [rTwoThreeFive_def]
  fin_cases i <;> decide

/-- Pairwise coprimality of `(2, 3, 5)`. -/
theorem rTwoThreeFive_coprime :
    Pairwise fun i j : Fin 3 ↦ Nat.Coprime (rTwoThreeFive i) (rTwoThreeFive j) := by
  rw [rTwoThreeFive_def]
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | decide

/-- Concrete multi-cell intended-domain witness at $n = 3$, $(r_1, r_2, r_3) = (2, 3, 5)$:
`D2ThreeComplex rTwoThreeFive_coprime` is a nontrivial finite $3$-dimensional D2 complex with
$2$ attached $3$-cells, $\pi_1 \simeq^* (C_2 \times \mathbb{Z}) * (C_3 \times \mathbb{Z}) *
(C_5 \times \mathbb{Z})$, and negative CW Euler characteristic $2 - 3 = -1$. -/
theorem d2ThreeComplex_two_three_five_witness :
    Nontrivial (D2ThreeComplex rTwoThreeFive_coprime) ∧
    TauCeti.IsD2Complex (D2ThreeComplex rTwoThreeFive_coprime) ∧
    Nat.card (cell (univ : Set (D2ThreeComplex rTwoThreeFive_coprime)) 3) = 2 ∧
    Nonempty (FundamentalGroup (D2ThreeComplex rTwoThreeFive_coprime)
      (d2Basepoint rTwoThreeFive_coprime) ≃* FreeProdCyclicInt rTwoThreeFive) ∧
    TauCeti.cwEulerChar (univ : Set (D2ThreeComplex rTwoThreeFive_coprime)) = -1 := by
  have hmain :=
    theorem_d2_three_complex (by decide : 1 ≤ 3) rTwoThreeFive_ge_one rTwoThreeFive_coprime
  have hntG : Nontrivial (GLGroup rTwoThreeFive) := by
    refine ⟨⟨elemB rTwoThreeFive 0, 1, fun h ↦ ?_⟩⟩
    let proj : FreeProdCyclicInt rTwoThreeFive →* Multiplicative ℤ :=
      Monoid.CoprodI.lift fun i ↦ if i = 0 then MonoidHom.snd _ _ else 1
    have hp : proj (glGroupEquivFreeProd rTwoThreeFive (elemB rTwoThreeFive 0)) =
        proj (glGroupEquivFreeProd rTwoThreeFive 1) :=
      congrArg (fun x ↦ proj (glGroupEquivFreeProd rTwoThreeFive x)) h
    rw [glGroupEquivFreeProd_elemB, _root_.map_one (glGroupEquivFreeProd rTwoThreeFive),
      _root_.map_one proj] at hp
    have hval : proj (Monoid.CoprodI.of (M := fun j ↦
          Multiplicative (ZMod (rTwoThreeFive j)) × Multiplicative ℤ)
        ((1 : Multiplicative (ZMod (rTwoThreeFive 0))), Multiplicative.ofAdd (1 : ℤ))) =
        Multiplicative.ofAdd (1 : ℤ) := by
      simp [proj]
    rw [hval] at hp
    exact one_ne_zero (Multiplicative.ofAdd.injective hp)
  have hnt : Nontrivial (D2ThreeComplex rTwoThreeFive_coprime) := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    have _ : Subsingleton (FundamentalGroup (D2ThreeComplex rTwoThreeFive_coprime)
        (d2Basepoint rTwoThreeFive_coprime)) := inferInstance
    have hsubG : Subsingleton (GLGroup rTwoThreeFive) :=
      (d2ThreeComplexFundamentalGroupEquiv rTwoThreeFive_coprime).symm.toEquiv.subsingleton
    exact @false_of_nontrivial_of_subsingleton (GLGroup rTwoThreeFive) hntG hsubG
  exact ⟨hnt, hmain.1, hmain.2.2.1, hmain.2.2.2.1, by norm_num [hmain.2.2.2.2]⟩

end D2ThreeComplexSection

end Papers.arxiv_2308_12930

end
