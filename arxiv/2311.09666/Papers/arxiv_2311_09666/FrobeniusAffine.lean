module

public import TauCeti.GroupTheory.SpecificGroups.Affine.Basic
public import PaperLib.GroupTheory.SpecificGroups.Affine
public import TauCeti.RepresentationTheory.FrobeniusGroup.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Data.Nat.Totient
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.AdjoinRoot

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Gyurki, Sona Pavlikova, Jozef Siran,
   "Orientably-regular embeddings of complete multigraphs", arXiv:2311.09666,
   https://arxiv.org/abs/2311.09666, DOI: https://doi.org/10.1016/j.jctb.2024.11.004. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Affine Groups $\mathrm{AGL}(1, q)$, Primitive Polynomials, and Frobenius Classification

Finite-field, companion-matrix, and Frobenius-group foundations for orientably-regular embeddings
of simple complete graphs $K_q$ and their $t$-inflations $K_q^{(t)}$ in `arXiv:2311.09666`.

## Main declarations

- `expectedFaceLen`: expected face length $\ell$ of an orientably-regular embedding of $K_q$.
- `IsMonicPrimitivePoly`, `isMonicPrimitivePoly_minpoly`,
  `isMonicPrimitivePoly_iff_exists_primitive`, `isMonicPrimitivePoly_eval_one_ne_zero`,
  `card_isMonicPrimitivePoly`: monic primitive polynomials over $\mathbb{F}_p$ and their count
  $\varphi(p^k - 1)/k$.
- `companionTranspose`, `companionTranspose_mulVec_single_lt`,
  `companionTranspose_mulVec_single_last`, `charpoly_companionTranspose`, `powerBasisEquiv`,
  `powerBasisEquiv_companionTranspose_mulVec`, `orderOf_companionTranspose`,
  `isUnit_companionTranspose`: transpose companion matrix $A$ and its power-basis action.
- `affineU`, `affineV`, `affineVq`, `affineU_mul_affineV`, `affineU_mul_affineV_sq`,
  `affineU_mul_affineV_ne_one`, `orderOf_affineV`, `orderOf_affineU`,
  `affineU_mul_affineV_mul_affineVq`, `conj_affineV_pow_trans`, `closure_affineU_affineV_eq_top`,
  `affine_trans_pow_char`, `affine_trans_comm`, `affine_W_relator`,
  `exists_mulAut_affine_iff_minpoly_eq`: canonical generators $(u, v)$ of
  `TauCeti.AffineGroup (GaloisField p k)`, orders, relators, and isomorphism criterion.
- `frobenius_cyclic_complement_isPrimePow`, `frobenius_cyclic_complement_affine`,
  `frobenius_cyclic_complement_affine_with_involution`: classification of finite Frobenius groups
  of order $r(r - 1)$ with a cyclic complement of order $r - 1$.
- `not_exists_mulAut_inv_affine`, `exists_mulAut_swap_affine_iff`: chirality for $q \ge 5$ and
  self-duality characterization ($q \in \{5, 9\}$ for $q > 4$) in $\mathrm{AGL}(1, q)$.

## Source correspondence

- `main.tex` (`arXiv:2311.09666`):
  - Section 3: `expectedFaceLen`.
  - Section 4 (`\label{sec:simple}`, `\eqref{eq:m}`–`\eqref{eq:long}`):
    `IsMonicPrimitivePoly`, `card_isMonicPrimitivePoly`, `companionTranspose`, `powerBasisEquiv`,
    `orderOf_companionTranspose`, `charpoly_companionTranspose`, `affineU`, `affineV`, `affineVq`,
    `orderOf_affineU`, `orderOf_affineV`, `affine_W_relator`,
    `exists_mulAut_affine_iff_minpoly_eq`, `frobenius_cyclic_complement_affine`.
  - Section 7:
    `not_exists_mulAut_inv_affine`, `exists_mulAut_swap_affine_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_09666

open Polynomial

/-! ### Section 1: Expected face length of orientably-regular simple complete maps -/

/-- Expected face length $\ell$ of an orientably-regular embedding of $K_q$: $\ell = q$ for
$q \in \{2, 3\}$, $\ell = (q - 1)/2$ for $q \equiv 3 \pmod 4$ with $q \ne 3$, and $\ell = q - 1$
otherwise. -/
def expectedFaceLen (q : ℕ) : ℕ :=
  if q = 2 ∨ q = 3 then q else if q % 4 = 3 then (q - 1) / 2 else q - 1

@[simp] theorem expectedFaceLen_two : expectedFaceLen 2 = 2 := by decide
@[simp] theorem expectedFaceLen_three : expectedFaceLen 3 = 3 := by decide

@[simp]
theorem expectedFaceLen_of_even {q : ℕ} (hq : Even q) (hne : q ≠ 2) :
    expectedFaceLen q = q - 1 := by
  obtain ⟨m, rfl⟩ := hq; unfold expectedFaceLen; split_ifs <;> omega

@[simp]
theorem expectedFaceLen_of_mod_four_eq_one {q : ℕ} (hq : q % 4 = 1) :
    expectedFaceLen q = q - 1 := by
  unfold expectedFaceLen; split_ifs <;> omega

@[simp]
theorem expectedFaceLen_of_mod_four_eq_three {q : ℕ} (hq : q % 4 = 3) (hne : q ≠ 3) :
    expectedFaceLen q = (q - 1) / 2 := by
  unfold expectedFaceLen; split_ifs <;> omega

/-! ### Section 2: Monic primitive polynomials over $\mathbb{F}_p$ -/

section PrimitivePolynomials

/-- A polynomial $\mu \in \mathbb{F}_p[X]$ is a monic primitive polynomial of degree $k$ if it is
monic, irreducible of degree $k$, and every root of $\mu$ in $\mathbb{F}_{p^k}$ has multiplicative
order $p^k - 1$. -/
def IsMonicPrimitivePoly (p k : ℕ) [Fact p.Prime] (μ : Polynomial (ZMod p)) : Prop :=
  μ.Monic ∧ μ.natDegree = k ∧ Irreducible μ ∧
    ∀ α : GaloisField p k, Polynomial.aeval α μ = 0 → orderOf α = p ^ k - 1

private lemma one_le_of_orderOf_eq_pow_sub_one {p k : ℕ} [Fact p.Prime]
    {ξ : (GaloisField p k)ˣ} (hξ : orderOf ξ = p ^ k - 1) : 1 ≤ k := by
  by_contra hk
  have hk0 : k = 0 := by omega
  subst hk0
  simp only [pow_zero, Nat.sub_self] at hξ
  have hpos : 0 < orderOf ξ := orderOf_pos ξ
  omega

private lemma mem_powers_of_primitive {p k : ℕ} [Fact p.Prime]
    {ξ : (GaloisField p k)ˣ} (hξ : orderOf ξ = p ^ k - 1) (u : (GaloisField p k)ˣ) :
    ∃ n : ℕ, ξ ^ n = u := by
  have hk0 : k ≠ 0 := Nat.one_le_iff_ne_zero.mp (one_le_of_orderOf_eq_pow_sub_one hξ)
  have hcard : Nat.card (GaloisField p k)ˣ = p ^ k - 1 := by
    rw [Nat.card_units, GaloisField.card p k hk0]
  have htop : Subgroup.zpowers ξ = ⊤ :=
    Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hξ, hcard])
  exact (mem_powers_iff_mem_zpowers (x := ξ) (y := u)).mpr (htop ▸ Subgroup.mem_top u)

private lemma algebra_adjoin_eq_top {p k : ℕ} [Fact p.Prime]
    {ξ : (GaloisField p k)ˣ} (hξ : orderOf ξ = p ^ k - 1) :
    Algebra.adjoin (ZMod p) {(ξ : GaloisField p k)} = ⊤ := by
  rw [eq_top_iff]; intro y _
  by_cases hy : y = 0
  · exact hy ▸ zero_mem _
  · obtain ⟨n, hn⟩ := mem_powers_of_primitive hξ (Units.mk0 y hy)
    have hyn : (ξ : GaloisField p k) ^ n = y := by simpa using congrArg Units.val hn
    exact hyn ▸ pow_mem (Algebra.subset_adjoin (Set.mem_singleton _)) n

private lemma intermediateField_adjoin_eq_top {p k : ℕ} [Fact p.Prime]
    {ξ : (GaloisField p k)ˣ} (hξ : orderOf ξ = p ^ k - 1) :
    IntermediateField.adjoin (ZMod p) {(ξ : GaloisField p k)} = ⊤ := by
  rw [eq_top_iff]; intro y _
  have hmem : y ∈ Algebra.adjoin (ZMod p) {(ξ : GaloisField p k)} :=
    algebra_adjoin_eq_top hξ ▸ Algebra.mem_top
  exact (IntermediateField.algebra_adjoin_le_adjoin (ZMod p) _) hmem

/-- The minimal polynomial over $\mathbb{F}_p$ of a primitive unit $\xi \in \mathbb{F}_{p^k}^\times$
is a monic primitive polynomial of degree $k$. -/
theorem isMonicPrimitivePoly_minpoly {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    {ξ : (GaloisField p k)ˣ} (hξ : orderOf ξ = p ^ k - 1) :
    IsMonicPrimitivePoly p k (minpoly (ZMod p) (ξ : GaloisField p k)) := by
  set x : GaloisField p k := (ξ : GaloisField p k)
  have hx_int : IsIntegral (ZMod p) x := Algebra.IsIntegral.isIntegral x
  have hk0 : k ≠ 0 := Nat.one_le_iff_ne_zero.mp hk
  refine ⟨minpoly.monic hx_int, ?_, minpoly.irreducible hx_int, fun α hα ↦ ?_⟩
  · have hdeg := IntermediateField.adjoin.finrank hx_int
    rw [intermediateField_adjoin_eq_top hξ, IntermediateField.finrank_top'] at hdeg
    rw [← hdeg, GaloisField.finrank p hk0]
  · have hmin : minpoly (ZMod p) α = minpoly (ZMod p) x :=
      (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hx_int) hα
        (minpoly.monic hx_int)).symm
    obtain ⟨σ, hσ⟩ := (Normal.minpoly_eq_iff_mem_orbit (F := ZMod p) (E := GaloisField p k)).mp hmin
    have hσ' : σ x = α := hσ
    have hord : orderOf (σ x) = orderOf x := MulEquiv.orderOf_eq σ.toMulEquiv x
    rw [← hσ', hord, orderOf_units, hξ]

/-- A polynomial $\mu \in \mathbb{F}_p[X]$ is a monic primitive polynomial of degree $k \ge 1$ if
and only if it is the minimal polynomial of some primitive unit
$\xi \in \mathbb{F}_{p^k}^\times$. -/
theorem isMonicPrimitivePoly_iff_exists_primitive {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    {μ : Polynomial (ZMod p)} :
    IsMonicPrimitivePoly p k μ ↔
      ∃ ξ : (GaloisField p k)ˣ,
        orderOf ξ = p ^ k - 1 ∧ minpoly (ZMod p) (ξ : GaloisField p k) = μ := by
  refine ⟨fun hμ ↦ ?_, fun ⟨ξ, hξ, hmin⟩ ↦ hmin ▸ isMonicPrimitivePoly_minpoly hk hξ⟩
  rcases hμ with ⟨hmon, hdeg, hirr, hroots⟩
  have : Fact (Irreducible μ) := ⟨hirr⟩
  let pb := AdjoinRoot.powerBasis hirr.ne_zero
  have hfin : Module.finrank (ZMod p) (AdjoinRoot μ) = k := by
    rw [pb.finrank, AdjoinRoot.powerBasis_dim, hdeg]
  have : Finite (AdjoinRoot μ) := Finite.of_equiv _ pb.basis.equivFun.symm.toEquiv
  have hcard : Nat.card (AdjoinRoot μ) = p ^ k := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod, hfin]
  let e : AdjoinRoot μ ≃ₐ[ZMod p] GaloisField p k := GaloisField.algEquivGaloisField p k hcard
  let α : GaloisField p k := e (AdjoinRoot.root μ)
  have hα_root : Polynomial.aeval α μ = 0 := by
    change Polynomial.aeval (e.toAlgHom (AdjoinRoot.root μ)) μ = 0
    rw [Polynomial.aeval_algHom_apply, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero]
  have hord : orderOf α = p ^ k - 1 := hroots α hα_root
  have hα_ne : α ≠ 0 := by
    intro h0; rw [h0, orderOf_zero] at hord
    have hpow : 2 ≤ p ^ k := le_trans (Fact.out : p.Prime).two_le
      (Nat.le_self_pow (Nat.one_le_iff_ne_zero.mp hk) p)
    omega
  refine ⟨Units.mk0 α hα_ne, ?_, (minpoly.eq_of_irreducible_of_monic hirr hα_root hmon).symm⟩
  rw [← orderOf_units]; exact hord

/-- A monic primitive polynomial over $\mathbb{F}_p$ of degree $k$ with $p^k > 2$ does not vanish
at $1$. -/
theorem isMonicPrimitivePoly_eval_one_ne_zero {p k : ℕ} [Fact p.Prime] {μ : Polynomial (ZMod p)}
    (hμ : IsMonicPrimitivePoly p k μ) (hq : 2 < p ^ k) : μ.eval 1 ≠ 0 := by
  intro h1
  have haeval : Polynomial.aeval (1 : GaloisField p k) μ = 0 := by
    rw [show (1 : GaloisField p k) = algebraMap (ZMod p) (GaloisField p k) 1 from (map_one _).symm,
      Polynomial.aeval_algebraMap_apply]
    have h1' : Polynomial.aeval (1 : ZMod p) μ = 0 := by
      simpa [Polynomial.aeval_def, Polynomial.eval₂_id] using h1
    rw [h1', map_zero]
  have hord := hμ.2.2.2 1 haeval
  rw [orderOf_one] at hord
  omega

/-- The number of monic primitive polynomials of degree $k \ge 1$ over $\mathbb{F}_p$ equals
$\varphi(p^k - 1) / k$. -/
theorem card_isMonicPrimitivePoly (p k : ℕ) [Fact p.Prime] (hk : 1 ≤ k) :
    Nat.card { μ : Polynomial (ZMod p) // IsMonicPrimitivePoly p k μ } =
      Nat.totient (p ^ k - 1) / k := by
  classical
  have hk0 : k ≠ 0 := Nat.one_le_iff_ne_zero.mp hk
  let S := { ξ : (GaloisField p k)ˣ // orderOf ξ = p ^ k - 1 }
  let T := { μ : Polynomial (ZMod p) // IsMonicPrimitivePoly p k μ }
  let f : S → T := fun ξ ↦
    ⟨minpoly (ZMod p) (ξ.1 : GaloisField p k), isMonicPrimitivePoly_minpoly hk ξ.2⟩
  have hf_surj : Function.Surjective f := fun ⟨μ, hμ⟩ ↦ by
    obtain ⟨ξ, hξ, hmin⟩ := (isMonicPrimitivePoly_iff_exists_primitive hk).mp hμ
    exact ⟨⟨ξ, hξ⟩, Subtype.ext hmin⟩
  have : Fintype (GaloisField p k) := Fintype.ofFinite _
  have : Fintype (GaloisField p k)ˣ := Fintype.ofFinite _
  have : Fintype S := Fintype.ofFinite S
  have : Finite T := Finite.of_surjective f hf_surj
  have : Fintype T := Fintype.ofFinite T
  have hcardS : Fintype.card S = Nat.totient (p ^ k - 1) := by
    have hcardU : Fintype.card (GaloisField p k)ˣ = p ^ k - 1 := by
      rw [← Nat.card_eq_fintype_card, Nat.card_units, GaloisField.card p k hk0]
    simpa [S, Fintype.card_subtype] using
      IsCyclic.card_orderOf_eq_totient (α := (GaloisField p k)ˣ) (d := p ^ k - 1) (hcardU ▸ dvd_rfl)
  have hfiber : ∀ μ : T, Fintype.card { ξ : S // f ξ = μ } = k := fun μ ↦ by
    obtain ⟨ξ₀, hξ₀⟩ := hf_surj μ
    let frob := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) (GaloisField p k)
    have hbij := FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow (ZMod p) (GaloisField p k)
    let g : Fin (Module.finrank (ZMod p) (GaloisField p k)) → { ξ : S // f ξ = μ } := fun j ↦
      ⟨⟨Units.map (frob ^ j.1).toMonoidHom ξ₀.1, by
          rw [← orderOf_units]
          change orderOf ((frob ^ j.1).toMulEquiv (ξ₀.1 : GaloisField p k)) = _
          rw [MulEquiv.orderOf_eq, orderOf_units, ξ₀.2]⟩,
        Subtype.ext ((minpoly.algEquiv_eq (frob ^ j.1) (ξ₀.1 : GaloisField p k)).trans
          (congrArg Subtype.val hξ₀))⟩
    have hg_bij : Function.Bijective g := by
      refine ⟨fun i j hij ↦ hbij.1 (AlgEquiv.ext fun x ↦ ?_), fun ⟨ξ, hξ⟩ ↦ ?_⟩
      · have hval : (frob ^ i.1) (ξ₀.1 : GaloisField p k) =
            (frob ^ j.1) (ξ₀.1 : GaloisField p k) := by
          simpa [g] using congrArg (fun z : { ξ : S // f ξ = μ } ↦ (z.1.1 : GaloisField p k)) hij
        have hle : Algebra.adjoin (ZMod p) {(ξ₀.1 : GaloisField p k)} ≤
            AlgHom.equalizer (frob ^ i.1).toAlgHom (frob ^ j.1).toAlgHom :=
          Algebra.adjoin_le (by rintro _ rfl; exact hval)
        exact (algebra_adjoin_eq_top ξ₀.2 ▸ hle) trivial
      · have hmin : minpoly (ZMod p) (ξ.1 : GaloisField p k) =
            minpoly (ZMod p) (ξ₀.1 : GaloisField p k) := congrArg Subtype.val (hξ.trans hξ₀.symm)
        obtain ⟨σ, hσ⟩ :=
          (Normal.minpoly_eq_iff_mem_orbit (F := ZMod p) (E := GaloisField p k)).mp hmin
        obtain ⟨j, rfl⟩ := hbij.2 σ
        exact ⟨j, Subtype.ext (Subtype.ext (Units.ext hσ))⟩
    rw [← Fintype.card_congr (Equiv.ofBijective g hg_bij), Fintype.card_fin,
      GaloisField.finrank p hk0]
  have hsum : Fintype.card S = Fintype.card T * k := by
    rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv f), Fintype.card_sigma]
    simp [hfiber]
  rw [Nat.card_eq_fintype_card, ← hcardS, hsum, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hk0)]

end PrimitivePolynomials

/-! ### Section 3: Transpose companion matrix and power-basis equivalence -/

section CompanionMatrix

/-- The transpose of the companion matrix of $\mu(X) = X^k + \sum_{i=0}^{k-1} a_i X^i$:
entries are $1$ on the subdiagonal, $-a_i$ in the last column, and $0$ elsewhere. -/
def companionTranspose {R : Type*} [CommRing R] (k : ℕ) (μ : Polynomial R) :
    Matrix (Fin k) (Fin k) R :=
  Matrix.of fun i j ↦
    if j.val + 1 = k then -μ.coeff i.val else if i.val = j.val + 1 then 1 else 0

/-- Multiplication by `companionTranspose k μ` shifts $e_i \mapsto e_{i+1}$ for $i + 1 < k$. -/
theorem companionTranspose_mulVec_single_lt {R : Type*} [CommRing R] {k : ℕ}
    (μ : Polynomial R) (i : Fin k) (hi : i.val + 1 < k) :
    (companionTranspose k μ).mulVec (Pi.single i 1) = Pi.single ⟨i.val + 1, hi⟩ 1 := by
  ext r
  simp only [Matrix.mulVec, dotProduct, companionTranspose, Matrix.of_apply, Pi.single_apply]
  rw [Finset.sum_eq_single i]
  · simp only [Nat.ne_of_lt hi, ↓reduceIte, mul_one]
    by_cases hr : r = ⟨i.val + 1, hi⟩
    · subst hr; simp
    · have hne : r.val ≠ i.val + 1 := fun h ↦ hr (Fin.ext h)
      simp [hr, hne]
  · intro j _ hj; simp [hj]
  · intro hi'; exact absurd (Finset.mem_univ i) hi'

/-- Multiplication by `companionTranspose k μ` maps $e_{k-1}$ to $(-a_0, \dots, -a_{k-1})^\top$. -/
theorem companionTranspose_mulVec_single_last {R : Type*} [CommRing R] {k : ℕ}
    (μ : Polynomial R) (hk : 0 < k) :
    (companionTranspose k μ).mulVec (Pi.single ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ 1) =
      fun i ↦ -μ.coeff i.val := by
  ext r
  simp only [Matrix.mulVec, dotProduct, companionTranspose, Matrix.of_apply, Pi.single_apply]
  rw [Finset.sum_eq_single ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩]
  · have hk1 : k - 1 + 1 = k := by omega
    simp [hk1]
  · intro j _ hj; simp [hj]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma companionTranspose_pow_mulVec_single_zero {R : Type*} [CommRing R] {k : ℕ}
    (μ : Polynomial R) (hk : 0 < k) (i : Fin k) :
    ((companionTranspose k μ) ^ i.val).mulVec (Pi.single ⟨0, hk⟩ 1) = Pi.single i 1 := by
  rcases i with ⟨n, hn⟩
  induction n with
  | zero => rw [pow_zero, Matrix.one_mulVec]
  | succ m ih =>
    have hm : m < k := Nat.lt_of_succ_lt hn
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih hm]
    exact companionTranspose_mulVec_single_lt μ ⟨m, hm⟩ hn

private lemma sum_coeff_pow_mulVec_single_zero {R : Type*} [CommRing R] {k : ℕ}
    (μ f : Polynomial R) (hk : 0 < k) (i : Fin k) :
    (∑ j ∈ Finset.range k,
      (f.coeff j • (companionTranspose k μ ^ j)).mulVec (Pi.single ⟨0, hk⟩ 1)) i =
      f.coeff i.val := by
  rw [Finset.sum_apply, ← Fin.sum_univ_eq_sum_range]
  have hterm : ∀ j : Fin k,
      ((f.coeff j.val • companionTranspose k μ ^ j.val).mulVec (Pi.single ⟨0, hk⟩ 1)) i =
        if i = j then f.coeff j.val else 0 := fun j ↦ by
    rw [Matrix.smul_mulVec, Pi.smul_apply, companionTranspose_pow_mulVec_single_zero μ hk j,
      Pi.single_apply]
    split_ifs <;> simp
  simp [hterm]

private lemma aeval_companionTranspose_self {R : Type*} [CommRing R] {k : ℕ}
    {μ : Polynomial R} (hmon : μ.Monic) (hdeg : μ.natDegree = k) :
    Polynomial.aeval (companionTranspose k μ) μ = 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · ext i; exact Fin.elim0 i
  · apply Matrix.ext_of_mulVec_single
    intro j
    have hcomm :
        Commute (Polynomial.aeval (companionTranspose k μ) μ) (companionTranspose k μ) := by
      rw [Polynomial.aeval_eq_sum_range]
      exact Commute.sum_left _ _ _ fun i _ ↦ Commute.smul_left (Commute.pow_self _ i) _
    rw [Matrix.zero_mulVec, ← companionTranspose_pow_mulVec_single_zero μ hk j,
      Matrix.mulVec_mulVec, Commute.eq (Commute.pow_right hcomm _), ← Matrix.mulVec_mulVec]
    suffices h0 : (Polynomial.aeval (companionTranspose k μ) μ).mulVec (Pi.single ⟨0, hk⟩ 1) = 0 by
      rw [h0, Matrix.mulVec_zero]
    rw [Polynomial.aeval_eq_sum_range, hdeg, Finset.sum_range_succ,
      show μ.coeff k = 1 by rw [← hdeg]; exact hmon.coeff_natDegree,
      one_smul, Matrix.add_mulVec, Matrix.sum_mulVec]
    have hpowk : (companionTranspose k μ ^ k).mulVec (Pi.single ⟨0, hk⟩ 1) =
        fun i ↦ -μ.coeff i.val := by
      have hkpow : companionTranspose k μ ^ k =
          companionTranspose k μ * companionTranspose k μ ^ (k - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (Nat.succ_le_of_lt hk)]
      rw [hkpow, ← Matrix.mulVec_mulVec,
        companionTranspose_pow_mulVec_single_zero μ hk ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩,
        companionTranspose_mulVec_single_last μ hk]
    ext i
    rw [Pi.add_apply, sum_coeff_pow_mulVec_single_zero μ μ hk i, hpowk, add_neg_cancel,
      Pi.zero_apply]

/-- The characteristic polynomial of `companionTranspose k μ` for a monic degree-$k$ polynomial
$\mu$ over a field equals $\mu$. -/
theorem charpoly_companionTranspose {F : Type*} [Field F] {k : ℕ} {μ : Polynomial F}
    (hmon : μ.Monic) (hdeg : μ.natDegree = k) :
    (companionTranspose k μ).charpoly = μ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hμ1 : μ = 1 := Polynomial.eq_one_of_monic_natDegree_zero hmon hdeg
    have hch1 : (companionTranspose 0 μ).charpoly = 1 :=
      Polynomial.eq_one_of_monic_natDegree_zero (Matrix.charpoly_monic _) (by simp)
    rw [hch1, hμ1]
  · set A := companionTranspose k μ
    have hdvd_char : minpoly F A ∣ A.charpoly := Matrix.minpoly_dvd_charpoly A
    have hdvd_μ : minpoly F A ∣ μ := minpoly.dvd F A (aeval_companionTranspose_self hmon hdeg)
    have hdeg_le : k ≤ (minpoly F A).natDegree := by
      by_contra hlt; push Not at hlt
      have hae := minpoly.aeval F A
      have hcoeff : ∀ i : Fin k, (minpoly F A).coeff i.val = 0 := fun i ↦ by
        have h := congrFun (congrArg (·.mulVec (Pi.single ⟨0, hk⟩ 1)) hae) i
        rw [Polynomial.aeval_eq_sum_range' hlt, Matrix.sum_mulVec,
          sum_coeff_pow_mulVec_single_zero μ (minpoly F A) hk i, Matrix.zero_mulVec,
          Pi.zero_apply] at h
        exact h
      exact minpoly.ne_zero (Matrix.isIntegral A)
        (Polynomial.leadingCoeff_eq_zero.mp (hcoeff ⟨(minpoly F A).natDegree, hlt⟩))
    have hchar_deg : A.charpoly.natDegree = k := by simp [Matrix.charpoly_natDegree_eq_dim]
    have hmin_mon : (minpoly F A).Monic := minpoly.monic (Matrix.isIntegral A)
    have h1 := Polynomial.eq_of_monic_of_dvd_of_natDegree_le hmin_mon (Matrix.charpoly_monic A)
      hdvd_char (hchar_deg.le.trans hdeg_le)
    have h2 := Polynomial.eq_of_monic_of_dvd_of_natDegree_le hmin_mon hmon
      hdvd_μ (hdeg.le.trans hdeg_le)
    exact h1.trans h2.symm

/-- The $\mathbb{F}_p$-linear equivalence $(\mathbb{F}_p)^k \simeq \mathbb{F}_{p^k}$ sending the
$i$-th standard basis vector to $\xi^i$ for a primitive unit $\xi \in \mathbb{F}_{p^k}^\times$. -/
noncomputable def powerBasisEquiv {p k : ℕ} [Fact p.Prime] (ξ : (GaloisField p k)ˣ)
    (hξ : orderOf ξ = p ^ k - 1) : (Fin k → ZMod p) ≃ₗ[ZMod p] GaloisField p k := by
  let L : (Fin k → ZMod p) →ₗ[ZMod p] GaloisField p k :=
    { toFun := fun v ↦ ∑ i : Fin k, v i • ((ξ : GaloisField p k) ^ i.val)
      map_add' := fun v w ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
  have hk : 1 ≤ k := one_le_of_orderOf_eq_pow_sub_one hξ
  have hk0 : k ≠ 0 := Nat.one_le_iff_ne_zero.mp hk
  have hL_inj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    let f : Polynomial (ZMod p) := ∑ i : Fin k, Polynomial.C (v i) * Polynomial.X ^ i.val
    have haeval : Polynomial.aeval (ξ : GaloisField p k) f = 0 := by
      have hL : L v = ∑ i : Fin k, algebraMap (ZMod p) (GaloisField p k) (v i) *
          (ξ : GaloisField p k) ^ i.val := by simp [L, Algebra.smul_def]
      simpa [f, map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow, hL] using hv
    have hdvd : minpoly (ZMod p) (ξ : GaloisField p k) ∣ f := minpoly.dvd _ _ haeval
    have hf0 : f = 0 := by
      by_contra hne
      have hle : k ≤ f.natDegree :=
        (isMonicPrimitivePoly_minpoly hk hξ).2.1 ▸ Polynomial.natDegree_le_of_dvd hdvd hne
      have hlt : f.natDegree < k := by
        refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
        rw [Finset.fold_max_lt]
        exact ⟨Nat.pos_of_ne_zero hk0, fun i _ ↦
          (Polynomial.natDegree_C_mul_X_pow_le (v i) i.val).trans_lt i.isLt⟩
      omega
    ext i
    have hci := congrArg (Polynomial.lcoeff (ZMod p) i.val) hf0
    rw [map_sum, map_zero] at hci
    rw [Finset.sum_eq_single i] at hci
    · simpa [Polynomial.lcoeff_apply] using hci
    · intro j _ hj; simp [Polynomial.lcoeff_apply, Fin.val_injective.ne hj.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hL_bij : Function.Bijective L := by
    have : Fintype (GaloisField p k) := Fintype.ofFinite _
    refine (Fintype.bijective_iff_injective_and_card L).mpr ⟨hL_inj, ?_⟩
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, ← Nat.card_eq_fintype_card,
      GaloisField.card p k hk0]
  exact LinearEquiv.ofBijective L hL_bij

@[simp]
theorem powerBasisEquiv_apply {p k : ℕ} [Fact p.Prime] (ξ : (GaloisField p k)ˣ)
    (hξ : orderOf ξ = p ^ k - 1) (v : Fin k → ZMod p) :
    powerBasisEquiv ξ hξ v = ∑ i : Fin k, v i • ((ξ : GaloisField p k) ^ i.val) := by
  rfl

theorem powerBasisEquiv_single {p k : ℕ} [Fact p.Prime] (ξ : (GaloisField p k)ˣ)
    (hξ : orderOf ξ = p ^ k - 1) (i : Fin k) :
    powerBasisEquiv ξ hξ (Pi.single i 1) = (ξ : GaloisField p k) ^ i.val := by
  rw [powerBasisEquiv_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Under `powerBasisEquiv ξ hξ`, left multiplication by `companionTranspose k (minpoly (ZMod p) ξ)`
corresponds to field multiplication by $\xi$ in $\mathbb{F}_{p^k}$. -/
theorem powerBasisEquiv_companionTranspose_mulVec {p k : ℕ} [Fact p.Prime]
    (ξ : (GaloisField p k)ˣ) (hξ : orderOf ξ = p ^ k - 1) (v : Fin k → ZMod p) :
    powerBasisEquiv ξ hξ
        ((companionTranspose k (minpoly (ZMod p) (ξ : GaloisField p k))).mulVec v) =
      (ξ : GaloisField p k) * powerBasisEquiv ξ hξ v := by
  set μ := minpoly (ZMod p) (ξ : GaloisField p k)
  have hk : 1 ≤ k := one_le_of_orderOf_eq_pow_sub_one hξ
  have hμ := isMonicPrimitivePoly_minpoly hk hξ
  have hsingle : ∀ i : Fin k,
      powerBasisEquiv ξ hξ ((companionTranspose k μ).mulVec (Pi.single i 1)) =
        (ξ : GaloisField p k) * powerBasisEquiv ξ hξ (Pi.single i 1) := fun i ↦ by
    by_cases hi : i.val + 1 < k
    · rw [companionTranspose_mulVec_single_lt μ i hi, powerBasisEquiv_single,
        powerBasisEquiv_single, pow_succ']
    · have hi_lt := i.isLt
      have hi_val : i.val = k - 1 := by omega
      have hi_eq : i = ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ := Fin.ext hi_val
      rw [hi_eq, companionTranspose_mulVec_single_last μ hk, powerBasisEquiv_apply,
        powerBasisEquiv_single, ← pow_succ', Nat.sub_add_cancel hk]
      have hroot : Polynomial.aeval (ξ : GaloisField p k) μ = 0 := minpoly.aeval _ _
      rw [Polynomial.aeval_eq_sum_range, hμ.2.1, Finset.sum_range_succ,
        show μ.coeff k = 1 by rw [← hμ.2.1]; exact hμ.1.coeff_natDegree,
        one_smul, ← Fin.sum_univ_eq_sum_range] at hroot
      have hsum : (∑ j : Fin k, (-μ.coeff j.val) • (ξ : GaloisField p k) ^ j.val) =
          -(∑ j : Fin k, (μ.coeff j.val) • (ξ : GaloisField p k) ^ j.val) := by
        simp [neg_smul, Finset.sum_neg_distrib]
      rw [hsum]
      exact (eq_neg_of_add_eq_zero_right hroot).symm
  have hv : v = ∑ i : Fin k, v i • Pi.single i (1 : ZMod p) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  conv_rhs => rw [hv]
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, map_sum, map_smul, Finset.mul_sum,
    mul_smul_comm, hsingle]

private lemma powerBasisEquiv_companionTranspose_pow_mulVec {p k : ℕ} [Fact p.Prime]
    (ξ : (GaloisField p k)ˣ) (hξ : orderOf ξ = p ^ k - 1) (n : ℕ) (v : Fin k → ZMod p) :
    powerBasisEquiv ξ hξ
        (((companionTranspose k (minpoly (ZMod p) (ξ : GaloisField p k))) ^ n).mulVec v) =
      (ξ : GaloisField p k) ^ n * powerBasisEquiv ξ hξ v := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, powerBasisEquiv_companionTranspose_mulVec, ih,
      pow_succ', mul_assoc]

/-- The transpose companion matrix of the minimal polynomial of a primitive unit
$\xi \in \mathbb{F}_{p^k}^\times$ has multiplicative order $p^k - 1$. -/
theorem orderOf_companionTranspose {p k : ℕ} [Fact p.Prime]
    {ξ : (GaloisField p k)ˣ} (hξ : orderOf ξ = p ^ k - 1) :
    orderOf (companionTranspose k (minpoly (ZMod p) (ξ : GaloisField p k))) = p ^ k - 1 := by
  set A := companionTranspose k (minpoly (ZMod p) (ξ : GaloisField p k))
  rw [← hξ]
  refine orderOf_eq_orderOf_iff.mpr fun n ↦ ⟨fun hAn ↦ ?_, fun hξn ↦ ?_⟩
  · have h1 := powerBasisEquiv_companionTranspose_pow_mulVec ξ hξ n ((powerBasisEquiv ξ hξ).symm 1)
    rw [hAn, Matrix.one_mulVec, LinearEquiv.apply_symm_apply, mul_one] at h1
    exact Units.ext (by simpa using h1.symm)
  · apply Matrix.ext_of_mulVec_single; intro i
    apply (powerBasisEquiv ξ hξ).injective
    rw [powerBasisEquiv_companionTranspose_pow_mulVec, Matrix.one_mulVec,
      show (ξ : GaloisField p k) ^ n = 1 by simpa using congrArg Units.val hξn, one_mul]

/-- The transpose companion matrix of the minimal polynomial of a primitive unit
$\xi \in \mathbb{F}_{p^k}^\times$ is invertible. -/
theorem isUnit_companionTranspose {p k : ℕ} [Fact p.Prime]
    {ξ : (GaloisField p k)ˣ} (hξ : orderOf ξ = p ^ k - 1) :
    IsUnit (companionTranspose k (minpoly (ZMod p) (ξ : GaloisField p k))) := by
  set A := companionTranspose k (minpoly (ZMod p) (ξ : GaloisField p k))
  have hord := orderOf_companionTranspose hξ
  have hpos : 1 ≤ p ^ k - 1 := by
    have := orderOf_pos ξ; omega
  have hmul : A * A ^ (p ^ k - 1 - 1) = 1 := by
    rw [← pow_succ', Nat.sub_add_cancel hpos, ← hord, pow_orderOf_eq_one]
  exact isUnit_iff_exists_inv.mpr ⟨A ^ (p ^ k - 1 - 1), hmul⟩

end CompanionMatrix

/-! ### Section 4: Standard generators of `TauCeti.AffineGroup (GaloisField p k)` -/

section AffineGenerators

/-- Standard face-rotation generator $u = (1, -\xi^{-1}) \in \mathrm{AGL}(1, p^k)$. -/
noncomputable def affineU {p k : ℕ} [Fact p.Prime] (ξ : (GaloisField p k)ˣ) :
    TauCeti.AffineGroup (GaloisField p k) :=
  ⟨Multiplicative.ofAdd 1, -ξ⁻¹⟩

/-- Standard vertex-rotation generator $v = (0, \xi) \in \mathrm{AGL}(1, p^k)$. -/
noncomputable def affineV {p k : ℕ} [Fact p.Prime] (ξ : (GaloisField p k)ˣ) :
    TauCeti.AffineGroup (GaloisField p k) :=
  ⟨1, ξ⟩

/-- Auxiliary element $v_q$: $1$ if $p^k$ is even and $v^{(p^k - 1)/2}$ if $p^k$ is odd. -/
noncomputable def affineVq (p k : ℕ) [Fact p.Prime] (ξ : (GaloisField p k)ˣ) :
    TauCeti.AffineGroup (GaloisField p k) :=
  if Even (p ^ k) then 1 else affineV ξ ^ ((p ^ k - 1) / 2)

/-- Product formula $u v = (1, -1)$ in $\mathrm{AGL}(1, p^k)$. -/
theorem affineU_mul_affineV {p k : ℕ} [Fact p.Prime] (ξ : (GaloisField p k)ˣ) :
    affineU ξ * affineV ξ = ⟨Multiplicative.ofAdd 1, -1⟩ :=
  SemidirectProduct.ext (Multiplicative.toAdd.injective (by simp [affineU, affineV]))
    (by simp [affineU, affineV])

/-- The edge involution $u v$ satisfies $(u v)^2 = 1$. -/
theorem affineU_mul_affineV_sq {p k : ℕ} [Fact p.Prime] (ξ : (GaloisField p k)ˣ) :
    (affineU ξ * affineV ξ) ^ 2 = 1 := by
  rw [affineU_mul_affineV, sq]
  exact SemidirectProduct.ext (Multiplicative.toAdd.injective (by simp)) (by simp)

/-- The edge involution $u v$ is nonidentity. -/
theorem affineU_mul_affineV_ne_one {p k : ℕ} [Fact p.Prime] (ξ : (GaloisField p k)ˣ) :
    affineU ξ * affineV ξ ≠ 1 := by
  rw [affineU_mul_affineV]
  intro h
  have h0 := congrArg (fun g : TauCeti.AffineGroup (GaloisField p k) ↦ g.left.toAdd) h
  simp at h0

/-- The generator $v = (0, \xi)$ has order $p^k - 1$. -/
theorem orderOf_affineV {p k : ℕ} [Fact p.Prime] {ξ : (GaloisField p k)ˣ}
    (hξ : orderOf ξ = p ^ k - 1) : orderOf (affineV ξ) = p ^ k - 1 := by
  change orderOf (SemidirectProduct.inr ξ : TauCeti.AffineGroup (GaloisField p k)) = p ^ k - 1
  rw [orderOf_injective SemidirectProduct.inr SemidirectProduct.inr_injective ξ, hξ]

private lemma neg_one_eq_one_of_even_pow {p k : ℕ} [Fact p.Prime] (hev : Even (p ^ k)) :
    (-1 : GaloisField p k) = 1 := by
  have hp2 : p = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two Fact.out).mp
    (Nat.Prime.dvd_of_dvd_pow Nat.prime_two (even_iff_two_dvd.mp hev))).symm
  subst hp2; exact CharTwo.neg_eq (1 : GaloisField 2 k)

private lemma pow_half_eq_neg_one {p k : ℕ} [Fact p.Prime] {ξ : (GaloisField p k)ˣ}
    (hξ : orderOf ξ = p ^ k - 1) (hodd : ¬ Even (p ^ k)) :
    ξ ^ ((p ^ k - 1) / 2) = -1 := by
  have hk0 : k ≠ 0 := Nat.one_le_iff_ne_zero.mp (one_le_of_orderOf_eq_pow_sub_one hξ)
  have hq3 : 3 ≤ p ^ k := by
    have hpow : 2 ≤ p ^ k := le_trans (Fact.out : p.Prime).two_le (Nat.le_self_pow hk0 p)
    by_contra hlt; exact hodd (show p ^ k = 2 by omega ▸ even_two)
  have h2div : 2 * ((p ^ k - 1) / 2) = p ^ k - 1 := by
    obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp hodd; omega
  have hsq : ((ξ ^ ((p ^ k - 1) / 2) : (GaloisField p k)ˣ) : GaloisField p k) ^ 2 = 1 := by
    have : (ξ ^ ((p ^ k - 1) / 2)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, h2div, ← hξ, pow_orderOf_eq_one]
    simpa [Units.val_pow_eq_pow_val] using congrArg Units.val this
  have hne1 : ξ ^ ((p ^ k - 1) / 2) ≠ 1 := fun h1 ↦ by
    have hle := Nat.le_of_dvd (by omega) (hξ ▸ orderOf_dvd_of_pow_eq_one h1); omega
  rcases sq_eq_one_iff.mp hsq with h1 | hm1
  · exact absurd (Units.ext h1) hne1
  · exact Units.ext hm1

private lemma affineU_pow_coords {p k : ℕ} [Fact p.Prime] (ξ : (GaloisField p k)ˣ) (n : ℕ) :
    ((affineU ξ) ^ n).left.toAdd = ∑ i ∈ Finset.range n,
      (((-ξ⁻¹ : (GaloisField p k)ˣ) : GaloisField p k)) ^ i ∧
    ((affineU ξ) ^ n).right = (-ξ⁻¹) ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', SemidirectProduct.mul_left, SemidirectProduct.mul_right, toAdd_mul,
      TauCeti.affineAction_apply_toAdd, ih.1, ih.2]
    refine ⟨?_, by simp [affineU, pow_succ']⟩
    simp only [affineU, toAdd_ofAdd, Finset.mul_sum, Finset.sum_range_succ']
    rw [pow_zero, add_comm (1 : GaloisField p k)]
    exact congrArg (· + 1) (Finset.sum_congr rfl fun i _ ↦ (pow_succ' _ i).symm)

private lemma eq_neg_one_of_neg_inv_eq_one {F : Type*} [Field F] {ξ : Fˣ} (h : -ξ⁻¹ = 1) :
    ξ = -1 := by
  calc ξ = (ξ⁻¹)⁻¹ := (inv_inv ξ).symm
    _ = (-(-ξ⁻¹))⁻¹ := by simp
    _ = (-1)⁻¹ := by rw [h]
    _ = -1 := by simp

/-- The generator $u = (1, -\xi^{-1})$ has order `expectedFaceLen (p ^ k)`. -/
theorem orderOf_affineU {p k : ℕ} [Fact p.Prime] {ξ : (GaloisField p k)ˣ}
    (hξ : orderOf ξ = p ^ k - 1) : orderOf (affineU ξ) = expectedFaceLen (p ^ k) := by
  have hk0 : k ≠ 0 := Nat.one_le_iff_ne_zero.mp (one_le_of_orderOf_eq_pow_sub_one hξ)
  have hp : p.Prime := Fact.out
  have hq2 : 2 ≤ p ^ k := le_trans hp.two_le (Nat.le_self_pow hk0 p)
  by_cases ha1 : (-ξ⁻¹ : (GaloisField p k)ˣ) = 1
  · have hq_le3 : p ^ k = 2 ∨ p ^ k = 3 := by
      have hle := Nat.le_of_dvd (by decide)
        (hξ ▸ orderOf_dvd_of_pow_eq_one
          (by rw [eq_neg_one_of_neg_inv_eq_one ha1]; simp : ξ ^ 2 = 1))
      omega
    have hpk_eq_p : p ^ k = p := by
      rcases hq_le3 with h | h
      · rw [h, (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (h ▸ dvd_pow_self p hk0)]
      · rw [h, (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (h ▸ dvd_pow_self p hk0)]
    have hord_u : orderOf (affineU ξ) = p := by
      refine orderOf_eq_prime ?_ (fun h1 ↦ by
        have h0 := congrArg (fun g : TauCeti.AffineGroup (GaloisField p k) ↦ g.left.toAdd) h1
        simp [affineU] at h0)
      refine SemidirectProduct.ext (Multiplicative.toAdd.injective ?_)
        (by rw [(affineU_pow_coords ξ p).2, ha1, one_pow]; rfl)
      rw [(affineU_pow_coords ξ p).1, ha1]
      simp
    calc orderOf (affineU ξ) = p := hord_u
      _ = p ^ k := hpk_eq_p.symm
      _ = expectedFaceLen (p ^ k) := by
        rcases hq_le3 with h | h <;> rw [h] <;> simp
  · have ha_ne1 : ((-ξ⁻¹ : (GaloisField p k)ˣ) : GaloisField p k) ≠ 1 := fun h ↦ ha1 (Units.ext h)
    have hord_eq : orderOf (affineU ξ) = orderOf (-ξ) := by
      have h1 : orderOf (affineU ξ) = orderOf (-ξ⁻¹) := orderOf_eq_orderOf_iff.mpr fun n ↦
        ⟨fun hn ↦ by simpa [(affineU_pow_coords ξ n).2] using congrArg SemidirectProduct.right hn,
         fun hn ↦ SemidirectProduct.ext (Multiplicative.toAdd.injective (by
            rw [(affineU_pow_coords ξ n).1, SemidirectProduct.one_left, toAdd_one]
            have hgeom := geom_sum_mul (((-ξ⁻¹ : (GaloisField p k)ˣ) : GaloisField p k)) n
            have han : (((-ξ⁻¹ : (GaloisField p k)ˣ) : GaloisField p k)) ^ n = 1 := by
              simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hn
            rw [han, sub_self] at hgeom
            exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr ha_ne1)))
          (by rw [(affineU_pow_coords ξ n).2, hn]; rfl)⟩
      rw [h1, ← orderOf_inv]; simp
    have hq_ne2 : p ^ k ≠ 2 := fun h2 ↦ by
      have hcard : Nat.card (GaloisField p k)ˣ = 1 := by
        rw [Nat.card_units, GaloisField.card p k hk0, h2]
      have : Subsingleton (GaloisField p k)ˣ :=
        Finite.card_le_one_iff_subsingleton.mp (le_of_eq hcard)
      exact ha1 (Subsingleton.elim _ 1)
    have hq_ne3 : p ^ k ≠ 3 := fun h3 ↦ by
      have hord2 : orderOf ξ = 2 := by omega
      have hpow2 : ξ ^ 2 = 1 := hord2 ▸ pow_orderOf_eq_one ξ
      have hsq : ((ξ : (GaloisField p k)ˣ) : GaloisField p k) ^ 2 = 1 := by
        simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hpow2
      rcases sq_eq_one_iff.mp hsq with h1 | hm1
      · have hξ1 : ξ = 1 := Units.ext h1
        rw [hξ1, orderOf_one] at hord2; omega
      · have hξm1 : ξ = -1 := Units.ext hm1
        exact ha1 (by simp [hξm1])
    rw [hord_eq]
    by_cases hev : Even (p ^ k)
    · have hnegξ : -ξ = ξ := Units.ext (by
        change -(ξ : GaloisField p k) = (ξ : GaloisField p k)
        rw [← neg_one_mul, neg_one_eq_one_of_even_pow hev, one_mul])
      rw [hnegξ, hξ, expectedFaceLen_of_even hev hq_ne2]
    · have hnegξ : -ξ = ξ ^ ((p ^ k - 1) / 2 + 1) := by
        rw [pow_succ, pow_half_eq_neg_one hξ hev, neg_one_mul]
      rw [hnegξ, orderOf_pow' ξ (Nat.succ_ne_zero _), hξ]
      have hmod : p ^ k % 4 = 1 ∨ p ^ k % 4 = 3 := by
        obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp hev; omega
      rcases hmod with h1 | h3
      · rw [expectedFaceLen_of_mod_four_eq_one h1]
        set t := (p ^ k - 1) / 2
        have hcop2 : Nat.Coprime 2 (t + 1) := by rw [Nat.coprime_two_left, Nat.odd_iff]; omega
        have hgcd : Nat.gcd (p ^ k - 1) (t + 1) = 1 := by
          rw [show p ^ k - 1 = 2 * t by omega, Nat.Coprime.gcd_mul_left_cancel t hcop2,
            Nat.gcd_self_add_right, Nat.gcd_one_right]
        rw [hgcd, Nat.div_one]
      · rw [expectedFaceLen_of_mod_four_eq_three h3 hq_ne3]
        set s := (p ^ k - 3) / 4
        have hgcd : Nat.gcd (p ^ k - 1) ((p ^ k - 1) / 2 + 1) = 2 := by
          rw [show (p ^ k - 1) / 2 + 1 = 2 * (s + 1) by omega,
            show p ^ k - 1 = 2 * (2 * s + 1) by omega, Nat.gcd_mul_left,
            show 2 * s + 1 = s + (s + 1) by omega, Nat.gcd_add_self_left,
            Nat.gcd_self_add_right, Nat.gcd_one_right, mul_one]
        rw [hgcd]

/-- The product $u v v_q$ is the unit translation $(1, 1) \in \mathrm{AGL}(1, p^k)$. -/
theorem affineU_mul_affineV_mul_affineVq {p k : ℕ} [Fact p.Prime] {ξ : (GaloisField p k)ˣ}
    (hξ : orderOf ξ = p ^ k - 1) :
    affineU ξ * affineV ξ * affineVq p k ξ = ⟨Multiplicative.ofAdd 1, 1⟩ := by
  rw [affineU_mul_affineV, affineVq]
  split_ifs with hev
  · rw [mul_one]
    exact SemidirectProduct.ext rfl (Units.ext (neg_one_eq_one_of_even_pow hev))
  · have hpow : affineV ξ ^ ((p ^ k - 1) / 2) = ⟨1, -1⟩ := by
      change (SemidirectProduct.inr ξ : TauCeti.AffineGroup (GaloisField p k)) ^ ((p ^ k - 1) / 2) =
        SemidirectProduct.inr (-1)
      rw [← map_pow, pow_half_eq_neg_one hξ hev]
    rw [hpow]
    exact SemidirectProduct.ext (Multiplicative.toAdd.injective (by simp)) (by simp)

private lemma affineV_pow {p k : ℕ} [Fact p.Prime] (ξ : (GaloisField p k)ˣ) (i : ℕ) :
    (affineV ξ) ^ i = ⟨1, ξ ^ i⟩ := by
  change (SemidirectProduct.inr ξ : TauCeti.AffineGroup (GaloisField p k)) ^ i =
    SemidirectProduct.inr (ξ ^ i)
  rw [← map_pow]

/-- Conjugating $u v v_q$ by $v^i$ yields the translation $(\xi^i, 1)$. -/
theorem conj_affineV_pow_trans {p k : ℕ} [Fact p.Prime] {ξ : (GaloisField p k)ˣ}
    (hξ : orderOf ξ = p ^ k - 1) (i : ℕ) :
    (affineV ξ) ^ i * (affineU ξ * affineV ξ * affineVq p k ξ) * (affineV ξ)⁻¹ ^ i =
      ⟨Multiplicative.ofAdd ((ξ : GaloisField p k) ^ i), 1⟩ := by
  rw [affineU_mul_affineV_mul_affineVq hξ, inv_pow, affineV_pow]
  have hinv : (⟨1, ξ ^ i⟩ : TauCeti.AffineGroup (GaloisField p k))⁻¹ = ⟨1, (ξ ^ i)⁻¹⟩ := by
    change (SemidirectProduct.inr (ξ ^ i) : TauCeti.AffineGroup (GaloisField p k))⁻¹ =
      SemidirectProduct.inr (ξ ^ i)⁻¹
    rw [← map_inv]
  rw [hinv]
  exact SemidirectProduct.ext (Multiplicative.toAdd.injective (by
    simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, toAdd_mul, toAdd_ofAdd,
      toAdd_one, TauCeti.affineAction_apply_toAdd, Units.val_pow_eq_pow_val, map_one, mul_one,
      zero_add]))
    (by simp only [SemidirectProduct.mul_right, mul_one, mul_inv_cancel])

/-- The standard generators $u$ and $v$ generate all of `TauCeti.AffineGroup (GaloisField p k)`. -/
theorem closure_affineU_affineV_eq_top {p k : ℕ} [Fact p.Prime] {ξ : (GaloisField p k)ˣ}
    (hξ : orderOf ξ = p ^ k - 1) :
    Subgroup.closure {affineU ξ, affineV ξ} = ⊤ := by
  set S := Subgroup.closure {affineU ξ, affineV ξ}
  have hu : affineU ξ ∈ S := Subgroup.subset_closure (by simp)
  have hv : affineV ξ ∈ S := Subgroup.subset_closure (by simp)
  have hvq : affineVq p k ξ ∈ S := by
    unfold affineVq
    split_ifs
    · exact S.one_mem
    · exact S.pow_mem hv _
  rw [eq_top_iff]; intro g _
  have hdecomp : g = ⟨g.left, 1⟩ * ⟨1, g.right⟩ := SemidirectProduct.ext (by simp) (by simp)
  rw [hdecomp]
  refine S.mul_mem ?_ ?_
  · by_cases hx : g.left.toAdd = 0
    · have : g.left = 1 := Multiplicative.toAdd.injective hx
      exact this ▸ S.one_mem
    · obtain ⟨i, hi⟩ := mem_powers_of_primitive hξ (Units.mk0 g.left.toAdd hx)
      have hxi : (ξ : GaloisField p k) ^ i = g.left.toAdd := by
        simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hi
      have hgl : (⟨g.left, 1⟩ : TauCeti.AffineGroup (GaloisField p k)) =
          ⟨Multiplicative.ofAdd ((ξ : GaloisField p k) ^ i), 1⟩ :=
        SemidirectProduct.ext (Multiplicative.toAdd.injective (by simp [hxi])) rfl
      rw [hgl, ← conj_affineV_pow_trans hξ i]
      exact S.mul_mem (S.mul_mem (S.pow_mem hv i) (S.mul_mem (S.mul_mem hu hv) hvq))
        (S.pow_mem (S.inv_mem hv) i)
  · obtain ⟨i, hi⟩ := mem_powers_of_primitive hξ g.right
    have hpow : (affineV ξ) ^ i = ⟨1, g.right⟩ := by rw [affineV_pow, hi]
    exact hpow ▸ S.pow_mem hv i

private lemma trans_pow_nat {F : Type*} [Ring F] (x : F) (n : ℕ) :
    (⟨Multiplicative.ofAdd x, 1⟩ : TauCeti.AffineGroup F) ^ n =
      ⟨Multiplicative.ofAdd ((n : F) * x), 1⟩ := by
  change (SemidirectProduct.inl (Multiplicative.ofAdd x) : TauCeti.AffineGroup F) ^ n =
    SemidirectProduct.inl (Multiplicative.ofAdd ((n : F) * x))
  rw [← map_pow]
  congr 1
  exact Multiplicative.toAdd.injective (by simp)

/-- The translation $u v v_q$ satisfies $(u v v_q)^p = 1$. -/
theorem affine_trans_pow_char {p k : ℕ} [Fact p.Prime] {ξ : (GaloisField p k)ˣ}
    (hξ : orderOf ξ = p ^ k - 1) :
    (affineU ξ * affineV ξ * affineVq p k ξ) ^ p = 1 := by
  rw [affineU_mul_affineV_mul_affineVq hξ, trans_pow_nat]
  exact SemidirectProduct.ext (Multiplicative.toAdd.injective (by simp)) rfl

/-- The conjugates $v^i (u v v_q) v^{-i}$ commute with $u v v_q$. -/
theorem affine_trans_comm {p k : ℕ} [Fact p.Prime] {ξ : (GaloisField p k)ˣ}
    (hξ : orderOf ξ = p ^ k - 1) (i : ℕ) :
    Commute (affineU ξ * affineV ξ * affineVq p k ξ)
      ((affineV ξ) ^ i * (affineU ξ * affineV ξ * affineVq p k ξ) * (affineV ξ)⁻¹ ^ i) := by
  rw [Commute, SemiconjBy, conj_affineV_pow_trans hξ i, affineU_mul_affineV_mul_affineVq hξ]
  exact SemidirectProduct.ext (Multiplicative.toAdd.injective (by simp [add_comm])) (by simp)

private lemma list_prod_trans {α F : Type*} [Ring F] (l : List α) (f : α → F) :
    (l.map fun i ↦ (⟨Multiplicative.ofAdd (f i), 1⟩ : TauCeti.AffineGroup F)).prod =
      ⟨Multiplicative.ofAdd (l.map f).sum, 1⟩ := by
  induction l with
  | nil => exact SemidirectProduct.ext (Multiplicative.toAdd.injective rfl) rfl
  | cons a t ih =>
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.sum_cons]
    exact SemidirectProduct.ext (Multiplicative.toAdd.injective (by simp)) (by simp)

private lemma trans_W_eval {p k : ℕ} [Fact p.Prime] (μ : Polynomial (ZMod p))
    (hmon : μ.Monic) (hdeg : μ.natDegree = k) (x : GaloisField p k) :
    (⟨Multiplicative.ofAdd (x ^ k), 1⟩ : TauCeti.AffineGroup (GaloisField p k)) *
      ((List.range k).map fun i ↦
        (⟨Multiplicative.ofAdd (x ^ i), 1⟩ : TauCeti.AffineGroup (GaloisField p k)) ^
          (μ.coeff i).val).prod =
      ⟨Multiplicative.ofAdd (Polynomial.aeval x μ), 1⟩ := by
  have hmap : ((List.range k).map fun i ↦
      (⟨Multiplicative.ofAdd (x ^ i), 1⟩ : TauCeti.AffineGroup (GaloisField p k)) ^
        (μ.coeff i).val) =
      ((List.range k).map fun i ↦
        (⟨Multiplicative.ofAdd (algebraMap (ZMod p) (GaloisField p k) (μ.coeff i) * x ^ i), 1⟩ :
          TauCeti.AffineGroup (GaloisField p k))) :=
    List.map_congr_left fun i _ ↦ by
      rw [trans_pow_nat, ← map_natCast (algebraMap (ZMod p) (GaloisField p k)),
        ZMod.natCast_zmod_val]
  rw [hmap, list_prod_trans]
  have hlsum : ((List.range k).map fun i ↦
      algebraMap (ZMod p) (GaloisField p k) (μ.coeff i) * x ^ i).sum =
      ∑ i ∈ Finset.range k, algebraMap (ZMod p) (GaloisField p k) (μ.coeff i) * x ^ i := by
    rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  refine SemidirectProduct.ext (Multiplicative.toAdd.injective ?_) (by simp)
  simp only [SemidirectProduct.mul_left, toAdd_mul, toAdd_ofAdd, TauCeti.affineAction_apply_toAdd,
    Units.val_one, one_mul, hlsum]
  rw [Polynomial.aeval_eq_sum_range, hdeg, Finset.sum_range_succ,
    show μ.coeff k = 1 by rw [← hdeg]; exact hmon.coeff_natDegree, one_smul, add_comm]
  simp [Algebra.smul_def]

/-- The linear-dependence relator $W(u, v; \mu) = 1$ holds in
`TauCeti.AffineGroup (GaloisField p k)` for $\mu = \mathrm{minpoly}_{\mathbb{F}_p}(\xi)$. -/
theorem affine_W_relator {p k : ℕ} [Fact p.Prime] {ξ : (GaloisField p k)ˣ}
    (hξ : orderOf ξ = p ^ k - 1) :
    (affineV ξ) ^ k * (affineU ξ * affineV ξ * affineVq p k ξ) * (affineV ξ)⁻¹ ^ k *
      ((List.range k).map fun i ↦
        ((affineV ξ) ^ i * (affineU ξ * affineV ξ * affineVq p k ξ) * (affineV ξ)⁻¹ ^ i) ^
          ((minpoly (ZMod p) (ξ : GaloisField p k)).coeff i).val).prod = 1 := by
  have hk := one_le_of_orderOf_eq_pow_sub_one hξ
  have hμ := isMonicPrimitivePoly_minpoly hk hξ
  rw [conj_affineV_pow_trans hξ k]
  simp_rw [conj_affineV_pow_trans hξ]
  rw [trans_W_eval _ hμ.1 hμ.2.1 (ξ : GaloisField p k), minpoly.aeval]
  exact SemidirectProduct.ext (Multiplicative.toAdd.injective rfl) rfl

/-- Two standard generating pairs $(u(\xi_1), v(\xi_1))$ and $(u(\xi_2), v(\xi_2))$ of
`TauCeti.AffineGroup (GaloisField p k)` are related by an automorphism if and only if $\xi_1$ and
$\xi_2$ have the same minimal polynomial over $\mathbb{F}_p$. -/
theorem exists_mulAut_affine_iff_minpoly_eq {p k : ℕ} [Fact p.Prime]
    {ξ₁ ξ₂ : (GaloisField p k)ˣ}
    (hξ₁ : orderOf ξ₁ = p ^ k - 1) (hξ₂ : orderOf ξ₂ = p ^ k - 1) :
    (∃ φ : MulAut (TauCeti.AffineGroup (GaloisField p k)),
        φ (affineU ξ₁) = affineU ξ₂ ∧ φ (affineV ξ₁) = affineV ξ₂) ↔
      minpoly (ZMod p) (ξ₁ : GaloisField p k) = minpoly (ZMod p) (ξ₂ : GaloisField p k) := by
  constructor
  · rintro ⟨φ, hU, hV⟩
    have hvq : φ (affineVq p k ξ₁) = affineVq p k ξ₂ := by
      unfold affineVq
      split_ifs
      · exact map_one φ
      · rw [map_pow, hV]
    have hconj : ∀ i : ℕ,
        φ ⟨Multiplicative.ofAdd ((ξ₁ : GaloisField p k) ^ i), 1⟩ =
          ⟨Multiplicative.ofAdd ((ξ₂ : GaloisField p k) ^ i), 1⟩ := fun i ↦ by
      rw [← conj_affineV_pow_trans hξ₁ i, ← conj_affineV_pow_trans hξ₂ i]
      simp [map_mul, map_pow, map_inv, hU, hV, hvq]
    set μ₁ := minpoly (ZMod p) (ξ₁ : GaloisField p k)
    have hμ₁ := isMonicPrimitivePoly_minpoly (one_le_of_orderOf_eq_pow_sub_one hξ₁) hξ₁
    have hrel := congrArg φ (affine_W_relator hξ₁)
    rw [map_one, map_mul, conj_affineV_pow_trans hξ₁ k, hconj k, map_list_prod,
      List.map_map] at hrel
    have hmap : ((List.range k).map (φ ∘ fun i ↦
        ((affineV ξ₁) ^ i * (affineU ξ₁ * affineV ξ₁ * affineVq p k ξ₁) * (affineV ξ₁)⁻¹ ^ i) ^
          (μ₁.coeff i).val)) =
        ((List.range k).map fun i ↦
          (⟨Multiplicative.ofAdd ((ξ₂ : GaloisField p k) ^ i), 1⟩ :
            TauCeti.AffineGroup (GaloisField p k)) ^ (μ₁.coeff i).val) :=
      List.map_congr_left fun i _ ↦ by
        simp only [Function.comp_apply, conj_affineV_pow_trans hξ₁ i, map_pow, hconj i]
    rw [hmap, trans_W_eval μ₁ hμ₁.1 hμ₁.2.1 (ξ₂ : GaloisField p k)] at hrel
    have hroot : Polynomial.aeval (ξ₂ : GaloisField p k) μ₁ = 0 := by
      simpa using congrArg (fun g : TauCeti.AffineGroup (GaloisField p k) ↦ g.left.toAdd) hrel
    exact minpoly.eq_of_irreducible_of_monic hμ₁.2.2.1 hroot hμ₁.1
  · intro hmin
    obtain ⟨σ, hσ⟩ :=
      (Normal.minpoly_eq_iff_mem_orbit (F := ZMod p) (E := GaloisField p k)).mp hmin.symm
    have hσ' : σ (ξ₁ : GaloisField p k) = (ξ₂ : GaloisField p k) := hσ
    refine ⟨TauCeti.AffineGroup.congr σ.toRingEquiv, ?_, ?_⟩
    · exact SemidirectProduct.ext (Multiplicative.toAdd.injective (by simp [affineU]))
        (Units.ext (by simp [affineU, hσ']))
    · exact SemidirectProduct.ext (Multiplicative.toAdd.injective (by simp [affineV]))
        (Units.ext (by simp [affineV, hσ']))

end AffineGenerators

/-! ### Section 5: Cyclic-complement Frobenius classification -/

section FrobeniusClassification

private lemma frobenius_kernel_regular_conj {G : Type*} [Group G] [Finite G]
    {r : ℕ} (hr : 2 ≤ r) {y : G} (hy : orderOf y = r - 1)
    (hcard : Nat.card G = r * (r - 1))
    (hH : TauCeti.IsTISubgroup (Subgroup.zpowers y)) :
    Nat.card (TauCeti.frobeniusKernelSubgroup hH) = r ∧
      ∀ x₁ x₂ : TauCeti.frobeniusKernelSubgroup hH, x₁ ≠ 1 → x₂ ≠ 1 →
        ∃ h : Subgroup.zpowers y, (h : G) * (x₁ : G) * (h : G)⁻¹ = (x₂ : G) := by
  classical
  set H := Subgroup.zpowers y
  set K := TauCeti.frobeniusKernelSubgroup hH
  have hcardH : Nat.card H = r - 1 := by rw [Nat.card_zpowers, hy]
  have hcardK : Nat.card K = r := by
    have hm := H.index_mul_card
    rw [← TauCeti.card_frobeniusKernelSubgroup hH, hcardH, hcard] at hm
    exact Nat.eq_of_mul_eq_mul_right (by omega) hm
  refine ⟨hcardK, fun x₁ x₂ hx₁ hx₂ ↦ ?_⟩
  have hKnorm : K.Normal := TauCeti.frobeniusKernelSubgroup_normal hH
  let S := { x : K // x ≠ 1 }
  let act : H → S := fun h ↦
    ⟨⟨(h : G) * (x₁ : G) * (h : G)⁻¹, hKnorm.conj_mem _ x₁.2 _⟩, fun h1 ↦
      hx₁ (Subtype.ext (conj_eq_one_iff.mp (congrArg Subtype.val h1)))⟩
  have hact_inj : Function.Injective act := fun h₁ h₂ heq ↦ by
    have hval : (h₁ : G) * (x₁ : G) * (h₁ : G)⁻¹ = (h₂ : G) * (x₁ : G) * (h₂ : G)⁻¹ :=
      congrArg (fun z : S ↦ (z.1 : G)) heq
    have hconj : ((h₂⁻¹ * h₁ : H) : G) * (x₁ : G) * ((h₂⁻¹ * h₁ : H) : G)⁻¹ = (x₁ : G) := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      calc (h₂ : G)⁻¹ * (h₁ : G) * (x₁ : G) * ((h₂ : G)⁻¹ * (h₁ : G))⁻¹
          = (h₂ : G)⁻¹ * ((h₁ : G) * (x₁ : G) * (h₁ : G)⁻¹) * (h₂ : G) := by group
        _ = (h₂ : G)⁻¹ * ((h₂ : G) * (x₁ : G) * (h₂ : G)⁻¹) * (h₂ : G) := by rw [hval]
        _ = (x₁ : G) := by group
    have hx₁K : (x₁ : G) ∈ TauCeti.frobeniusKernel H :=
      TauCeti.coe_frobeniusKernelSubgroup hH ▸ x₁.2
    have h1 : (h₂⁻¹ * h₁ : H) = 1 := by
      by_contra hne
      exact hH.conj_ne_self_of_mem_frobeniusKernel (h₂⁻¹ * h₁).2
        (fun hc ↦ hne (Subtype.ext hc)) hx₁K (fun hc ↦ hx₁ (Subtype.ext hc)) hconj
    exact (inv_mul_eq_one.mp h1).symm
  have : Fintype H := Fintype.ofFinite H
  have : Fintype K := Fintype.ofFinite K
  have : Fintype S := Fintype.ofFinite S
  have hcardS : Fintype.card S = r - 1 := by
    have hK_ft : Fintype.card K = r := by rw [← Nat.card_eq_fintype_card]; exact hcardK
    simp [S, ne_eq, hK_ft]
  have hact_bij := (Fintype.bijective_iff_injective_and_card act).mpr
    ⟨hact_inj, by rw [← Nat.card_eq_fintype_card, hcardH, hcardS]⟩
  obtain ⟨h, hh⟩ := hact_bij.2 ⟨x₂, hx₂⟩
  exact ⟨h, congrArg (fun z : S ↦ (z.1 : G)) hh⟩

/-- **Prime-power degree for cyclic-complement Frobenius groups**: if $G$ has order $r(r - 1)$
($r \ge 2$) and contains a trivial-intersection cyclic subgroup $\langle y \rangle$ of order
$r - 1$, then $r = p^k$ is a prime power with $k \ge 1$. -/
theorem frobenius_cyclic_complement_isPrimePow {G : Type*} [Group G] [Finite G]
    {r : ℕ} (hr : 2 ≤ r) {y : G} (hy : orderOf y = r - 1)
    (hcard : Nat.card G = r * (r - 1))
    (hH : TauCeti.IsTISubgroup (Subgroup.zpowers y)) :
    ∃ (p k : ℕ), p.Prime ∧ 1 ≤ k ∧ r = p ^ k := by
  obtain ⟨hcardK, hreg⟩ := frobenius_kernel_regular_conj hr hy hcard hH
  set K := TauCeti.frobeniusKernelSubgroup hH
  obtain ⟨p, hp, hpr⟩ := Nat.exists_prime_and_dvd (by omega : r ≠ 1)
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x₀, hx₀⟩ := exists_prime_orderOf_dvd_card' p (hcardK.symm ▸ hpr)
  have hx₀_ne : x₀ ≠ 1 := fun h ↦ hp.ne_one (by simpa [h] using hx₀.symm)
  have hKp : IsPGroup p K := fun x ↦ by
    by_cases hx : x = 1
    · exact ⟨0, by simp [hx]⟩
    · obtain ⟨h, hh⟩ := hreg x₀ x hx₀_ne hx
      have hord : orderOf x = p := by
        rw [← Subgroup.orderOf_coe, ← hh, ← hx₀, ← Subgroup.orderOf_coe]
        exact MulEquiv.orderOf_eq (MulAut.conj (h : G)) (x₀ : G)
      exact ⟨1, by rw [pow_one, ← hord, pow_orderOf_eq_one]⟩
  obtain ⟨k, hk⟩ := (IsPGroup.iff_card (p := p) (G := K)).mp hKp
  have hk1 : 1 ≤ k := by
    by_contra hlt
    have hk0 : k = 0 := by omega
    rw [hk0, pow_zero] at hk
    omega
  exact ⟨p, k, hp, hk1, hcardK.symm.trans hk⟩

private lemma frobenius_kernel_comm {G : Type*} [Group G] [Finite G]
    {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k) {y : G}
    (hH : TauCeti.IsTISubgroup (Subgroup.zpowers y))
    (hcardK : Nat.card (TauCeti.frobeniusKernelSubgroup hH) = p ^ k)
    (hreg : ∀ x₁ x₂ : TauCeti.frobeniusKernelSubgroup hH, x₁ ≠ 1 → x₂ ≠ 1 →
      ∃ h : Subgroup.zpowers y, (h : G) * (x₁ : G) * (h : G)⁻¹ = (x₂ : G)) :
    ∀ a b : TauCeti.frobeniusKernelSubgroup hH, a * b = b * a := by
  set K := TauCeti.frobeniusKernelSubgroup hH
  have : K.Normal := TauCeti.frobeniusKernelSubgroup_normal hH
  have hKp : IsPGroup p K := (IsPGroup.iff_card (p := p) (G := K)).mpr ⟨k, hcardK⟩
  have hr : 2 ≤ p ^ k :=
    le_trans (Fact.out : p.Prime).two_le (Nat.le_self_pow (Nat.one_le_iff_ne_zero.mp hk) p)
  have : Nontrivial K := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have : Nontrivial (Subgroup.center K) := hKp.center_nontrivial
  obtain ⟨⟨z₀, hz₀Z⟩, hz₀_ne⟩ := exists_ne (1 : Subgroup.center K)
  have hz₀1 : z₀ ≠ 1 := fun h ↦ hz₀_ne (Subtype.ext h)
  intro a b
  by_cases ha : a = 1
  · simp [ha]
  · obtain ⟨h, hh⟩ := hreg z₀ a hz₀1 ha
    have hza : MulAut.conjNormal (h : G) z₀ = a := Subtype.ext hh
    let w : K := (MulAut.conjNormal (h : G)).symm b
    rw [← hza, ← (MulAut.conjNormal (h : G)).apply_symm_apply b, ← map_mul, ← map_mul]
    exact congrArg (MulAut.conjNormal (h : G)) (Subgroup.mem_center_iff.mp hz₀Z w).symm

private lemma frobenius_kernel_field_equiv {G : Type*} [Group G] [Finite G]
    {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k) {y : G}
    (hy : orderOf y = p ^ k - 1) (hH : TauCeti.IsTISubgroup (Subgroup.zpowers y))
    (hcardK : Nat.card (TauCeti.frobeniusKernelSubgroup hH) = p ^ k)
    (hreg : ∀ x₁ x₂ : TauCeti.frobeniusKernelSubgroup hH, x₁ ≠ 1 → x₂ ≠ 1 →
      ∃ h : Subgroup.zpowers y, (h : G) * (x₁ : G) * (h : G)⁻¹ = (x₂ : G)) :
    ∃ (ψ : Multiplicative (GaloisField p k) ≃* TauCeti.frobeniusKernelSubgroup hH)
      (χ : Subgroup.zpowers y ≃* (GaloisField p k)ˣ),
      ∀ (h : Subgroup.zpowers y) (x : Multiplicative (GaloisField p k)),
        (h : G) * (ψ x : G) * (h : G)⁻¹ =
          (ψ (TauCeti.affineAction (GaloisField p k) (χ h) x) : G) := by
  classical
  have hk0 : k ≠ 0 := Nat.one_le_iff_ne_zero.mp hk
  have hr : 2 ≤ p ^ k := le_trans (Fact.out : p.Prime).two_le (Nat.le_self_pow hk0 p)
  set H := Subgroup.zpowers y
  set K := TauCeti.frobeniusKernelSubgroup hH
  have : K.Normal := TauCeti.frobeniusKernelSubgroup_normal hH
  have : Nontrivial K := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨z₀, hz₀1⟩ := exists_ne (1 : K)
  let instCommK : CommGroup K :=
    { (inferInstance : Group K) with mul_comm := frobenius_kernel_comm hk hH hcardK hreg }
  let : AddCommGroup (Additive K) := @Additive.addCommGroup K instCommK
  let conjEnd : H →* AddMonoid.End (Additive K) :=
    { toFun := fun h ↦
        { toFun := fun v ↦ Additive.ofMul (MulAut.conjNormal (h : G) (Additive.toMul v))
          map_zero' := Additive.toMul.injective (by simp)
          map_add' := fun a b ↦ Additive.toMul.injective (map_mul (MulAut.conjNormal (h : G)) _ _) }
      map_one' := AddMonoidHom.ext fun v ↦ Additive.toMul.injective <| by
        change MulAut.conjNormal (1 : G) (Additive.toMul v) = Additive.toMul v; simp
      map_mul' := fun h₁ h₂ ↦ AddMonoidHom.ext fun v ↦ Additive.toMul.injective <| Subtype.ext <| by
        change ((h₁ : G) * (h₂ : G)) * ((Additive.toMul v : K) : G) * ((h₁ : G) * (h₂ : G))⁻¹ =
          (h₁ : G) * ((h₂ : G) * ((Additive.toMul v : K) : G) * (h₂ : G)⁻¹) * (h₁ : G)⁻¹
        group }
  let yH : H := ⟨y, Subgroup.mem_zpowers y⟩
  let R : Subring (AddMonoid.End (Additive K)) :=
    (Polynomial.aeval (R := ℤ) (conjEnd yH)).toRingHom.range
  have hconj_mem_R : ∀ h : H, conjEnd h ∈ R := fun h ↦ by
    obtain ⟨n, hn⟩ := (mem_powers_iff_mem_zpowers (x := y) (y := (h : G))).mpr h.2
    have hpow : h = yH ^ n := Subtype.ext (by simpa [yH] using hn.symm)
    rw [hpow, map_pow]
    exact ⟨Polynomial.X ^ n, by simp⟩
  have hRcomm : ∀ f g : R, f * g = g * f := fun f g ↦ by
    rcases f with ⟨fval, P, hP⟩
    rcases g with ⟨gval, Q, hQ⟩
    apply Subtype.ext
    change fval * gval = gval * fval
    rw [← hP, ← hQ, ← map_mul, ← map_mul, mul_comm]
  have hRinj : ∀ f : R, f ≠ 0 → Function.Injective (f : AddMonoid.End (Additive K)) := fun f hf ↦ by
    rw [injective_iff_map_eq_zero]; intro v hv; by_contra hv0
    apply hf; apply Subtype.ext; apply AddMonoidHom.ext; intro w
    by_cases hw0 : w = 0
    · subst hw0; exact (f : AddMonoid.End (Additive K)).map_zero
    · obtain ⟨h, hh⟩ := hreg (Additive.toMul v) (Additive.toMul w)
        (fun h1 ↦ hv0 (Additive.toMul.injective h1)) (fun h1 ↦ hw0 (Additive.toMul.injective h1))
      have hvw : conjEnd h v = w := Additive.toMul.injective (Subtype.ext hh)
      have hcomm : (f : AddMonoid.End (Additive K)) * conjEnd h =
          conjEnd h * (f : AddMonoid.End (Additive K)) :=
        congrArg Subtype.val (hRcomm f ⟨conjEnd h, hconj_mem_R h⟩)
      rw [← hvw]; change ((f : AddMonoid.End (Additive K)) * conjEnd h) v = 0
      rw [hcomm]; change conjEnd h ((f : AddMonoid.End (Additive K)) v) = 0; rw [hv, map_zero]
  let : CommRing R := { (inferInstance : Ring R) with mul_comm := hRcomm }
  have : Nontrivial R := ⟨⟨1, 0, fun h10 ↦ hz₀1 (Additive.ofMul.injective
    (congrArg (fun f : R ↦ (f : AddMonoid.End (Additive K)) (Additive.ofMul z₀)) h10))⟩⟩
  have : NoZeroDivisors R := ⟨fun {f g} hfg ↦ by
    by_cases hf : f = 0; · exact Or.inl hf
    · exact Or.inr (Subtype.ext (AddMonoidHom.ext fun v ↦ hRinj f hf
        ((congrArg (fun r : R ↦ (r : AddMonoid.End (Additive K)) v) hfg).trans (map_zero _).symm)))⟩
  have : IsDomain R := NoZeroDivisors.to_isDomain R
  have : Finite (AddMonoid.End (Additive K)) :=
    Finite.of_injective DFunLike.coe DFunLike.coe_injective
  have : Fintype R := Fintype.ofFinite R
  let instFieldR : Field R := Fintype.fieldOfDomain R
  let v₀ : Additive K := Additive.ofMul z₀
  let ev : R →+ Additive K :=
    { toFun := fun f ↦ (f : AddMonoid.End (Additive K)) v₀
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have hev_bij : Function.Bijective ev := by
    refine ⟨(injective_iff_map_eq_zero ev).mpr fun f hf ↦ by
        by_contra hf0
        exact hz₀1 (Additive.ofMul.injective (hRinj f hf0 (hf.trans (map_zero _).symm))),
      fun v ↦ ?_⟩
    by_cases hv : v = 0
    · exact ⟨0, by simp [hv]⟩
    · obtain ⟨h, hh⟩ := hreg z₀ (Additive.toMul v) hz₀1 (fun h1 ↦ hv (Additive.toMul.injective h1))
      exact ⟨⟨conjEnd h, hconj_mem_R h⟩, Additive.toMul.injective (Subtype.ext hh)⟩
  let evEquiv : R ≃+ Additive K := AddEquiv.ofBijective ev hev_bij
  have : Fintype (GaloisField p k) := Fintype.ofFinite _
  have hcardR : Fintype.card R = Fintype.card (GaloisField p k) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      Nat.card_congr evEquiv.toEquiv, GaloisField.card p k hk0]
    exact hcardK
  let e : R ≃+* GaloisField p k := @FiniteField.ringEquivOfCardEq R _ instFieldR _ _ _ hcardR
  let ψAdd : Additive K ≃+ GaloisField p k := evEquiv.symm.trans e.toAddEquiv
  have hconj_ne0 : ∀ h : H, (⟨conjEnd h, hconj_mem_R h⟩ : R) ≠ 0 := fun h h0 ↦ hz₀1 <|
    Subtype.ext (conj_eq_one_iff.mp (congrArg
      (fun r : R ↦ ((Additive.toMul ((r : AddMonoid.End (Additive K)) v₀) : K) : G)) h0))
  let χHom : H →* (GaloisField p k)ˣ :=
    { toFun := fun h ↦ Units.mk0 (e ⟨conjEnd h, hconj_mem_R h⟩)
        ((map_ne_zero_iff e e.injective).mpr (hconj_ne0 h))
      map_one' := Units.ext (by
        change e ⟨conjEnd 1, hconj_mem_R 1⟩ = 1
        rw [show (⟨conjEnd 1, hconj_mem_R 1⟩ : R) = 1 from Subtype.ext (map_one conjEnd), map_one])
      map_mul' := fun h₁ h₂ ↦ Units.ext (by
        change e ⟨conjEnd (h₁ * h₂), hconj_mem_R (h₁ * h₂)⟩ =
          e ⟨conjEnd h₁, hconj_mem_R h₁⟩ * e ⟨conjEnd h₂, hconj_mem_R h₂⟩
        rw [show (⟨conjEnd (h₁ * h₂), hconj_mem_R (h₁ * h₂)⟩ : R) =
            ⟨conjEnd h₁, hconj_mem_R h₁⟩ * ⟨conjEnd h₂, hconj_mem_R h₂⟩ from
          Subtype.ext (map_mul conjEnd h₁ h₂), map_mul]) }
  have hχ_inj : Function.Injective χHom := fun h₁ h₂ heq ↦ by
    have hval : (h₁ : G) * (z₀ : G) * (h₁ : G)⁻¹ = (h₂ : G) * (z₀ : G) * (h₂ : G)⁻¹ :=
      congrArg (fun r : R ↦ ((Additive.toMul ((r : AddMonoid.End (Additive K)) v₀) : K) : G))
        (e.injective (congrArg Units.val heq))
    have hfix : ((h₂⁻¹ * h₁ : H) : G) * (z₀ : G) * ((h₂⁻¹ * h₁ : H) : G)⁻¹ = (z₀ : G) := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      calc (h₂ : G)⁻¹ * (h₁ : G) * (z₀ : G) * ((h₂ : G)⁻¹ * (h₁ : G))⁻¹
          = (h₂ : G)⁻¹ * ((h₁ : G) * (z₀ : G) * (h₁ : G)⁻¹) * (h₂ : G) := by group
        _ = (h₂ : G)⁻¹ * ((h₂ : G) * (z₀ : G) * (h₂ : G)⁻¹) * (h₂ : G) := by rw [hval]
        _ = (z₀ : G) := by group
    have h1 : (h₂⁻¹ * h₁ : H) = 1 := by
      by_contra hne
      exact hH.conj_ne_self_of_mem_frobeniusKernel (h₂⁻¹ * h₁).2
        (fun hc ↦ hne (Subtype.ext hc)) (TauCeti.coe_frobeniusKernelSubgroup hH ▸ z₀.2)
        (fun hc ↦ hz₀1 (Subtype.ext hc)) hfix
    exact (inv_mul_eq_one.mp h1).symm
  have : Fintype H := Fintype.ofFinite H
  have : Fintype (GaloisField p k)ˣ := Fintype.ofFinite _
  let χ : H ≃* (GaloisField p k)ˣ := MulEquiv.ofBijective χHom <|
    (Fintype.bijective_iff_injective_and_card χHom).mpr ⟨hχ_inj, by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_zpowers, hy,
        Nat.card_units, GaloisField.card p k hk0]⟩
  let ψ : Multiplicative (GaloisField p k) ≃* K :=
    { toFun := fun x ↦ Additive.toMul (ψAdd.symm x.toAdd)
      invFun := fun k ↦ Multiplicative.ofAdd (ψAdd (Additive.ofMul k))
      left_inv := fun x ↦ Multiplicative.toAdd.injective (by simp)
      right_inv := fun k ↦ Additive.ofMul.injective (by simp)
      map_mul' := fun x y ↦ by simp }
  refine ⟨ψ, χ, fun h x ↦ ?_⟩
  set v : Additive K := ψAdd.symm x.toAdd; set r : R := evEquiv.symm v
  have hmul_v : conjEnd h v = evEquiv (⟨conjEnd h, hconj_mem_R h⟩ * r) := by
    conv_lhs => rw [← evEquiv.apply_symm_apply v]
    rfl
  have hψ_conj : ψAdd (conjEnd h v) =
      ((χ h : (GaloisField p k)ˣ) : GaloisField p k) * x.toAdd := by
    calc ψAdd (conjEnd h v) = e (⟨conjEnd h, hconj_mem_R h⟩ * r) := by
          rw [hmul_v]; exact congrArg e (evEquiv.symm_apply_apply _)
      _ = e ⟨conjEnd h, hconj_mem_R h⟩ * e r := map_mul e _ _
      _ = ((χ h : (GaloisField p k)ˣ) : GaloisField p k) * x.toAdd := by
          have her : e r = x.toAdd := ψAdd.apply_symm_apply x.toAdd
          rw [her]; rfl
  have hconj_eq : conjEnd h v =
      ψAdd.symm (TauCeti.affineAction (GaloisField p k) (χ h) x).toAdd :=
    ψAdd.injective (by rw [hψ_conj, ψAdd.apply_symm_apply, TauCeti.affineAction_apply_toAdd])
  have h1 : ((Additive.toMul (conjEnd h v) : K) : G) = (h : G) * (ψ x : G) * (h : G)⁻¹ := by
    change ((MulAut.conjNormal (h : G) (ψ x) : K) : G) = _
    simp [MulAut.conjNormal_apply]
  exact h1.symm.trans (congrArg (fun w : Additive K ↦ ((Additive.toMul w : K) : G)) hconj_eq)

/-- **Cyclic-complement Frobenius classification**: if $G$ has order $p^k(p^k - 1)$ ($p$ prime,
$k \ge 1$) and contains a trivial-intersection cyclic subgroup $\langle y \rangle$ of order
$p^k - 1$, then $G \cong \mathrm{AGL}(1, p^k)$ via an isomorphism sending $y$ to `affineV ξ` for a
primitive unit $\xi \in \mathbb{F}_{p^k}^\times$. -/
theorem frobenius_cyclic_complement_affine {G : Type*} [Group G] [Finite G]
    {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k) {y : G}
    (hy : orderOf y = p ^ k - 1) (hcard : Nat.card G = p ^ k * (p ^ k - 1))
    (hH : TauCeti.IsTISubgroup (Subgroup.zpowers y)) :
    ∃ (ξ : (GaloisField p k)ˣ) (φ : G ≃* TauCeti.AffineGroup (GaloisField p k)),
      orderOf ξ = p ^ k - 1 ∧ φ y = affineV ξ := by
  have hk0 : k ≠ 0 := Nat.one_le_iff_ne_zero.mp hk
  have hr : 2 ≤ p ^ k := le_trans (Fact.out : p.Prime).two_le (Nat.le_self_pow hk0 p)
  obtain ⟨hcardK, hreg⟩ := frobenius_kernel_regular_conj hr hy hcard hH
  obtain ⟨ψ, χ, hact⟩ := frobenius_kernel_field_equiv hk hy hH hcardK hreg
  have hKcomp := TauCeti.frobeniusKernel_isComplement' hH
  let yH : Subgroup.zpowers y := ⟨y, Subgroup.mem_zpowers y⟩
  let ξ : (GaloisField p k)ˣ := χ yH
  have hξ : orderOf ξ = p ^ k - 1 := by
    rw [MulEquiv.orderOf_eq χ yH, ← Subgroup.orderOf_coe, hy]
  let fL : Multiplicative (GaloisField p k) →* G :=
    (TauCeti.frobeniusKernelSubgroup hH).subtype.comp ψ.toMonoidHom
  let fR : (GaloisField p k)ˣ →* G := (Subgroup.zpowers y).subtype.comp χ.symm.toMonoidHom
  have hcompat : ∀ u : (GaloisField p k)ˣ,
      fL.comp (TauCeti.affineAction (GaloisField p k) u).toMonoidHom =
        (MulAut.conj (fR u)).toMonoidHom.comp fL := fun u ↦ MonoidHom.ext fun x ↦ by
    have h := hact (χ.symm u) x
    rw [χ.apply_symm_apply u] at h
    exact h.symm
  let Φ : TauCeti.AffineGroup (GaloisField p k) →* G := SemidirectProduct.lift fL fR hcompat
  have hΦ_inj : Function.Injective Φ := (injective_iff_map_eq_one Φ).mpr fun ⟨x, u⟩ hxu ↦ by
    have hxu' : fL x * fR u = 1 := hxu
    have h1 : fL x = 1 := Subgroup.disjoint_def.mp hKcomp.disjoint (ψ x).2
      ((eq_inv_of_mul_eq_one_left hxu') ▸ (Subgroup.zpowers y).inv_mem (χ.symm u).2)
    have hx1 : x = 1 := ψ.injective ((Subtype.ext h1 : ψ x = 1).trans (map_one ψ).symm)
    have hu1 : u = 1 := by
      rw [h1, one_mul] at hxu'
      simpa using congrArg χ (Subtype.ext hxu' : χ.symm u = 1)
    exact SemidirectProduct.ext hx1 hu1
  have : Fintype (TauCeti.AffineGroup (GaloisField p k)) := Fintype.ofFinite _
  have : Fintype G := Fintype.ofFinite G
  let Φe := MulEquiv.ofBijective Φ <| (Fintype.bijective_iff_injective_and_card Φ).mpr ⟨hΦ_inj, by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, TauCeti.card_affineGroup,
      GaloisField.card p k hk0, hcard]⟩
  refine ⟨ξ, Φe.symm, hξ, Φe.injective ?_⟩
  rw [MulEquiv.apply_symm_apply]
  apply Eq.symm
  change Φ (SemidirectProduct.inr ξ) = y
  simp [Φ, fR, ξ, yH]

/-- **Cyclic-complement Frobenius classification with an external involution**: under the hypotheses
of `frobenius_cyclic_complement_affine`, any involution $z \in G \setminus \langle y \rangle$ can
be normalized so that $\varphi(y) = v(\xi)$, $\varphi(z) = u(\xi) v(\xi)$, and
$\varphi(z y^{-1}) = u(\xi)$. -/
theorem frobenius_cyclic_complement_affine_with_involution {G : Type*} [Group G] [Finite G]
    {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k) {y z : G}
    (hy : orderOf y = p ^ k - 1) (hcard : Nat.card G = p ^ k * (p ^ k - 1))
    (hH : TauCeti.IsTISubgroup (Subgroup.zpowers y))
    (hz2 : z ^ 2 = 1) (hzH : z ∉ Subgroup.zpowers y) :
    ∃ (ξ : (GaloisField p k)ˣ) (φ : G ≃* TauCeti.AffineGroup (GaloisField p k)),
      orderOf ξ = p ^ k - 1 ∧ φ y = affineV ξ ∧
      φ z = affineU ξ * affineV ξ ∧ φ (z * y⁻¹) = affineU ξ := by
  obtain ⟨ξ, φ₀, hξ, hφy⟩ := frobenius_cyclic_complement_affine hk hy hcard hH
  set b : GaloisField p k := (φ₀ z).left.toAdd
  set c : (GaloisField p k)ˣ := (φ₀ z).right
  have hb : b ≠ 0 := fun hb0 ↦ by
    obtain ⟨n, hn⟩ := mem_powers_of_primitive hξ c
    have hpow : φ₀ (y ^ n) = φ₀ z := by
      rw [map_pow, hφy, affineV_pow, hn]
      exact SemidirectProduct.ext (Multiplicative.toAdd.injective hb0.symm) rfl
    exact hzH ⟨(n : ℤ), by simpa using φ₀.injective hpow⟩
  have hsq : (φ₀ z) ^ 2 = 1 := by rw [← map_pow, hz2, map_one]
  have hc : c = -1 := by
    have h0 := congrArg (fun g : TauCeti.AffineGroup (GaloisField p k) ↦ g.left.toAdd) hsq
    rw [sq, SemidirectProduct.mul_left, toAdd_mul, TauCeti.affineAction_apply_toAdd,
      SemidirectProduct.one_left, toAdd_one] at h0
    have hfac : (1 + (c : GaloisField p k)) * b = 0 := by linear_combination h0
    exact Units.ext (eq_neg_of_add_eq_zero_right ((mul_eq_zero.mp hfac).resolve_right hb))
  let bu : (GaloisField p k)ˣ := Units.mk0 b hb
  let g₀ : TauCeti.AffineGroup (GaloisField p k) := SemidirectProduct.inr bu⁻¹
  let φ : G ≃* TauCeti.AffineGroup (GaloisField p k) := φ₀.trans (MulAut.conj g₀)
  have hφ'y : φ y = affineV ξ := by
    change g₀ * φ₀ y * g₀⁻¹ = affineV ξ; rw [hφy]
    exact SemidirectProduct.ext (Multiplicative.toAdd.injective (by simp [g₀, affineV]))
      (by simp [g₀, affineV, mul_comm])
  have hφ'z : φ z = affineU ξ * affineV ξ := by
    rw [affineU_mul_affineV]
    change g₀ * φ₀ z * g₀⁻¹ = ⟨Multiplicative.ofAdd 1, -1⟩
    refine SemidirectProduct.ext (Multiplicative.toAdd.injective ?_)
      (by simp [g₀, show (φ₀ z).right = -1 from hc])
    simp only [g₀, SemidirectProduct.mul_left, SemidirectProduct.inv_left,
      SemidirectProduct.left_inr, SemidirectProduct.right_inr, toAdd_mul, toAdd_inv, toAdd_one,
      TauCeti.affineAction_apply_toAdd, neg_zero, mul_zero, add_zero, zero_add, toAdd_ofAdd]
    exact inv_mul_cancel₀ hb
  exact ⟨ξ, φ, hξ, hφ'y, hφ'z, by rw [map_mul, map_inv, hφ'z, hφ'y, mul_inv_cancel_right]⟩

end FrobeniusClassification

/-! ### Section 6: Chirality and self-duality of `TauCeti.AffineGroup (GaloisField p k)` -/

section AffineSymmetries

private lemma not_dvd_pow_add_one {p k j : ℕ} (hp : p.Prime) (hq : 5 ≤ p ^ k) (hj : j < k) :
    ¬ (p ^ k - 1 ∣ p ^ j + 1) := fun hdvd ↦ by
  have hle := Nat.le_of_dvd (Nat.succ_pos _) hdvd
  have hpow : p * p ^ j ≤ p ^ k := pow_succ' p j ▸ Nat.pow_le_pow_right hp.pos hj
  have hp2 := hp.two_le
  have h1 : (p - 1) * p ^ j ≤ 2 := by rw [Nat.sub_mul, one_mul]; omega
  have h2 : p ^ j ≤ (p - 1) * p ^ j := Nat.le_mul_of_pos_left _ (by omega)
  omega

private lemma exists_frob_pow_of_minpoly_eq {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    {x y : GaloisField p k} (hmin : minpoly (ZMod p) x = minpoly (ZMod p) y) :
    ∃ j < k, x ^ (p ^ j) = y := by
  obtain ⟨σ, hσ⟩ :=
    (Normal.minpoly_eq_iff_mem_orbit (F := ZMod p) (E := GaloisField p k)).mp hmin.symm
  obtain ⟨j, rfl⟩ :=
    (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow (ZMod p) (GaloisField p k)).2 σ
  refine ⟨j.1, lt_of_lt_of_eq j.isLt (GaloisField.finrank p (Nat.one_le_iff_ne_zero.mp hk)), ?_⟩
  have hiter : ((FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) (GaloisField p k)) ^ j.1) x =
      x ^ (p ^ j.1) := by
    rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, ZMod.card]
  exact hiter.symm.trans hσ

/-- **Chirality of simple complete maps for $q \ge 5$**: for every prime power $p^k \ge 5$ and
primitive unit $\xi \in \mathbb{F}_{p^k}^\times$, there is no automorphism of
`TauCeti.AffineGroup (GaloisField p k)` simultaneously inverting `affineU ξ` and `affineV ξ`. -/
theorem not_exists_mulAut_inv_affine {p k : ℕ} [Fact p.Prime] (hq : 5 ≤ p ^ k)
    {ξ : (GaloisField p k)ˣ} (hξ : orderOf ξ = p ^ k - 1) :
    ¬ ∃ φ : MulAut (TauCeti.AffineGroup (GaloisField p k)),
        φ (affineU ξ) = (affineU ξ)⁻¹ ∧ φ (affineV ξ) = (affineV ξ)⁻¹ := by
  rintro ⟨φ, hU, hV⟩
  have hk := one_le_of_orderOf_eq_pow_sub_one hξ
  have hUinv : (affineU ξ)⁻¹ = ⟨Multiplicative.ofAdd (ξ : GaloisField p k), -ξ⟩ :=
    inv_eq_of_mul_eq_one_right (SemidirectProduct.ext
      (Multiplicative.toAdd.injective (by simp [affineU])) (by simp [affineU]))
  let g₀ : TauCeti.AffineGroup (GaloisField p k) := SemidirectProduct.inr ξ⁻¹
  have hg₀inv : g₀⁻¹ = SemidirectProduct.inr ξ := by simp [g₀, ← map_inv]
  let φ' := φ.trans (MulAut.conj g₀)
  have hU' : φ' (affineU ξ) = affineU ξ⁻¹ := by
    change g₀ * φ (affineU ξ) * g₀⁻¹ = affineU ξ⁻¹; rw [hU, hUinv, hg₀inv]
    refine SemidirectProduct.ext (Multiplicative.toAdd.injective ?_) (by simp [g₀, affineU])
    simp only [g₀, affineU, SemidirectProduct.mul_left, SemidirectProduct.left_inr,
      SemidirectProduct.right_inr, toAdd_mul, toAdd_one, toAdd_ofAdd,
      TauCeti.affineAction_apply_toAdd, zero_add, mul_zero, add_zero, Units.inv_mul]
  have hV' : φ' (affineV ξ) = affineV ξ⁻¹ := by
    change g₀ * φ (affineV ξ) * g₀⁻¹ = affineV ξ⁻¹; rw [hV, hg₀inv]
    have hVinv : (affineV ξ)⁻¹ = SemidirectProduct.inr ξ⁻¹ := by
      change (SemidirectProduct.inr ξ : TauCeti.AffineGroup (GaloisField p k))⁻¹ = _; rw [← map_inv]
    rw [hVinv]
    exact SemidirectProduct.ext (Multiplicative.toAdd.injective (by simp [g₀, affineV]))
      (by simp [g₀, affineV])
  have hmin := (exists_mulAut_affine_iff_minpoly_eq hξ (by rw [orderOf_inv, hξ])).mp ⟨φ', hU', hV'⟩
  obtain ⟨j, hjk, hpow⟩ := exists_frob_pow_of_minpoly_eq hk hmin
  have hunit : ξ ^ (p ^ j) = ξ⁻¹ := Units.ext (by simpa [Units.val_pow_eq_pow_val] using hpow)
  have hdvd : p ^ k - 1 ∣ p ^ j + 1 := hξ ▸ orderOf_dvd_of_pow_eq_one
    (by rw [pow_succ, hunit, inv_mul_cancel])
  exact not_dvd_pow_add_one Fact.out hq hjk hdvd

private lemma exists_conj_swap_affine {p k : ℕ} [Fact p.Prime] (hq : 4 < p ^ k)
    {ξ : (GaloisField p k)ˣ} (hξ : orderOf ξ = p ^ k - 1) :
    ∃ ψ : MulAut (TauCeti.AffineGroup (GaloisField p k)),
      ψ (affineU ξ) = affineV (-ξ⁻¹) ∧ ψ (affineV ξ) = affineU (-ξ⁻¹) := by
  set α : (GaloisField p k)ˣ := -ξ⁻¹
  have hξ_ne1 : (ξ : GaloisField p k) ≠ 1 := fun h1 ↦ by
    have hξ1 : ξ = 1 := Units.ext h1; rw [hξ1, orderOf_one] at hξ; omega
  have hα_ne1 : (α : GaloisField p k) ≠ 1 := fun h1 ↦ by
    have hle := Nat.le_of_dvd (by decide) (hξ ▸ orderOf_dvd_of_pow_eq_one
      (by rw [eq_neg_one_of_neg_inv_eq_one (Units.ext h1 : α = 1)]; simp : ξ ^ 2 = 1))
    omega
  set b : GaloisField p k := (1 - (ξ : GaloisField p k))⁻¹
  have hc_ne : ((α : GaloisField p k) - 1) * b ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hα_ne1) (inv_ne_zero (sub_ne_zero.mpr hξ_ne1.symm))
  let c : (GaloisField p k)ˣ := Units.mk0 (((α : GaloisField p k) - 1) * b) hc_ne
  let g₀ : TauCeti.AffineGroup (GaloisField p k) := ⟨Multiplicative.ofAdd b, c⟩
  have hcc : (c : GaloisField p k) * ((c⁻¹ : (GaloisField p k)ˣ) : GaloisField p k) = 1 :=
    Units.mul_inv c
  refine ⟨MulAut.conj g₀, ?_, ?_⟩
  · refine SemidirectProduct.ext (Multiplicative.toAdd.injective ?_)
      (by simp [g₀, affineU, affineV, α, mul_comm])
    simp only [MulAut.conj_apply, g₀, affineU, affineV, SemidirectProduct.mul_left,
      SemidirectProduct.mul_right, SemidirectProduct.inv_left, toAdd_mul, toAdd_inv, toAdd_ofAdd,
      toAdd_one, TauCeti.affineAction_apply_toAdd, Units.val_mul, Units.val_neg]
    have hc_val : (c : GaloisField p k) =
        (-((ξ⁻¹ : (GaloisField p k)ˣ) : GaloisField p k) - 1) * b := rfl
    linear_combination b * ((ξ⁻¹ : (GaloisField p k)ˣ) : GaloisField p k) * hcc + hc_val
  · refine SemidirectProduct.ext (Multiplicative.toAdd.injective ?_)
      (by simp [g₀, affineU, affineV, α, mul_comm])
    simp only [MulAut.conj_apply, g₀, affineU, affineV, SemidirectProduct.mul_left,
      SemidirectProduct.mul_right, SemidirectProduct.inv_left, toAdd_mul, toAdd_inv, toAdd_ofAdd,
      toAdd_one, TauCeti.affineAction_apply_toAdd, Units.val_mul, mul_zero, add_zero]
    have h1b : (1 - (ξ : GaloisField p k)) * b = 1 := mul_inv_cancel₀ (sub_ne_zero.mpr hξ_ne1.symm)
    linear_combination -b * (ξ : GaloisField p k) * hcc + h1b

/-- **Self-duality of simple complete maps for $q > 4$**: for a prime power $p^k > 4$ and primitive
unit $\xi \in \mathbb{F}_{p^k}^\times$, `TauCeti.AffineGroup (GaloisField p k)` admits an
automorphism swapping `affineU ξ` and `affineV ξ` if and only if $p^k = 5$ or $p^k = 9$. -/
theorem exists_mulAut_swap_affine_iff {p k : ℕ} [Fact p.Prime] (hq : 4 < p ^ k)
    {ξ : (GaloisField p k)ˣ} (hξ : orderOf ξ = p ^ k - 1) :
    (∃ φ : MulAut (TauCeti.AffineGroup (GaloisField p k)),
        φ (affineU ξ) = affineV ξ ∧ φ (affineV ξ) = affineU ξ) ↔
      p ^ k = 5 ∨ p ^ k = 9 := by
  have hp : p.Prime := Fact.out
  have hk := one_le_of_orderOf_eq_pow_sub_one hξ
  have hk0 : k ≠ 0 := Nat.one_le_iff_ne_zero.mp hk
  obtain ⟨ψ, hψU, hψV⟩ := exists_conj_swap_affine hq hξ
  constructor
  · rintro ⟨φ, hU, hV⟩
    have hord_α : orderOf (-ξ⁻¹) = p ^ k - 1 := by
      have h1 : orderOf (affineV (-ξ⁻¹)) = p ^ k - 1 := by
        rw [← hψU, MulEquiv.orderOf_eq ψ, ← MulEquiv.orderOf_eq φ, hU, orderOf_affineV hξ]
      exact (orderOf_injective SemidirectProduct.inr SemidirectProduct.inr_injective
        (-ξ⁻¹)).symm.trans h1
    have hmin := (exists_mulAut_affine_iff_minpoly_eq hξ hord_α).mp
      ⟨φ.trans ψ, by change ψ (φ (affineU ξ)) = _; rw [hU, hψV],
       by change ψ (φ (affineV ξ)) = _; rw [hV, hψU]⟩
    obtain ⟨j, hjk, hpow⟩ := exists_frob_pow_of_minpoly_eq hk hmin
    have hunit : ξ ^ (p ^ j) = -ξ⁻¹ := Units.ext (by simpa [Units.val_pow_eq_pow_val] using hpow)
    have hpow_unit : ξ ^ (p ^ j + 1) = -1 := by rw [pow_succ, hunit]; simp
    by_cases hp2 : p = 2
    · have hm1 : (-1 : (GaloisField p k)ˣ) = 1 :=
        Units.ext (by subst hp2; exact CharTwo.neg_eq (1 : GaloisField 2 k))
      exact absurd (hξ ▸ orderOf_dvd_of_pow_eq_one (hm1 ▸ hpow_unit))
        (not_dvd_pow_add_one hp hq hjk)
    · have hp3 : 3 ≤ p := by have := hp.two_le; omega
      have hsq : ξ ^ (2 * (p ^ j + 1)) = 1 := by rw [mul_comm, pow_mul, hpow_unit]; simp
      have hle := Nat.le_of_dvd (by positivity) (hξ ▸ orderOf_dvd_of_pow_eq_one hsq)
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · rw [pow_zero] at hle; exact Or.inl (by omega)
      · have hpow_le : p * p ^ j ≤ p ^ k := pow_succ' p j ▸ Nat.pow_le_pow_right hp.pos hjk
        have h1 : (p - 2) * p ^ j ≤ 3 := by rw [Nat.sub_mul]; omega
        have h2 : p ^ j ≤ (p - 2) * p ^ j := Nat.le_mul_of_pos_left _ (by omega)
        have h3 : p ≤ p ^ j := Nat.le_self_pow (Nat.ne_of_gt hjpos) p
        have hp_eq3 : p = 3 := by omega
        have hj1 : j = 1 := Nat.pow_right_injective (by decide : 1 < 3)
          (by simpa [hp_eq3] using (show p ^ j = 3 by omega))
        have h9le : 9 ≤ p ^ k := by
          rw [hp_eq3]
          exact le_trans (by decide) (Nat.pow_le_pow_right (by decide) (by omega : 2 ≤ k))
        exact Or.inr (by omega)
  · intro h59
    have hmin_and_ord : orderOf (-ξ⁻¹) = p ^ k - 1 ∧
        minpoly (ZMod p) (ξ : GaloisField p k) =
          minpoly (ZMod p) ((-ξ⁻¹ : (GaloisField p k)ˣ) : GaloisField p k) := by
      rcases h59 with h5 | h9
      · have hhalf := pow_half_eq_neg_one hξ (by rw [h5]; decide)
        rw [h5] at hhalf
        have hsq : ξ ^ 2 = -1 := by simpa using hhalf
        have hξeq : -ξ⁻¹ = ξ := by
          calc -ξ⁻¹ = ξ⁻¹ * (-1) := by simp
            _ = ξ⁻¹ * ξ ^ 2 := by rw [hsq]
            _ = ξ := by rw [sq, inv_mul_cancel_left]
        rw [hξeq]
        exact ⟨hξ, rfl⟩
      · have h3dvd : p ∣ 3 ^ 2 := by
          rw [show (3 ^ 2 : ℕ) = 9 by decide, ← h9]
          exact dvd_pow_self p hk0
        have hp3 : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp
          (hp.dvd_of_dvd_pow h3dvd)
        have hhalf := pow_half_eq_neg_one hξ (by rw [h9]; decide)
        rw [h9] at hhalf
        have h4 : ξ ^ 4 = -1 := by simpa using hhalf
        have hcube : ξ ^ p = -ξ⁻¹ := by
          have h3 : ξ ^ 3 = -ξ⁻¹ := by
            calc ξ ^ 3 = ξ ^ 3 * ξ * ξ⁻¹ := (mul_inv_cancel_right _ _).symm
              _ = ξ ^ 4 * ξ⁻¹ := by rw [← pow_succ]
              _ = -ξ⁻¹ := by rw [h4, neg_one_mul]
          exact (congrArg (ξ ^ ·) hp3).trans h3
        let frob := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) (GaloisField p k)
        have hfrob : frob (ξ : GaloisField p k) = ((-ξ⁻¹ : (GaloisField p k)ˣ) :
            GaloisField p k) := by
          change (ξ : GaloisField p k) ^ Fintype.card (ZMod p) = _
          rw [ZMod.card, ← Units.val_pow_eq_pow_val, hcube]
        refine ⟨?_, hfrob ▸ (minpoly.algEquiv_eq frob (ξ : GaloisField p k)).symm⟩
        have hord : orderOf (frob (ξ : GaloisField p k)) = orderOf (ξ : GaloisField p k) :=
          MulEquiv.orderOf_eq frob.toMulEquiv (ξ : GaloisField p k)
        rw [hfrob, orderOf_units, orderOf_units, hξ] at hord
        exact hord
    obtain ⟨θ, hθU, hθV⟩ :=
      (exists_mulAut_affine_iff_minpoly_eq hξ hmin_and_ord.1).mpr hmin_and_ord.2
    exact ⟨θ.trans ψ.symm,
      by change ψ.symm (θ (affineU ξ)) = _; rw [hθU, ← hψV, MulEquiv.symm_apply_apply],
      by change ψ.symm (θ (affineV ξ)) = _; rw [hθV, ← hψU, MulEquiv.symm_apply_apply]⟩

end AffineSymmetries

end Papers.arxiv_2311_09666
