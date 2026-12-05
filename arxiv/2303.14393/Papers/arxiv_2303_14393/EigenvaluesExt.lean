module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Lucas Callo, George Chen, Yasiru
   Jayasooriya, Leo Li, Jingni Liao, William Liu, Michael Sun, Haibing Wang, "Eigenvalue-less
   matrices from SL$_3(\mathbb{F}_7)$ to PSL$_3(\mathbb{F}_7)$", arXiv:2303.14393 (v1),
   https://arxiv.org/abs/2303.14393. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_14393.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.FieldTheory.Separable
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Eigenvalues over `GaloisField 7 3` and Matrix Orders in `SL(3, ZMod 7)`

Extension-of-scalars spectral theory of eigenvalue-less matrices in `SL(3, ZMod 7)` over
`GaloisField 7 3`, power and order invariance, exclusion of orders `1` and `3`, classification of
orders (`19` or `57`), uniformity on `[i, j]`, direct order-`19` proofs for `[0, 2]`, `[4, 3]`,
`[3, 1]`, and `[1, 3]`, and power-map bijections between order-`19` classes.

## Main declarations

- `separable_map_galoisField_of_irreducible`, `nodup_roots_map_galoisField_of_irreducible`,
  `rootMultiplicity_map_galoisField_le_one`, `extMatrix_charpoly_eq_of_hasEigenvalue`,
  `exists_extMatrix_eigenvalue_frobenius_orbit`, `orderOf_pow_galoisField_eq_of_coprime`,
  `exists_eigenvalue_eigenspace_le_of_commute`, `orderOf_eq_orderOf_extMatrix_eigenvalue`,
  `orderOf_eq_iff_extMatrix_eigenvalues_orderOf_eq`.
- `orderOf_pow_eq_of_coprime`, `hasEigenvector_pow_ext`, `hasNoEigenvalue_pow_of_coprime`,
  `hasNoEigenvalue_pow_of_prime`, `ncard_image_pow_of_coprime`,
  `orderOf_ne_one_and_ne_three_of_hasNoEigenvalue`.
- `orderOf_eq_19_or_57_of_hasNoEigenvalue`, `orderOf_eq_of_mem_same_classSet`,
  `orderOf_eq_19_of_mem_classSet_0_2`, `orderOf_eq_19_of_mem_classSet_4_3`,
  `orderOf_eq_19_of_mem_classSet_3_1`, `orderOf_eq_19_of_mem_classSet_1_3`,
  `pow_image_classSet_order19`.

## Source correspondence

- `main.tex` (arXiv:2303.14393v1):
  Section 2 (`prop 2.1` L376–380, `02nt` L463–485), Section 7.5 (`noRepeatRoot`,
  `EigenVectorWhenExtended`, `ElementLargerFieldOrderFixedCoprime`,
  `CommutingMatricesEigenspacesPreserved`, `OrderNIffExtSame`, L1115–1179), Section 7.6
  (`orderPowerCoprimeFixed`, `EigenvalueScale`, `EigenCoprime`, `PrimeNoEigen`,
  `PowerMatrixSetSameSizeCoprimeOrder`, `NoOrder3NonEigen`, L1182–1259), and Section 7.8
  (`43nt`, `31nt`, `13nt`, `OneOrderNThenAll`, `PowerConjClassSizeOrder19`, L1351–1523).
-/

public section

namespace Papers.arxiv_2303_14393

open Matrix Polynomial
open scoped MatrixGroups

private lemma hasEigenvalue_extMatrix_iff_isRoot {M : SL(3, ZMod 7)} {μ : GaloisField 7 3} :
    Module.End.HasEigenvalue (Matrix.toLin' (extMatrix M)) μ ↔
      (extMatrix M).charpoly.IsRoot μ := by
  rw [Module.End.hasEigenvalue_iff_mem_spectrum, Matrix.spectrum_toLin',
    Matrix.mem_spectrum_iff_isRoot_charpoly]

private lemma eq_prod_three_linear_of_roots {f : (GaloisField 7 3)[X]}
    (hf_monic : f.Monic) (hf_deg : f.natDegree = 3)
    {a b c : GaloisField 7 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : f.IsRoot a) (hb : f.IsRoot b) (hc : f.IsRoot c) :
    f = (X - C a) * (X - C b) * (X - C c) := by
  classical
  have hf0 := hf_monic.ne_zero
  let m : Multiset (GaloisField 7 3) := a ::ₘ b ::ₘ {c}
  have hnodup : m.Nodup := by simp [m, hab, hac, hbc]
  have hle : m ≤ f.roots := Multiset.le_iff_count.mpr fun x ↦ by
    by_cases hxm : x ∈ m
    · refine (Multiset.nodup_iff_count_le_one.mp hnodup x).trans
        (Multiset.one_le_count_iff_mem.mpr ?_)
      simp only [m, Multiset.mem_cons, Multiset.mem_singleton] at hxm
      rcases hxm with rfl | rfl | rfl <;> exact (mem_roots hf0).mpr (by assumption)
    · simp [Multiset.count_eq_zero.mpr hxm]
  have hcard : f.roots.card ≤ m.card := (Polynomial.card_roots' f).trans (by simp [m, hf_deg])
  have hroots : f.roots = m := (Multiset.eq_of_le_of_card_le hle hcard).symm
  have hprod := (splits_iff_card_roots.mpr
    (by rw [hroots, hf_deg]; simp [m])).eq_prod_roots_of_monic hf_monic
  rw [hroots] at hprod
  simpa [m, mul_assoc] using hprod

private lemma frobenius_seven_isRoot {p : (ZMod 7)[X]} {x : GaloisField 7 3}
    (hx : (p.map (algebraMap (ZMod 7) (GaloisField 7 3))).IsRoot x) :
    (p.map (algebraMap (ZMod 7) (GaloisField 7 3))).IsRoot (x ^ 7) := by
  let φ : GaloisField 7 3 →+* GaloisField 7 3 := frobenius (GaloisField 7 3) 7
  have hcomp : φ.comp (algebraMap (ZMod 7) (GaloisField 7 3)) =
      algebraMap (ZMod 7) (GaloisField 7 3) := by
    ext r; simp only [RingHom.comp_apply, φ, frobenius_def, ← map_pow, ZMod.pow_card]
  have heval : (p.map (algebraMap (ZMod 7) (GaloisField 7 3))).eval (φ x) =
      φ ((p.map (algebraMap (ZMod 7) (GaloisField 7 3))).eval x) := by
    rw [Polynomial.eval_map, Polynomial.eval_map]; conv_lhs => rw [← hcomp]
    rw [← Polynomial.hom_eval₂]
  rw [Polynomial.IsRoot, show x ^ 7 = φ x from rfl, heval, hx.eq_zero, map_zero]

private lemma galoisField_pow_343 (x : GaloisField 7 3) : x ^ 343 = x := by
  let _ : Fintype (GaloisField 7 3) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField 7 3) = 343 := by
    simpa [Nat.card_eq_fintype_card] using GaloisField.card 7 3 (by decide)
  simpa [hcard] using FiniteField.pow_card x

private lemma sub_pow_seven (a b : GaloisField 7 3) : (a - b) ^ 7 = a ^ 7 - b ^ 7 := by
  rw [sub_eq_add_neg, add_pow_char, (by decide : Odd 7).neg_pow, ← sub_eq_add_neg]

private lemma range_algebraMap_eq_pow_seven_eq_self (x : GaloisField 7 3)
    (hx : x ^ 7 = x) : ∃ c : ZMod 7, algebraMap (ZMod 7) (GaloisField 7 3) c = x := by
  classical
  let f : (GaloisField 7 3)[X] := X ^ 7 - X
  have hf0 : f ≠ 0 := fun h ↦ by
    have hc := congrArg (fun q : (GaloisField 7 3)[X] ↦ q.coeff 7) h
    simp [f, coeff_X_of_ne_one (by decide : 7 ≠ 1)] at hc
  let s : Finset (GaloisField 7 3) := Finset.univ.image (algebraMap (ZMod 7) (GaloisField 7 3))
  have hs_sub : s ⊆ f.roots.toFinset := fun y hy ↦ by
    rcases Finset.mem_image.mp hy with ⟨c, _, rfl⟩
    rw [Multiset.mem_toFinset, mem_roots hf0]
    simp [f, IsRoot, ← map_pow, ZMod.pow_card]
  have hs_card : s.card = 7 := by
    rw [Finset.card_image_of_injective _ (algebraMap (ZMod 7) (GaloisField 7 3)).injective,
      Finset.card_univ, ZMod.card]
  have hroots_card : f.roots.toFinset.card ≤ 7 := (Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' f).trans
      (le_trans (natDegree_sub_le _ _) (max_le (by simp) (by simp))))
  have hx_mem : x ∈ s := by
    rw [Finset.eq_of_subset_of_card_le hs_sub (by omega), Multiset.mem_toFinset, mem_roots hf0]
    simp [f, IsRoot, hx]
  rcases Finset.mem_image.mp hx_mem with ⟨c, _, hc⟩
  exact ⟨c, hc⟩

private lemma mulVec_pow {R : Type*} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R)
    {μ : R} {v : Fin 3 → R} (hv : A *ᵥ v = μ • v) (k : ℕ) : (A ^ k) *ᵥ v = (μ ^ k) • v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, ih, smul_smul, ← pow_succ']

/-! ### Irreducible cubics have no repeated roots in `GaloisField 7 3` -/

/-- A monic irreducible cubic over `ZMod 7` remains separable over `GaloisField 7 3`. -/
theorem separable_map_galoisField_of_irreducible {p : (ZMod 7)[X]}
    (hmonic : p.Monic) (hdeg : p.natDegree = 3) (hirr : Irreducible p) :
    (p.map (algebraMap (ZMod 7) (GaloisField 7 3))).Separable := by
  have hderiv : p.derivative ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun q : (ZMod 7)[X] ↦ q.coeff 2) h0
    rw [coeff_derivative, show (2 : ℕ) + 1 = p.natDegree from hdeg.symm,
      ← Polynomial.leadingCoeff, hmonic.leadingCoeff] at hc
    simp only [Nat.cast_ofNat, coeff_zero] at hc
    exact absurd hc (by decide)
  exact ((Polynomial.separable_iff_derivative_ne_zero hirr).mpr hderiv).map

/-- A monic irreducible cubic over `ZMod 7` has duplicate-free roots in `GaloisField 7 3`. -/
theorem nodup_roots_map_galoisField_of_irreducible {p : (ZMod 7)[X]}
    (hmonic : p.Monic) (hdeg : p.natDegree = 3) (hirr : Irreducible p) :
    (p.map (algebraMap (ZMod 7) (GaloisField 7 3))).roots.Nodup :=
  Polynomial.nodup_roots (separable_map_galoisField_of_irreducible hmonic hdeg hirr)

/-- Every element of `GaloisField 7 3` has root multiplicity at most `1` in a monic irreducible
cubic over `ZMod 7`. -/
theorem rootMultiplicity_map_galoisField_le_one {p : (ZMod 7)[X]}
    (hmonic : p.Monic) (hdeg : p.natDegree = 3) (hirr : Irreducible p) (α : GaloisField 7 3) :
    (p.map (algebraMap (ZMod 7) (GaloisField 7 3))).rootMultiplicity α ≤ 1 :=
  Polynomial.rootMultiplicity_le_one_of_separable
    (separable_map_galoisField_of_irreducible hmonic hdeg hirr) α

/-! ### Eigenvalues over `GaloisField 7 3` -/

private lemma extMatrix_eigenvalue_props_of_root {M : SL(3, ZMod 7)} (hM : HasNoEigenvalue M)
    {lam : GaloisField 7 3}
    (hroot : (M.1.charpoly.map (algebraMap (ZMod 7) (GaloisField 7 3))).IsRoot lam) :
    (∀ c : ZMod 7, algebraMap (ZMod 7) (GaloisField 7 3) c ≠ lam) ∧
      lam ≠ lam ^ 7 ∧ lam ≠ lam ^ 49 ∧ lam ^ 7 ≠ lam ^ 49 ∧
      (extMatrix M).charpoly = (X - C lam) * (X - C (lam ^ 7)) * (X - C (lam ^ 49)) ∧
      (∀ μ : GaloisField 7 3,
        Module.End.HasEigenvalue (Matrix.toLin' (extMatrix M)) μ ↔
          μ = lam ∨ μ = lam ^ 7 ∨ μ = lam ^ 49) ∧
      lam ^ 57 = 1 ∧ lam ≠ 0 ∧ lam ≠ 1 := by
  have hno_zmod : ∀ c : ZMod 7, algebraMap (ZMod 7) (GaloisField 7 3) c ≠ lam := fun c hc ↦ by
    have h0 := hroot.eq_zero
    rw [← hc, Polynomial.eval_map_algebraMap, aeval_algebraMap_apply] at h0
    exact (hasNoEigenvalue_iff_charpoly_eval_ne_zero M).mp hM c
      ((algebraMap (ZMod 7) (GaloisField 7 3)).injective (by simpa using h0))
  have hnot_pow7 : lam ^ 7 ≠ lam := fun h ↦ by
    rcases range_algebraMap_eq_pow_seven_eq_self lam h with ⟨c, hc⟩; exact hno_zmod c hc
  have h12 : lam ≠ lam ^ 7 := hnot_pow7.symm
  have h13 : lam ≠ lam ^ 49 := fun h ↦ hnot_pow7 <| by
    have h7 : lam ^ 7 = lam ^ 343 := by calc lam ^ 7 = (lam ^ 49) ^ 7 := by rw [← h]
      _ = lam ^ 343 := by ring
    rwa [galoisField_pow_343] at h7
  have h23 : lam ^ 7 ≠ lam ^ 49 := fun h ↦ hnot_pow7.symm <| by
    have h7 : lam ^ 343 = (lam ^ 343) ^ 7 := by calc lam ^ 343 = (lam ^ 7) ^ 49 := by ring
      _ = (lam ^ 49) ^ 49 := by rw [h]
      _ = (lam ^ 343) ^ 7 := by ring
    rwa [galoisField_pow_343] at h7
  have hroot7 := frobenius_seven_isRoot hroot
  have hroot49 :
      (M.1.charpoly.map (algebraMap (ZMod 7) (GaloisField 7 3))).IsRoot (lam ^ 49) := by
    simpa [← pow_mul] using frobenius_seven_isRoot hroot7
  have hdeg : (extMatrix M).charpoly.natDegree = 3 := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hchar : (extMatrix M).charpoly =
      (X - C lam) * (X - C (lam ^ 7)) * (X - C (lam ^ 49)) :=
    eq_prod_three_linear_of_roots (Matrix.charpoly_monic _) hdeg h12 h13 h23
      (by rwa [extMatrix_charpoly]) (by rwa [extMatrix_charpoly]) (by rwa [extMatrix_charpoly])
  have heig_iff : ∀ μ : GaloisField 7 3,
      Module.End.HasEigenvalue (Matrix.toLin' (extMatrix M)) μ ↔
        μ = lam ∨ μ = lam ^ 7 ∨ μ = lam ^ 49 := fun μ ↦ by
    rw [hasEigenvalue_extMatrix_iff_isRoot, hchar, Polynomial.IsRoot]
    simp only [eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero]; tauto
  have hpow57 : lam ^ 57 = 1 := by
    have hc0 := congrArg (fun q : (GaloisField 7 3)[X] ↦ q.coeff 0) hchar
    rw [extMatrix_charpoly, charpoly_eq_charPolyPair M, coeff_map, coeff_charPolyPair_zero,
      map_neg, map_one] at hc0
    have hrhs : ((X - C lam) * (X - C (lam ^ 7)) * (X - C (lam ^ 49))).coeff 0 = -(lam ^ 57) := by
      simp only [coeff_zero_eq_eval_zero, eval_mul, eval_sub, eval_X, eval_C, zero_sub]; ring
    rw [hrhs, neg_inj] at hc0; exact hc0.symm
  have hne0 : lam ≠ 0 := fun h ↦ by
    rw [h, zero_pow (by decide)] at hpow57; exact zero_ne_one hpow57
  exact ⟨hno_zmod, h12, h13, h23, hchar, heig_iff, hpow57, hne0, by simpa using (hno_zmod 1).symm⟩

/-- If `lam` is any eigenvalue of `extMatrix M` for an eigenvalue-less matrix `M`, then `lam`
lies outside `ZMod 7`, its Frobenius conjugates `lam, lam ^ 7, lam ^ 49` are the three distinct
eigenvalues of `extMatrix M`, and `lam ^ 57 = 1`. -/
theorem extMatrix_charpoly_eq_of_hasEigenvalue {M : SL(3, ZMod 7)} (hM : HasNoEigenvalue M)
    {lam : GaloisField 7 3} (hlam : Module.End.HasEigenvalue (Matrix.toLin' (extMatrix M)) lam) :
    (∀ c : ZMod 7, algebraMap (ZMod 7) (GaloisField 7 3) c ≠ lam) ∧
      lam ≠ lam ^ 7 ∧ lam ≠ lam ^ 49 ∧ lam ^ 7 ≠ lam ^ 49 ∧
      (extMatrix M).charpoly = (X - C lam) * (X - C (lam ^ 7)) * (X - C (lam ^ 49)) ∧
      (∀ μ : GaloisField 7 3,
        Module.End.HasEigenvalue (Matrix.toLin' (extMatrix M)) μ ↔
          μ = lam ∨ μ = lam ^ 7 ∨ μ = lam ^ 49) ∧
      lam ^ 57 = 1 ∧ lam ≠ 0 ∧ lam ≠ 1 :=
  extMatrix_eigenvalue_props_of_root hM
    (by rw [← extMatrix_charpoly]; exact hasEigenvalue_extMatrix_iff_isRoot.mp hlam)

/-- Any eigenvalue-less matrix `M ∈ SL(3, ZMod 7)` has three distinct eigenvalues
`lam, lam ^ 7, lam ^ 49` in `GaloisField 7 3 \ ZMod 7` with `lam ^ 57 = 1`. -/
theorem exists_extMatrix_eigenvalue_frobenius_orbit (M : SL(3, ZMod 7)) (hM : HasNoEigenvalue M) :
    ∃ lam : GaloisField 7 3,
      (∀ c : ZMod 7, algebraMap (ZMod 7) (GaloisField 7 3) c ≠ lam) ∧
      lam ≠ lam ^ 7 ∧ lam ≠ lam ^ 49 ∧ lam ^ 7 ≠ lam ^ 49 ∧
      (extMatrix M).charpoly = (X - C lam) * (X - C (lam ^ 7)) * (X - C (lam ^ 49)) ∧
      Module.End.HasEigenvalue (Matrix.toLin' (extMatrix M)) lam ∧
      Module.End.HasEigenvalue (Matrix.toLin' (extMatrix M)) (lam ^ 7) ∧
      Module.End.HasEigenvalue (Matrix.toLin' (extMatrix M)) (lam ^ 49) ∧
      (∀ μ : GaloisField 7 3,
        Module.End.HasEigenvalue (Matrix.toLin' (extMatrix M)) μ ↔
          μ = lam ∨ μ = lam ^ 7 ∨ μ = lam ^ 49) ∧
      lam ^ 57 = 1 ∧ lam ≠ 0 ∧ lam ≠ 1 := by
  have hirr := (hasNoEigenvalue_iff_charpoly_irreducible M).mp hM
  let _ : Fact (Irreducible M.1.charpoly) := ⟨hirr⟩
  let pb := AdjoinRoot.powerBasis hirr.ne_zero
  have hfinrank : Module.finrank (ZMod 7) (AdjoinRoot M.1.charpoly) = 3 := by
    rw [PowerBasis.finrank pb, AdjoinRoot.powerBasis_dim, charpoly_eq_charPolyPair,
      natDegree_charPolyPair]
  let _ : Fintype (AdjoinRoot M.1.charpoly) := Fintype.ofEquiv _ pb.basis.equivFun.toEquiv.symm
  have hcard : Fintype.card (AdjoinRoot M.1.charpoly) = 7 ^ 3 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 7), ZMod.card, hfinrank]
  let e := GaloisField.algEquivGaloisFieldOfFintype 7 3 hcard
  let lam := e (AdjoinRoot.root M.1.charpoly)
  have hroot : (M.1.charpoly.map (algebraMap (ZMod 7) (GaloisField 7 3))).IsRoot lam := by
    rw [Polynomial.IsRoot, Polynomial.eval_map_algebraMap]
    change Polynomial.aeval (e (AdjoinRoot.root M.1.charpoly)) M.1.charpoly = 0
    rw [Polynomial.aeval_algHom_apply, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero]
  obtain ⟨hno, h12, h13, h23, hchar, heig, hpow57, hne0, hne1⟩ :=
    extMatrix_eigenvalue_props_of_root hM hroot
  exact ⟨lam, hno, h12, h13, h23, hchar, (heig lam).mpr (Or.inl rfl),
    (heig (lam ^ 7)).mpr (Or.inr (Or.inl rfl)), (heig (lam ^ 49)).mpr (Or.inr (Or.inr rfl)),
    heig, hpow57, hne0, hne1⟩

/-- Raising an element of `GaloisField 7 3` of order `n` to a coprime power `k` preserves
its order. -/
theorem orderOf_pow_galoisField_eq_of_coprime {lam : GaloisField 7 3} {n k : ℕ}
    (hord : orderOf lam = n) (hcop : Nat.Coprime k n) : orderOf (lam ^ k) = n := by
  rw [← hord] at hcop ⊢; exact hcop.symm.orderOf_pow

/-- If commuting matrices `A, B ∈ SL(3, ZMod 7)` are such that `A` has a `1`-dimensional
eigenspace `E_λ`, then `E_λ` is contained in an eigenspace `E_μ` of `B`. -/
theorem exists_eigenvalue_eigenspace_le_of_commute {A B : SL(3, ZMod 7)} (hcomm : A * B = B * A)
    {lam : ZMod 7} (hlam : Module.End.HasEigenvalue (Matrix.toLin' A.1) lam)
    (hdim : Module.finrank (ZMod 7) (Module.End.eigenspace (Matrix.toLin' A.1) lam) = 1) :
    ∃ μ : ZMod 7,
      Module.End.HasEigenvalue (Matrix.toLin' B.1) μ ∧
      Module.End.eigenspace (Matrix.toLin' A.1) lam ≤
        Module.End.eigenspace (Matrix.toLin' B.1) μ := by
  let fA := Matrix.toLin' A.1
  let fB := Matrix.toLin' B.1
  obtain ⟨v, hv⟩ := hlam.exists_hasEigenvector
  have hfcomm : fA.comp fB = fB.comp fA := by
    rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul]; congr 1; exact congrArg Subtype.val hcomm
  have hBv_mem : fB v ∈ Module.End.eigenspace fA lam := by
    rw [Module.End.mem_eigenspace_iff]
    calc fA (fB v) = (fA.comp fB) v := rfl
      _ = fB (fA v) := by rw [hfcomm]; rfl
      _ = lam • fB v := by rw [hv.apply_eq_smul, fB.map_smul]
  let vE : Module.End.eigenspace fA lam := ⟨v, hv.1⟩
  have hspan : Submodule.span (ZMod 7) ({vE} : Set (Module.End.eigenspace fA lam)) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_singleton (fun h0 ↦ hv.2 (congrArg Subtype.val h0)), hdim]
  have hmem_span : ∀ x : Module.End.eigenspace fA lam, ∃ c : ZMod 7, c • vE = x := fun x ↦
    Submodule.mem_span_singleton.mp (hspan ▸ Submodule.mem_top)
  obtain ⟨μ, hμ⟩ := hmem_span ⟨fB v, hBv_mem⟩
  have hfBv : fB v = μ • v := (congrArg Subtype.val hμ).symm
  refine ⟨μ, Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.mpr hfBv, hv.2⟩, fun w hw ↦ ?_⟩
  obtain ⟨c, hc⟩ := hmem_span ⟨w, hw⟩
  have hcw : c • v = w := congrArg Subtype.val hc
  rw [Module.End.mem_eigenspace_iff, ← hcw, fB.map_smul, hfBv, smul_comm]

/-- For an eigenvalue-less matrix `M ∈ SL(3, ZMod 7)` and any eigenvalue `lam` of `extMatrix M`,
the three eigenvalues `lam, lam ^ 7, lam ^ 49` all share `M`'s order, and `orderOf M ∣ 57`. -/
theorem orderOf_eq_orderOf_extMatrix_eigenvalue {M : SL(3, ZMod 7)} (hM : HasNoEigenvalue M)
    {lam : GaloisField 7 3} (hlam : Module.End.HasEigenvalue (Matrix.toLin' (extMatrix M)) lam) :
    orderOf lam = orderOf (lam ^ 7) ∧
      orderOf (lam ^ 7) = orderOf (lam ^ 49) ∧
      orderOf M = orderOf lam ∧
      orderOf M ∣ 57 := by
  obtain ⟨_, h12, h13, h23, _, heig, hpow57, _, _⟩ :=
    extMatrix_charpoly_eq_of_hasEigenvalue hM hlam
  have hord_dvd : orderOf lam ∣ 57 := orderOf_dvd_of_pow_eq_one hpow57
  have hord7 : orderOf (lam ^ 7) = orderOf lam :=
    ((by decide : Nat.Coprime 7 57).coprime_dvd_right hord_dvd).symm.orderOf_pow
  have hord49 : orderOf (lam ^ 49) = orderOf lam :=
    ((by decide : Nat.Coprime 49 57).coprime_dvd_right hord_dvd).symm.orderOf_pow
  let μ : Fin 3 → GaloisField 7 3 := ![lam, lam ^ 7, lam ^ 49]
  have hμ_inj : Function.Injective μ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      first | rfl | exact absurd (by simpa [μ] using hij) h12 |
        exact absurd (by simpa [μ] using hij) h13 |
        exact absurd (by simpa [μ] using hij) h23 |
        exact absurd (by simpa [μ] using hij.symm) h12 |
        exact absurd (by simpa [μ] using hij.symm) h13 |
        exact absurd (by simpa [μ] using hij.symm) h23
  let T : Module.End (GaloisField 7 3) (Fin 3 → GaloisField 7 3) := Matrix.toLin' (extMatrix M)
  have heig_μ : ∀ i : Fin 3, T.HasEigenvalue (μ i) := fun i ↦ by
    fin_cases i
    · exact (heig lam).mpr (Or.inl rfl)
    · exact (heig (lam ^ 7)).mpr (Or.inr (Or.inl rfl))
    · exact (heig (lam ^ 49)).mpr (Or.inr (Or.inr rfl))
  choose v hv using fun i : Fin 3 ↦ (heig_μ i).exists_hasEigenvector
  let b : Module.Basis (Fin 3) (GaloisField 7 3) (Fin 3 → GaloisField 7 3) :=
    basisOfLinearIndependentOfCardEqFinrank (T.eigenvectors_linearIndependent' μ hμ_inj v hv)
      (by simp)
  have hpow_iff : ∀ k : ℕ, M ^ k = 1 ↔ lam ^ k = 1 := fun k ↦ by
    have h1 : M ^ k = 1 ↔ T ^ k = 1 := by
      rw [← extMatrix_injective.eq_iff, extMatrix_pow, extMatrix_one,
        ← Matrix.toLinAlgEquiv'.injective.eq_iff, map_pow, map_one]; rfl
    rw [h1]
    refine ⟨fun hTk ↦ ?_, fun hlamk ↦ b.ext fun i ↦ ?_⟩
    · have h0 : (T ^ k) (v 0) = v 0 := by rw [hTk]; rfl
      rw [(hv 0).pow_apply k] at h0
      have hsub : (lam ^ k - 1) • v 0 = 0 := by rw [sub_smul, one_smul, sub_eq_zero]; exact h0
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right (hv 0).2)
    · have hb : b i = v i := by simp [b]
      rw [hb, (hv i).pow_apply k, one_apply_eq_self]
      have hμk : (μ i) ^ k = 1 := by
        fin_cases i <;> simp [μ, pow_right_comm, hlamk]
      rw [hμk, one_smul]
  have hordM : orderOf M = orderOf lam := orderOf_eq_orderOf_iff.mpr hpow_iff
  exact ⟨hord7.symm, hord7.trans hord49.symm, hordM, hordM ▸ hord_dvd⟩

/-- An eigenvalue-less matrix `M ∈ SL(3, ZMod 7)` has order `n` iff its three eigenvalues over
`GaloisField 7 3` all have order `n`, and `orderOf M ∣ 57`. -/
theorem orderOf_eq_iff_extMatrix_eigenvalues_orderOf_eq {M : SL(3, ZMod 7)}
    (hM : HasNoEigenvalue M) {lam : GaloisField 7 3}
    (hlam : Module.End.HasEigenvalue (Matrix.toLin' (extMatrix M)) lam) (n : ℕ) :
    (orderOf M = n ↔ orderOf lam = n ∧ orderOf (lam ^ 7) = n ∧ orderOf (lam ^ 49) = n) ∧
      orderOf M ∣ 57 := by
  obtain ⟨h1, h2, hM_eq, hdvd⟩ := orderOf_eq_orderOf_extMatrix_eigenvalue hM hlam
  refine ⟨?_, hdvd⟩; rw [hM_eq, h1, h2]; tauto

/-! ### Section 7.6: Matrix powers, orders, and exclusion of orders `1` and `3` -/

/-- Raising `M ∈ SL(3, ZMod 7)` of order `n` to a coprime power `k` preserves its order. -/
theorem orderOf_pow_eq_of_coprime {M : SL(3, ZMod 7)} {n k : ℕ}
    (hord : orderOf M = n) (hcop : Nat.Coprime k n) : orderOf (M ^ k) = n := by
  rw [← hord] at hcop ⊢; exact hcop.symm.orderOf_pow

/-- An eigenvector `v` of `extMatrix M` with eigenvalue `lam` is an eigenvector of
`extMatrix (M ^ k)` with eigenvalue `lam ^ k`. -/
theorem hasEigenvector_pow_ext {M : SL(3, ZMod 7)} {lam : GaloisField 7 3}
    {v : Fin 3 → GaloisField 7 3} (hv0 : v ≠ 0) (hv : extMatrix M *ᵥ v = lam • v) (k : ℕ) :
    Module.End.HasEigenvector (Matrix.toLin' (extMatrix (M ^ k))) (lam ^ k) v ∧
      extMatrix (M ^ k) *ᵥ v = (lam ^ k) • v := by
  have hmul : extMatrix (M ^ k) *ᵥ v = (lam ^ k) • v := by
    rw [extMatrix_pow]; exact mulVec_pow (extMatrix M) hv k
  refine ⟨⟨Module.End.mem_eigenspace_iff.mpr ?_, hv0⟩, hmul⟩
  rw [Matrix.toLin'_apply]; exact hmul

/-- Coprime powers of an eigenvalue-less matrix remain eigenvalue-less. -/
theorem hasNoEigenvalue_pow_of_coprime {M : SL(3, ZMod 7)} (hM : HasNoEigenvalue M)
    {k : ℕ} (hcop : Nat.Coprime k (orderOf M)) : HasNoEigenvalue (M ^ k) := by
  obtain ⟨t, ht⟩ := exists_pow_eq_self_of_coprime hcop
  rw [hasNoEigenvalue_iff_no_eigenvector] at hM ⊢
  intro μ v hv0 hmv
  apply hM (μ ^ t) v hv0
  have hpow : ((M ^ k) ^ t).1 *ᵥ v = (μ ^ t) • v := by
    rw [Matrix.SpecialLinearGroup.coe_pow]; exact mulVec_pow (M ^ k).1 hmv t
  simpa [ht] using hpow

/-- Non-multiple powers of a prime-order eigenvalue-less matrix remain eigenvalue-less. -/
theorem hasNoEigenvalue_pow_of_prime {M : SL(3, ZMod 7)} {p k : ℕ}
    (hM : HasNoEigenvalue M) (hord : orderOf M = p) (hp : p.Prime)
    (hk1 : 1 ≤ k) (hkp : k ≤ p - 1) : HasNoEigenvalue (M ^ k) :=
  hasNoEigenvalue_pow_of_coprime hM
    (hord ▸ (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk1 (by omega))).symm)

/-- Taking a coprime `k`-th power on a set of matrices of uniform order `n ≥ 2` preserves
cardinality. -/
theorem ncard_image_pow_of_coprime {n k : ℕ} (hn : 2 ≤ n) (A : Set SL(3, ZMod 7))
    (hA : ∀ M ∈ A, orderOf M = n) (hcop : Nat.Coprime k n) :
    ((fun M : SL(3, ZMod 7) ↦ M ^ k) '' A).ncard = A.ncard := by
  obtain ⟨t, -, ht⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop (by omega)
  refine Set.InjOn.ncard_image fun M₁ hM₁ M₂ hM₂ heq ↦ ?_
  have hpow_id (M : SL(3, ZMod 7)) (hM : M ∈ A) : (M ^ k) ^ t = M := by
    rw [← pow_mul, ← pow_mod_orderOf, hA M hM, ht, pow_one]
  rw [← hpow_id M₁ hM₁, heq, hpow_id M₂ hM₂]

/-- No eigenvalue-less matrix in `SL(3, ZMod 7)` has order `1` or `3`. -/
theorem orderOf_ne_one_and_ne_three_of_hasNoEigenvalue {M : SL(3, ZMod 7)}
    (hM : HasNoEigenvalue M) : orderOf M ≠ 1 ∧ orderOf M ≠ 3 := by
  refine ⟨fun h1 ↦ ?_, fun h3 ↦ ?_⟩
  · have hM1 : M = 1 := orderOf_eq_one_iff.mp h1
    exact (hasNoEigenvalue_iff_no_eigenvector M).mp hM 1 (fun _ ↦ 1)
      (fun h ↦ one_ne_zero (congrFun h 0)) (by simp [hM1])
  · obtain ⟨lam, hno_zmod, _, _, _, _, hlam1, _, _, _, _, _, _⟩ :=
      exists_extMatrix_eigenvalue_frobenius_orbit M hM
    obtain ⟨_, _, hordM, _⟩ := orderOf_eq_orderOf_extMatrix_eigenvalue hM hlam1
    have hlam3 : lam ^ 3 = 1 := by
      have hpow : lam ^ orderOf M = 1 := by rw [hordM]; exact pow_orderOf_eq_one lam
      simpa [h3] using hpow
    have h7 : (7 : GaloisField 7 3) = 0 := CharP.cast_eq_zero _ 7
    have hfac : (lam - 1) * (lam - 2) * (lam - 4) = 0 := by
      linear_combination (2 * lam - lam ^ 2 - 1) * h7 + hlam3
    rcases mul_eq_zero.mp hfac with h12 | h4
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · exact hno_zmod 1 (by simpa using (sub_eq_zero.mp h1).symm)
      · exact hno_zmod 2 (by rw [map_ofNat]; exact (sub_eq_zero.mp h2).symm)
    · exact hno_zmod 4 (by rw [map_ofNat]; exact (sub_eq_zero.mp h4).symm)

/-! ### Section 2 and Section 7.8: Orders `19` and `57`, and power-map bijections -/

/-- Every eigenvalue-less matrix in `SL(3, ZMod 7)` has order `19` or `57`. -/
theorem orderOf_eq_19_or_57_of_hasNoEigenvalue {M : SL(3, ZMod 7)} (hM : HasNoEigenvalue M) :
    orderOf M = 19 ∨ orderOf M = 57 := by
  obtain ⟨_, _, _, _, _, _, hlam1, _, _, _, _, _, _⟩ :=
    exists_extMatrix_eigenvalue_frobenius_orbit M hM
  obtain ⟨_, _, _, hdvd⟩ := orderOf_eq_orderOf_extMatrix_eigenvalue hM hlam1
  obtain ⟨hne1, hne3⟩ := orderOf_ne_one_and_ne_three_of_hasNoEigenvalue hM
  have hmem : orderOf M ∈ (57 : ℕ).divisors := Nat.mem_divisors.mpr ⟨hdvd, by decide⟩
  rw [show (57 : ℕ).divisors = {1, 3, 19, 57} by decide] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h1 | h3 | h19 | h57
  · exact absurd h1 hne1
  · exact absurd h3 hne3
  · exact Or.inl h19
  · exact Or.inr h57

/-- If no matrix in `[i, j]` has an eigenvalue in `ZMod 7`, then all matrices in `[i, j]` have
the same order. -/
theorem orderOf_eq_of_mem_same_classSet {i j : ZMod 7}
    (hno : ∀ X ∈ classSet i j, HasNoEigenvalue X) {M N : SL(3, ZMod 7)}
    (hM : M ∈ classSet i j) (hN : N ∈ classSet i j) : orderOf M = orderOf N := by
  obtain ⟨lam, _, _, _, _, _, hlamM, _, _, _, _, _, _⟩ :=
    exists_extMatrix_eigenvalue_frobenius_orbit M (hno M hM)
  have hchar : (extMatrix N).charpoly = (extMatrix M).charpoly := by
    rw [extMatrix_charpoly, extMatrix_charpoly, mem_classSet_iff.mp hM, mem_classSet_iff.mp hN]
  have hlamN : Module.End.HasEigenvalue (Matrix.toLin' (extMatrix N)) lam := by
    rwa [hasEigenvalue_extMatrix_iff_isRoot, hchar, ← hasEigenvalue_extMatrix_iff_isRoot]
  obtain ⟨_, _, hordM, _⟩ := orderOf_eq_orderOf_extMatrix_eigenvalue (hno M hM) hlamM
  obtain ⟨_, _, hordN, _⟩ := orderOf_eq_orderOf_extMatrix_eigenvalue (hno N hN) hlamN
  exact hordM.trans hordN.symm

private lemma orderOf_eq_19_of_pow_21_eq_sq {M : SL(3, ZMod 7)} {lam : GaloisField 7 3}
    (hM : HasNoEigenvalue M) (hlam : Module.End.HasEigenvalue (Matrix.toLin' (extMatrix M)) lam)
    (hne0 : lam ≠ 0) (h21 : lam ^ 21 = lam ^ 2) : orderOf M = 19 := by
  have h19 : lam ^ 19 = 1 := mul_right_cancel₀ (pow_ne_zero 2 hne0)
    (by simpa [← pow_add, one_mul] using h21 : lam ^ 19 * lam ^ 2 = 1 * lam ^ 2)
  obtain ⟨_, _, _, _, _, _, _, _, hne1⟩ := extMatrix_charpoly_eq_of_hasEigenvalue hM hlam
  obtain ⟨_, _, hordM, _⟩ := orderOf_eq_orderOf_extMatrix_eigenvalue hM hlam
  rw [hordM]; exact orderOf_eq_prime h19 hne1

private lemma hasEigenvalue_and_root_of_mem_classSet {i j : ZMod 7} (hp : (i, j) ∈ validPairs)
    {M : SL(3, ZMod 7)} (hM : M ∈ classSet i j) :
    HasNoEigenvalue M ∧ ∃ lam : GaloisField 7 3,
      Module.End.HasEigenvalue (Matrix.toLin' (extMatrix M)) lam ∧
      lam ≠ 0 ∧ lam ^ 3 - algebraMap (ZMod 7) (GaloisField 7 3) i * lam ^ 2 +
        algebraMap (ZMod 7) (GaloisField 7 3) j * lam - 1 = 0 := by
  have hno := hasNoEigenvalue_of_mem_classSet hp hM
  obtain ⟨lam, _, _, _, _, _, hlam, _, _, _, _, hne0, _⟩ :=
    exists_extMatrix_eigenvalue_frobenius_orbit M hno
  have hroot := hasEigenvalue_extMatrix_iff_isRoot.mp hlam
  rw [extMatrix_charpoly, mem_classSet_iff.mp hM, charPolyPair_def] at hroot
  exact ⟨hno, lam, hlam, hne0, by simpa [Polynomial.IsRoot] using hroot⟩

/-- Every matrix in `[0, 2]` has order `19`. -/
theorem orderOf_eq_19_of_mem_classSet_0_2 {M : SL(3, ZMod 7)} (hM : M ∈ classSet 0 2) :
    orderOf M = 19 := by
  obtain ⟨hno, lam, hlam, hne0, heval⟩ :=
    hasEigenvalue_and_root_of_mem_classSet (by rw [validPairs_def]; decide) hM
  have hcub : lam ^ 3 = 1 - 2 * lam := by
    simp only [map_zero, zero_mul, sub_zero, map_ofNat] at heval; linear_combination heval
  have h7 : (7 : GaloisField 7 3) = 0 := CharP.cast_eq_zero _ 7
  have h2_7 : (2 : GaloisField 7 3) ^ 7 = 2 := by linear_combination 18 * h7
  have h21 : lam ^ 21 = lam ^ 2 := by
    calc lam ^ 21 = (1 - 2 * lam) ^ 7 := by rw [← hcub]; ring
      _ = 1 ^ 7 - (2 * lam) ^ 7 := sub_pow_seven 1 (2 * lam)
      _ = 1 - 2 * lam * (lam ^ 3) ^ 2 := by rw [one_pow, mul_pow, h2_7]; ring
      _ = 1 - 2 * lam * (1 - 2 * lam) ^ 2 := by rw [hcub]
      _ = 1 - 2 * lam + lam ^ 2 - lam ^ 3 := by linear_combination (lam ^ 2 - lam ^ 3) * h7
      _ = lam ^ 2 := by linear_combination -hcub
  exact orderOf_eq_19_of_pow_21_eq_sq hno hlam hne0 h21

/-- Every matrix in `[4, 3]` has order `19`. -/
theorem orderOf_eq_19_of_mem_classSet_4_3 {M : SL(3, ZMod 7)} (hM : M ∈ classSet 4 3) :
    orderOf M = 19 := by
  obtain ⟨hno, lam, hlam, hne0, heval⟩ :=
    hasEigenvalue_and_root_of_mem_classSet (by rw [validPairs_def]; decide) hM
  have h7 : (7 : GaloisField 7 3) = 0 := CharP.cast_eq_zero _ 7
  have hcub : lam ^ 3 = 4 * lam ^ 2 - 3 * lam + 1 := by
    simp only [map_ofNat] at heval; linear_combination heval
  have hsq : lam ^ 3 = (2 * lam + 1) ^ 2 := by linear_combination hcub + (-lam) * h7
  have h2_7 : (2 : GaloisField 7 3) ^ 7 = 2 := by linear_combination 18 * h7
  have hinner : 1 + 2 * lam * (2 * lam + 1) ^ 4 = lam := by
    have hp4 : lam ^ 4 = 6 * lam ^ 2 + 3 * lam + 4 := by
      rw [show lam ^ 4 = lam * lam ^ 3 by ring, hcub,
        show lam * (4 * lam ^ 2 - 3 * lam + 1) = 4 * lam ^ 3 - 3 * lam ^ 2 + lam by ring, hcub]
      linear_combination (lam ^ 2 - 2 * lam) * h7
    have h4 : (2 * lam + 1) ^ 4 = 1 + lam + 3 * lam ^ 2 + 4 * lam ^ 3 + 2 * lam ^ 4 := by
      linear_combination (2 * lam ^ 4 + 4 * lam ^ 3 + 3 * lam ^ 2 + lam) * h7
    rw [h4, hp4, hcub]; linear_combination (34 * lam ^ 2 - 23 * lam + 9) * h7 + 62 * hcub
  have h21 : lam ^ 21 = lam ^ 2 := by
    calc lam ^ 21 = ((2 * lam + 1) ^ 7) ^ 2 := by
          rw [show lam ^ 21 = (lam ^ 3) ^ 7 by ring, hsq, ← pow_mul, mul_comm 2 7, pow_mul]
      _ = (2 * lam ^ 7 + 1) ^ 2 := by rw [add_pow_char, one_pow, mul_pow, h2_7]
      _ = (1 + 2 * lam * (lam ^ 3) ^ 2) ^ 2 := by ring_nf
      _ = (1 + 2 * lam * (2 * lam + 1) ^ 4) ^ 2 := by rw [hsq, ← pow_mul]
      _ = lam ^ 2 := by rw [hinner]
  exact orderOf_eq_19_of_pow_21_eq_sq hno hlam hne0 h21

/-- Every matrix in `[3, 1]` has order `19`. -/
theorem orderOf_eq_19_of_mem_classSet_3_1 {M : SL(3, ZMod 7)} (hM : M ∈ classSet 3 1) :
    orderOf M = 19 := by
  obtain ⟨hno, lam, hlam, _, heval⟩ :=
    hasEigenvalue_and_root_of_mem_classSet (by rw [validPairs_def]; decide) hM
  have h7 : (7 : GaloisField 7 3) = 0 := CharP.cast_eq_zero _ 7
  have hcub : lam ^ 3 = 3 * lam ^ 2 - lam + 1 := by
    simp only [map_ofNat, map_one, one_mul] at heval; linear_combination heval
  have h4 : lam ^ 4 = lam ^ 2 + 5 * lam + 3 := by
    rw [show lam ^ 4 = lam * lam ^ 3 by ring, hcub,
      show lam * (3 * lam ^ 2 - lam + 1) = 3 * lam ^ 3 - lam ^ 2 + lam by ring, hcub]
    linear_combination (lam ^ 2 - lam) * h7
  have h5 : lam ^ 5 = lam ^ 2 + 2 * lam + 1 := by
    rw [show lam ^ 5 = lam * lam ^ 4 by ring, h4,
      show lam * (lam ^ 2 + 5 * lam + 3) = lam ^ 3 + 5 * lam ^ 2 + 3 * lam by ring, hcub]
    linear_combination lam ^ 2 * h7
  have h6 : lam ^ 6 = 5 * lam ^ 2 + 1 := by
    rw [show lam ^ 6 = lam * lam ^ 5 by ring, h5,
      show lam * (lam ^ 2 + 2 * lam + 1) = lam ^ 3 + 2 * lam ^ 2 + lam by ring, hcub]; ring
  have h12 : lam ^ 12 = 6 * lam + 6 := by
    rw [show (12 : ℕ) = 6 * 2 from rfl, pow_mul, h6,
      show (5 * lam ^ 2 + 1) ^ 2 = 25 * lam ^ 4 + 10 * lam ^ 2 + 1 by ring, h4]
    linear_combination (5 * lam ^ 2 + 17 * lam + 10) * h7
  have h18 : lam ^ 18 = lam ^ 2 + 4 * lam + 1 := by
    rw [show (18 : ℕ) = 12 + 6 from rfl, pow_add, h12, h6,
      show (6 * lam + 6) * (5 * lam ^ 2 + 1) = 30 * lam ^ 3 + 30 * lam ^ 2 + 6 * lam + 6 by ring,
      hcub]
    linear_combination (17 * lam ^ 2 - 4 * lam + 5) * h7
  have h19 : lam ^ 19 = 1 := by
    rw [show (19 : ℕ) = 18 + 1 from rfl, pow_add, pow_one, h18,
      show (lam ^ 2 + 4 * lam + 1) * lam = lam ^ 3 + 4 * lam ^ 2 + lam by ring, hcub]
    linear_combination lam ^ 2 * h7
  obtain ⟨_, _, _, _, _, _, _, _, hne1⟩ := extMatrix_charpoly_eq_of_hasEigenvalue hno hlam
  obtain ⟨_, _, hordM, _⟩ := orderOf_eq_orderOf_extMatrix_eigenvalue hno hlam
  rw [hordM]; exact orderOf_eq_prime h19 hne1

/-- Every matrix in `[1, 3]` has order `19`. -/
theorem orderOf_eq_19_of_mem_classSet_1_3 {M : SL(3, ZMod 7)} (hM : M ∈ classSet 1 3) :
    orderOf M = 19 := by
  obtain ⟨hno, lam, hlam, hne0, heval⟩ :=
    hasEigenvalue_and_root_of_mem_classSet (by rw [validPairs_def]; decide) hM
  have h7 : (7 : GaloisField 7 3) = 0 := CharP.cast_eq_zero _ 7
  have hcub : lam ^ 3 = lam ^ 2 - 3 * lam + 1 := by
    simp only [map_one, one_mul, map_ofNat] at heval; linear_combination heval
  have h3_7 : (3 : GaloisField 7 3) ^ 7 = 3 := by linear_combination 312 * h7
  have hp4 : lam ^ 4 = -2 * lam ^ 2 - 2 * lam + 1 := by
    rw [show lam ^ 4 = lam * lam ^ 3 by ring, hcub,
      show lam * (lam ^ 2 - 3 * lam + 1) = lam ^ 3 - 3 * lam ^ 2 + lam by ring, hcub]; ring
  have hp5 : lam ^ 5 = -4 * lam ^ 2 + 7 * lam - 2 := by
    rw [show lam ^ 5 = lam * lam ^ 4 by ring, hp4,
      show lam * (-2 * lam ^ 2 - 2 * lam + 1) = -2 * lam ^ 3 - 2 * lam ^ 2 + lam by ring, hcub]
    ring
  have h6 : lam ^ 6 = 3 * (lam ^ 2 + lam + 1) := by
    rw [show lam ^ 6 = (lam ^ 3) ^ 2 by ring, hcub,
      show (lam ^ 2 - 3 * lam + 1) ^ 2 = lam ^ 4 - 6 * lam ^ 3 + 11 * lam ^ 2 - 6 * lam + 1
        by ring, hp4, hcub]
    linear_combination (lam - 1) * h7
  have h14 : lam ^ 14 = 5 * lam ^ 2 + 3 * lam + 1 := by
    rw [show lam ^ 14 = lam ^ 2 * (lam ^ 6) ^ 2 by ring, h6,
      show lam ^ 2 * (3 * (lam ^ 2 + lam + 1)) ^ 2 =
        9 * (lam ^ 6 + 2 * lam ^ 5 + 3 * lam ^ 4 + 2 * lam ^ 3 + lam ^ 2) by ring,
      h6, hp5, hp4, hcub]
    linear_combination (-11 * lam ^ 2 + 6 * lam + 5) * h7
  have hneg3_7 : -3 * lam ^ 7 = 3 * lam ^ 2 - 3 * lam - 2 := by
    rw [show lam ^ 7 = lam * lam ^ 6 by ring, h6,
      show -3 * (lam * (3 * (lam ^ 2 + lam + 1))) = -9 * lam ^ 3 - 9 * lam ^ 2 - 9 * lam by ring,
      hcub]
    linear_combination (-3 * lam ^ 2 + 3 * lam - 1) * h7
  have h21 : lam ^ 21 = lam ^ 2 := by
    calc lam ^ 21 = (lam ^ 2 - 3 * lam + 1) ^ 7 := by
          rw [show lam ^ 21 = (lam ^ 3) ^ 7 by ring, hcub]
      _ = (lam ^ 2 - 3 * lam) ^ 7 + 1 ^ 7 := add_pow_char (lam ^ 2 - 3 * lam) 1 7
      _ = (lam ^ 2) ^ 7 - (3 * lam) ^ 7 + 1 := by rw [sub_pow_seven, one_pow]
      _ = lam ^ 14 + (-3 * lam ^ 7) + 1 := by rw [← pow_mul, mul_pow, h3_7]; ring
      _ = (5 * lam ^ 2 + 3 * lam + 1) + (3 * lam ^ 2 - 3 * lam - 2) + 1 := by rw [h14, hneg3_7]
      _ = lam ^ 2 := by linear_combination lam ^ 2 * h7
  exact orderOf_eq_19_of_pow_21_eq_sq hno hlam hne0 h21

private lemma extMatrix_charpoly_pow_eq {M : SL(3, ZMod 7)}
    {lam₁ lam₂ lam₃ : GaloisField 7 3}
    (heig1 : Module.End.HasEigenvalue (Matrix.toLin' (extMatrix M)) lam₁)
    (heig2 : Module.End.HasEigenvalue (Matrix.toLin' (extMatrix M)) lam₂)
    (heig3 : Module.End.HasEigenvalue (Matrix.toLin' (extMatrix M)) lam₃)
    {k : ℕ} (hk12 : lam₁ ^ k ≠ lam₂ ^ k) (hk13 : lam₁ ^ k ≠ lam₃ ^ k)
    (hk23 : lam₂ ^ k ≠ lam₃ ^ k) :
    (extMatrix (M ^ k)).charpoly =
      (X - C (lam₁ ^ k)) * (X - C (lam₂ ^ k)) * (X - C (lam₃ ^ k)) := by
  obtain ⟨v1, hv1⟩ := heig1.exists_hasEigenvector
  obtain ⟨v2, hv2⟩ := heig2.exists_hasEigenvector
  obtain ⟨v3, hv3⟩ := heig3.exists_hasEigenvector
  have hr := fun {v} {μ : GaloisField 7 3}
      (hv : Module.End.HasEigenvector (Matrix.toLin' (extMatrix M)) μ v) ↦
    hasEigenvalue_extMatrix_iff_isRoot.mp (Module.End.hasEigenvalue_of_hasEigenvector
      (hasEigenvector_pow_ext hv.2 (by simpa [Matrix.toLin'_apply] using hv.apply_eq_smul) k).1)
  have hdeg : (extMatrix (M ^ k)).charpoly.natDegree = 3 := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  exact eq_prod_three_linear_of_roots (Matrix.charpoly_monic _) hdeg hk12 hk13 hk23
    (hr hv1) (hr hv2) (hr hv3)

/-- For a nonempty set `[i, j]` of eigenvalue-less matrices of order `19`, taking the `k`-th
power (`2 ≤ k ≤ 18`) maps `[i, j]` bijectively onto some `[v, w]` whose elements are also
eigenvalue-less of order `19`, with `#[v, w] = #[i, j]`. -/
theorem pow_image_classSet_order19 {i j : ZMod 7} (hp : (i, j) ∈ validPairs)
    (hne : (classSet i j).Nonempty)
    (h19 : ∀ M ∈ classSet i j, HasNoEigenvalue M ∧ orderOf M = 19)
    {k : ℕ} (hk2 : 2 ≤ k) (hk18 : k ≤ 18) :
    ∃ v w : ZMod 7,
      ((fun M : SL(3, ZMod 7) ↦ M ^ k) '' classSet i j) = classSet v w ∧
      (∀ N ∈ classSet v w, HasNoEigenvalue N ∧ orderOf N = 19) ∧
      (classSet v w).ncard = (classSet i j).ncard := by
  have hcopk : Nat.Coprime k 19 := ((Fact.out : Nat.Prime 19).coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
  obtain ⟨t, _, ht⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcopk (by decide)
  obtain ⟨M₀, hM₀⟩ := hne
  have hnoM₀ := hasNoEigenvalue_of_mem_classSet hp hM₀
  have hordM₀ := (h19 M₀ hM₀).2
  obtain ⟨lam, _, h12, h13, h23, hcharM₀, hlam1, hlam2, hlam3, _, _, _, _⟩ :=
    exists_extMatrix_eigenvalue_frobenius_orbit M₀ hnoM₀
  have hpow19 : lam ^ 19 = 1 := by
    obtain ⟨_, _, hord_eq, _⟩ := orderOf_eq_orderOf_extMatrix_eigenvalue hnoM₀ hlam1
    rw [← show orderOf lam = 19 from hord_eq.symm.trans hordM₀]; exact pow_orderOf_eq_one lam
  have hpow19_7 : (lam ^ 7) ^ 19 = 1 := by rw [pow_right_comm, hpow19, one_pow]
  have hpow19_49 : (lam ^ 49) ^ 19 = 1 := by rw [pow_right_comm, hpow19, one_pow]
  have hkt_cancel : ∀ x : GaloisField 7 3, x ^ 19 = 1 → (x ^ k) ^ t = x := fun x hx19 ↦ by
    have hdiv : k * t = 19 * (k * t / 19) + 1 := by have := Nat.div_add_mod (k * t) 19; omega
    rw [← pow_mul, hdiv, pow_add, pow_mul, hx19, one_pow, one_mul, pow_one]
  have hdiff : ∀ {a b : GaloisField 7 3}, a ^ 19 = 1 → b ^ 19 = 1 → a ≠ b → a ^ k ≠ b ^ k :=
    fun ha hb hab heq ↦ hab (by rw [← hkt_cancel _ ha, ← hkt_cancel _ hb, heq])
  have hk12 := hdiff hpow19 hpow19_7 h12
  have hk13 := hdiff hpow19 hpow19_49 h13
  have hk23 := hdiff hpow19_7 hpow19_49 h23
  let v := Matrix.trace (M₀ ^ k).1
  let w := secondCharCoeff (M₀ ^ k).1
  have hM₀k_mem : M₀ ^ k ∈ classSet v w := mem_classSet_iff.mpr (charpoly_eq_charPolyPair _)
  have hM₀k_no := hasNoEigenvalue_pow_of_coprime hnoM₀ (hordM₀ ▸ hcopk)
  have hM₀k_ord := orderOf_pow_eq_of_coprime hordM₀ hcopk
  have hcharM₀k := extMatrix_charpoly_pow_eq hlam1 hlam2 hlam3 hk12 hk13 hk23
  have hinj := (algebraMap (ZMod 7) (GaloisField 7 3)).injective
  have heig_of_eq : ∀ {A B : SL(3, ZMod 7)} {μ : GaloisField 7 3},
      (extMatrix A).charpoly = (extMatrix B).charpoly →
      Module.End.HasEigenvalue (Matrix.toLin' (extMatrix B)) μ →
      Module.End.HasEigenvalue (Matrix.toLin' (extMatrix A)) μ := fun hch hμ ↦ by
    rwa [hasEigenvalue_extMatrix_iff_isRoot, hch, ← hasEigenvalue_extMatrix_iff_isRoot]
  have hsub : ((fun M : SL(3, ZMod 7) ↦ M ^ k) '' classSet i j) ⊆ classSet v w := by
    rintro _ ⟨M, hM, rfl⟩
    have hch : (extMatrix M).charpoly = (extMatrix M₀).charpoly := by
      rw [extMatrix_charpoly, extMatrix_charpoly, mem_classSet_iff.mp hM, mem_classSet_iff.mp hM₀]
    have hchk : (extMatrix (M ^ k)).charpoly = (extMatrix (M₀ ^ k)).charpoly := by
      rw [extMatrix_charpoly_pow_eq (heig_of_eq hch hlam1) (heig_of_eq hch hlam2)
        (heig_of_eq hch hlam3) hk12 hk13 hk23, ← hcharM₀k]
    rw [extMatrix_charpoly, extMatrix_charpoly] at hchk
    rw [mem_classSet_iff, Polynomial.map_injective _ hinj hchk, ← mem_classSet_iff]
    exact hM₀k_mem
  have hvw_prop : ∀ N ∈ classSet v w, HasNoEigenvalue N ∧ orderOf N = 19 := by
    have hvw_no : ∀ N ∈ classSet v w, HasNoEigenvalue N := fun N hN ↦ by
      rw [hasNoEigenvalue_iff_charpoly_eval_ne_zero, mem_classSet_iff.mp hN,
        ← mem_classSet_iff.mp hM₀k_mem]
      exact (hasNoEigenvalue_iff_charpoly_eval_ne_zero (M₀ ^ k)).mp hM₀k_no
    exact fun N hN ↦
      ⟨hvw_no N hN, (orderOf_eq_of_mem_same_classSet hvw_no hN hM₀k_mem).trans hM₀k_ord⟩
  have hsup : classSet v w ⊆ ((fun M : SL(3, ZMod 7) ↦ M ^ k) '' classSet i j) := by
    intro N hN
    have hchN : (extMatrix N).charpoly = (extMatrix (M₀ ^ k)).charpoly := by
      rw [extMatrix_charpoly, extMatrix_charpoly, mem_classSet_iff.mp hN,
        mem_classSet_iff.mp hM₀k_mem]
    have hrootk : ∀ μ, μ = lam ^ k ∨ μ = (lam ^ 7) ^ k ∨ μ = (lam ^ 49) ^ k →
        Module.End.HasEigenvalue (Matrix.toLin' (extMatrix N)) μ := fun μ hμ ↦ by
      apply heig_of_eq hchN; rw [hasEigenvalue_extMatrix_iff_isRoot, hcharM₀k]
      rcases hμ with rfl | rfl | rfl <;> simp
    have hchNt : (extMatrix (N ^ t)).charpoly = (extMatrix M₀).charpoly := by
      rw [extMatrix_charpoly_pow_eq (hrootk _ (Or.inl rfl)) (hrootk _ (Or.inr (Or.inl rfl)))
        (hrootk _ (Or.inr (Or.inr rfl)))
        (by rw [hkt_cancel lam hpow19, hkt_cancel _ hpow19_7]; exact h12)
        (by rw [hkt_cancel lam hpow19, hkt_cancel _ hpow19_49]; exact h13)
        (by rw [hkt_cancel _ hpow19_7, hkt_cancel _ hpow19_49]; exact h23),
        hkt_cancel lam hpow19, hkt_cancel _ hpow19_7, hkt_cancel _ hpow19_49, ← hcharM₀]
    rw [extMatrix_charpoly, extMatrix_charpoly] at hchNt
    refine ⟨N ^ t, ?_, ?_⟩
    · rw [mem_classSet_iff, Polynomial.map_injective _ hinj hchNt, ← mem_classSet_iff]; exact hM₀
    · dsimp only; rw [← pow_mul, mul_comm t k, ← pow_mod_orderOf, (hvw_prop N hN).2, ht, pow_one]
  have heq := Set.Subset.antisymm hsub hsup
  refine ⟨v, w, heq, hvw_prop, ?_⟩
  rw [← heq]
  exact ncard_image_pow_of_coprime (by decide) (classSet i j) (fun M hM ↦ (h19 M hM).2) hcopk

end Papers.arxiv_2303_14393
