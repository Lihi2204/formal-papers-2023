module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anatolij Dvurečenskij, Omid Zahiri,
   "Representation and Embedding of Pseudo MV-algebras with Square Roots II. Closures",
   arXiv:2306.06114, https://arxiv.org/abs/2306.06114. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.MVAlgebra.Completeness
public import PaperLib.Algebra.MVAlgebra.Hom
public import PaperLib.Algebra.Order.LatticeGroup.Hom
public import PaperLib.Algebra.Order.LatticeGroup.Product
public import PaperLib.Algebra.PseudoMVAlgebra.Basic
public import PaperLib.Algebra.PseudoMVAlgebra.Hom
public import PaperLib.Algebra.PseudoMVAlgebra.Ideal.Defs
public import PaperLib.Algebra.PseudoMVAlgebra.Ideal.Quotient
public import PaperLib.Algebra.PseudoMVAlgebra.Representation.Perfect
public import PaperLib.Algebra.PseudoMVAlgebra.SquareRoot.Defs
public import Papers.arxiv_2306_06114.ElementSquareRoot
public import Papers.arxiv_2306_06114.GreatestWeakSquareRoot
public import Papers.arxiv_2306_06114.RDGExamples
public import Papers.arxiv_2306_06114.SquareRootClosure
public import Papers.arxiv_2306_06114.StrictClosure
public import Papers.arxiv_2306_06114.StrictIdeals
public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Basic

import PaperLib.Algebra.PseudoMVAlgebra.SquareRoot.Decomposition
import Papers.arxiv_2306_06114.ChangCounterexample

/-!
# Genuine Counterexamples to Compiled-Source Discrepancies in `arXiv:2306.06114`

Formalizes genuine-carrier counterexamples under standard Lean axioms for every verified erratum
in `main.tex` (`arXiv:2306.06114`):
1. `critTripleHom`, `crit_counterexample`: Theorem `\label{th:crit}` (`main.tex:604-612`).
2. `EventuallyHalfIntSeq`, `prop9_2_1_subdirect_counterexample`: Proposition `\label{9.2.1}`(ii)
   subdirect-product converse (`main.tex:1170-1171`).
3. `thm9_4_counterexample`: Theorem `\label{9.4}`(i) (`main.tex:1249`).
4. `changMV_counterexample_summary`, `booleanTwoElement_rmk_example_iv_refutation`: Theorem
   `\label{n10}`(ii), Remarks `\label{rm:example}`(i),(ii),(iv),(v), Example `\label{ex:D(M)}`(5),
   and the Open Problem (`main.tex:869-877, 1015-1075`).
5. `heisenbergDyadic_not_divisible_counterexample`: Example `\label{div001}`(i) (`main.tex:214`)
   claim that $G_2 = \mathbb{D} \lex \mathbb{D} \lex \mathbb{D}$ is divisible.
6. `example691_n_eq_one_counterexample`: Example `\label{example}`(i) (`main.tex:691-693`) at
   $n = 1$ ($M_1$ and $\prod_S M_1$ admit square roots and fail Boolean subdirect irreducibility).
7. `example9_2_odd_n_eq_one_counterexample`: Example `\label{9.2}`(i) and Theorem `\label{9.4}`
   illustration (`main.tex:1098-1099, 1282`) at $n = 1$ ($\sqrt{0} = 0$ and $X_1 = M_1$).
-/

public section

open PseudoMVAlgebra UnitIntervalPseudoMV

namespace Papers.arxiv_2306_06114

section SharedHelpers

private def idPseudoMVEquiv' {P : Type*} (inst₁ inst₂ : PseudoMVAlgebra P)
    (hadd : ∀ x y : P, @HAdd.hAdd P P P (@instHAdd P inst₁.toAddMonoid.toAdd) x y =
      @HAdd.hAdd P P P (@instHAdd P inst₂.toAddMonoid.toAdd) x y)
    (hL : ∀ x : P, @pNegL P inst₁ x = @pNegL P inst₂ x)
    (hR : ∀ x : P, @pNegR P inst₁ x = @pNegR P inst₂ x) : @PseudoMVEquiv P P inst₁ inst₂ :=
  @PseudoMVEquiv.mk P P inst₁ inst₂
    (@AddEquiv.mk P P inst₁.toAddMonoid.toAdd inst₂.toAddMonoid.toAdd (Equiv.refl P) hadd) hL hR

private def unitIntervalPMVToMVEquiv' (G : Type*) [AddCommGroup G] [Lattice G]
    [IsOrderedAddMonoid G] (u : G) [Fact (0 ≤ u)] :
    @PseudoMVEquiv (UnitIntervalPseudoMV G u) (UnitIntervalPseudoMV G u)
      UnitIntervalPseudoMV.instPseudoMVAlgebraFact
      (MVAlgebra.toPseudoMVAlgebra (UnitIntervalPseudoMV G u)) :=
  idPseudoMVEquiv' _ _
    (fun x y ↦ UnitIntervalPseudoMV.ext <| by
      change (@HAdd.hAdd _ _ _ (@instHAdd _ UnitIntervalPseudoMV.instPseudoMVAlgebraFact.toAdd)
        x y).val = (MVAlgebra.mvAdd x y).val
      rw [UnitIntervalPseudoMV.val_add, UnitIntervalPseudoMV.val_mvAdd])
    (fun x ↦ UnitIntervalPseudoMV.ext <| by
      rw [UnitIntervalPseudoMV.val_pNegL, MVAlgebra.pNegL_toPseudoMVAlgebra, val_mvNeg])
    (fun x ↦ UnitIntervalPseudoMV.ext <| by
      rw [val_pNegR, MVAlgebra.pNegR_toPseudoMVAlgebra, val_mvNeg, sub_eq_add_neg, add_comm])

private noncomputable def mvStrictClosureEquiv' (M : Type*) [MVAlgebra M] :
    @PseudoMVEquiv (mvStrictSquareRootClosure M) (mvStrictSquareRootClosure M)
      (instPseudoMVAlgebraMVStrictSquareRootClosure M)
      (@MVAlgebra.toPseudoMVAlgebra _ (instMVAlgebraMVStrictSquareRootClosure M)) :=
  let _ := MVAlgebra.toPseudoMVAlgebra M; let _ := mvUniversalAddCommGroup M
  let _ := mvUniversalIsOrderedAddMonoid M
  unitIntervalPMVToMVEquiv'
    (dyadicHullSubgroup (UniversalGroup M)) (dyadicHullUnit (universalUnit M))

private lemma not_three_mul_eq_pow_two (n : ℕ) (k : ℤ) : (2 : ℤ) ^ n ≠ 3 * k := fun h ↦ by
  have h32 : 3 ∣ 2 :=
    Nat.prime_three.dvd_of_dvd_pow (Int.natCast_dvd_natCast.mp ⟨k, by simpa using h⟩)
  omega

private lemma lexInt_le_total (p q : LexLatticeProd ℤ ℤ) : p ≤ q ∨ q ≤ p :=
  (lt_trichotomy p.fst q.fst).elim (fun h ↦ Or.inl (LexLatticeProd.le_iff.mpr (Or.inl h)))
    fun h ↦ h.elim (fun heq ↦ (le_total p.snd q.snd).elim
      (fun s ↦ Or.inl (LexLatticeProd.le_iff.mpr (Or.inr ⟨heq, s⟩)))
      (fun s ↦ Or.inr (LexLatticeProd.le_iff.mpr (Or.inr ⟨heq.symm, s⟩))))
      (fun h ↦ Or.inr (LexLatticeProd.le_iff.mpr (Or.inl h)))

private def lexIntScaledHom (c : ℕ) :
    UnitalLatticeAddMonoidHom (LexLatticeProd ℤ ℤ) (LexLatticeProd dyadicRat dyadicRat)
      ⟨1, 0⟩ ⟨1, 0⟩ :=
  let toF : LexLatticeProd ℤ ℤ → LexLatticeProd dyadicRat dyadicRat := fun p ↦
    ⟨⟨(p.fst : ℚ), intCast_mem_dyadicRat p.fst⟩, c • ⟨(p.snd : ℚ), intCast_mem_dyadicRat p.snd⟩⟩
  have hmono : ∀ {p q : LexLatticeProd ℤ ℤ}, p ≤ q → toF p ≤ toF q := fun {p q} h ↦
    (LexLatticeProd.le_iff.mp h).elim
      (fun hlt ↦ LexLatticeProd.le_iff.mpr (Or.inl <| by
        change (p.fst : ℚ) < (q.fst : ℚ); exact_mod_cast hlt))
      fun ⟨heq, hsnd⟩ ↦ LexLatticeProd.le_iff.mpr (Or.inr ⟨Subtype.ext (by simp [toF, heq]), by
        change (c : ℚ) * (p.snd : ℚ) ≤ (c : ℚ) * (q.snd : ℚ)
        exact mul_le_mul_of_nonneg_left (Int.cast_le.mpr hsnd) (Nat.cast_nonneg c)⟩)
  { toFun := toF
    map_zero' := LexLatticeProd.ext (Subtype.ext (by simp [toF])) (Subtype.ext (by simp [toF]))
    map_add' := fun p q ↦ LexLatticeProd.ext (Subtype.ext (by simp [toF])) (Subtype.ext <| by
      change (c : ℚ) * ((p.snd + q.snd : ℤ) : ℚ) =
        (c : ℚ) * (p.snd : ℚ) + (c : ℚ) * (q.snd : ℚ); push_cast; ring)
    map_sup' := fun p q ↦ (lexInt_le_total p q).elim
      (fun h ↦ by rw [sup_eq_right.mpr h, sup_eq_right.mpr (hmono h)])
      (fun h ↦ by rw [sup_eq_left.mpr h, sup_eq_left.mpr (hmono h)])
    map_inf' := fun p q ↦ (lexInt_le_total p q).elim
      (fun h ↦ by rw [inf_eq_left.mpr h, inf_eq_left.mpr (hmono h)])
      (fun h ↦ by rw [inf_eq_right.mpr h, inf_eq_right.mpr (hmono h)])
    map_unit' := LexLatticeProd.ext (Subtype.ext (by simp [toF])) (Subtype.ext (by simp [toF])) }

end SharedHelpers

section CritCounterexample

/-- Non-closure unital $\ell$-group embedding `(ℤ ×_lex ℤ, (1, 0)) → (𝔻 ×_lex 𝔻, (1, 0))`
given by `(a, b) ↦ (a, 3b)`, refuting condition `(i)` of Theorem `\label{th:crit}`
(`main.tex:604-612`). -/
def critTripleHom :
    UnitalLatticeAddMonoidHom (LexLatticeProd ℤ ℤ) (LexLatticeProd dyadicRat dyadicRat)
      ⟨1, 0⟩ ⟨1, 0⟩ :=
  lexIntScaledHom 3

/-- Pointwise evaluation of `critTripleHom`. -/
@[simp, grind =] lemma critTripleHom_apply (p : LexLatticeProd ℤ ℤ) :
    critTripleHom p = ⟨⟨(p.fst : ℚ), intCast_mem_dyadicRat p.fst⟩,
      3 • ⟨(p.snd : ℚ), intCast_mem_dyadicRat p.snd⟩⟩ := by
  rw [critTripleHom, lexIntScaledHom]; rfl

/-- Injectivity of `critTripleHom`. -/
theorem critTripleHom_injective : Function.Injective critTripleHom := fun p q hpq ↦ by
  have h1 := congrArg (fun x ↦ (x.fst : ℚ)) hpq; have h2 := congrArg (fun x ↦ (x.snd : ℚ)) hpq
  simp only [critTripleHom_apply] at h1 h2; simp only [AddSubgroupClass.coe_nsmul] at h2
  rw [nsmul_eq_mul, nsmul_eq_mul] at h2; push_cast at h2
  exact LexLatticeProd.ext (Int.cast_injective (α := ℚ) h1)
    (Int.cast_injective (α := ℚ) (by linarith))

/-- Strict square root `s(x) = (x - v)/2 + v` on `UnitIntervalPseudoMV (𝔻 ×_lex 𝔻) ⟨1, 0⟩`. -/
@[expose] noncomputable def critStrictSquareRoot :
    UnitIntervalPseudoMV (LexLatticeProd dyadicRat dyadicRat) ⟨1, 0⟩ →
      UnitIntervalPseudoMV (LexLatticeProd dyadicRat dyadicRat) ⟨1, 0⟩ :=
  let _ : Fact ((0 : dyadicRat) ≤ 1) := ⟨by change (0 : ℚ) ≤ 1; norm_num⟩
  divSquareRoot (fun h ↦ let ⟨a, ha⟩ := isTwoDivisible_dyadicRat h.fst
    let ⟨b, hb⟩ := isTwoDivisible_dyadicRat h.snd; ⟨⟨a, b⟩, LexLatticeProd.ext ha hb⟩)
    (AddSubgroup.mem_center_iff.mpr fun _ ↦ add_comm _ _)

/-- `critStrictSquareRoot` is a strict square root on `(𝔻 ×_lex 𝔻, ⟨1, 0⟩)`. -/
theorem isStrictSquareRoot_critStrictSquareRoot :
    let _ : Fact ((0 : dyadicRat) ≤ 1) := ⟨by change (0 : ℚ) ≤ 1; norm_num⟩
    IsStrictSquareRoot critStrictSquareRoot := by
  intro _; exact isStrictSquareRoot_divSquareRoot _
    (AddSubgroup.mem_center_iff.mpr fun _ ↦ add_comm _ _)

private lemma crit_hu : Order.IsStrongOrderUnit (⟨1, 0⟩ : LexLatticeProd ℤ ℤ) :=
  LexLatticeProd.isStrongOrderUnit_mk_of_pos Order.isStrongOrderUnit_one_int Int.zero_lt_one 0

private lemma crit_hv :
    Order.IsStrongOrderUnit (⟨1, 0⟩ : LexLatticeProd dyadicRat dyadicRat) :=
  LexLatticeProd.isStrongOrderUnit_mk_of_pos
    ((Order.isStrongOrderUnit_iff (u := (1 : dyadicRat))).mpr
      ⟨by change (0 : ℚ) ≤ 1; norm_num, fun q ↦ let ⟨n, hn⟩ := exists_nat_ge |(q : ℚ)|
        ⟨n, by change |(q : ℚ)| ≤ ((n • (1 : dyadicRat) : dyadicRat) : ℚ)
               simpa [nsmul_eq_mul] using hn⟩⟩)
    (show (0 : dyadicRat) < 1 by change (0 : ℚ) < 1; norm_num) 0

private def critStdHom := lexIntScaledHom 1

private lemma critStdHom_apply (p : LexLatticeProd ℤ ℤ) :
    critStdHom p = ⟨⟨(p.fst : ℚ), intCast_mem_dyadicRat p.fst⟩,
      ⟨(p.snd : ℚ), intCast_mem_dyadicRat p.snd⟩⟩ := by
  rw [critStdHom, lexIntScaledHom]; exact LexLatticeProd.ext rfl (one_nsmul _)

private lemma critStdHom_isStrictSquareRootClosure :
    let _ : IsOrderedAddMonoid (LexLatticeProd ℤ ℤ) :=
      { add_le_add_left := fun _ _ h c ↦ add_le_add_left h c }
    let _ : Fact ((0 : dyadicRat) ≤ 1) := ⟨by change (0 : ℚ) ≤ 1; norm_num⟩
    let _ : IsOrderedAddMonoid (LexLatticeProd dyadicRat dyadicRat) :=
      { add_le_add_left := fun _ _ h c ↦ add_le_add_left h c }
    IsStrictSquareRootClosure critStrictSquareRoot (UnitIntervalPseudoMV.mapHom critStdHom) := by
  intro _ _ _
  have hstd_inj : Function.Injective critStdHom := fun p q hpq ↦ by
    have h1 := congrArg (fun x ↦ (x.fst : ℚ)) hpq; have h2 := congrArg (fun x ↦ (x.snd : ℚ)) hpq
    simp only [critStdHom_apply] at h1 h2
    exact LexLatticeProd.ext (Int.cast_injective (α := ℚ) h1) (Int.cast_injective (α := ℚ) h2)
  rw [isStrictSquareRootClosure_iff_forall_exists_pow_two_nsmul crit_hu crit_hv critStdHom
    hstd_inj isStrictSquareRoot_critStrictSquareRoot]
  intro h; obtain ⟨n₁, m₁, hm₁⟩ := exists_pow_two_nsmul_eq_intCast_of_mem_dyadicRat h.fst.2
  obtain ⟨n₂, m₂, hm₂⟩ := exists_pow_two_nsmul_eq_intCast_of_mem_dyadicRat h.snd.2
  rw [nsmul_eq_mul] at hm₁ hm₂; refine ⟨n₁ + n₂, ⟨(2 ^ n₂) • m₁, (2 ^ n₁) • m₂⟩, ?_⟩
  rw [critStdHom_apply]; refine LexLatticeProd.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · change ((2 ^ (n₁ + n₂) : ℕ) : ℚ) * (h.fst : ℚ) = (((2 ^ n₂) • m₁ : ℤ) : ℚ)
    rw [pow_add, Nat.cast_mul, mul_comm ((2 ^ n₁ : ℕ) : ℚ), mul_assoc, hm₁, nsmul_eq_mul]
    push_cast; ring
  · change ((2 ^ (n₁ + n₂) : ℕ) : ℚ) * (h.snd : ℚ) = (((2 ^ n₁) • m₂ : ℤ) : ℚ)
    rw [pow_add, Nat.cast_mul, mul_assoc, hm₂, nsmul_eq_mul]; push_cast; ring

/-- Counterexample to Theorem `\label{th:crit}` (`main.tex:604-612`):
`N = UnitIntervalPseudoMV (𝔻 ×_lex 𝔻) ⟨1, 0⟩` is isomorphic to `mvStrictSquareRootClosure M`,
and `j := UnitIntervalPseudoMV.mapHom critTripleHom` embeds `M` into `N`, YET conditions (ii) and
(iii) fail for `critTripleHom` and `(N, critStrictSquareRoot, j)` is NOT a strict square root
closure of `M`. -/
theorem crit_counterexample :
    let _ : IsOrderedAddMonoid (LexLatticeProd ℤ ℤ) :=
      { add_le_add_left := fun _ _ h c ↦ add_le_add_left h c }
    let _ : Fact ((0 : dyadicRat) ≤ 1) := ⟨by change (0 : ℚ) ≤ 1; norm_num⟩
    let _ : IsOrderedAddMonoid (LexLatticeProd dyadicRat dyadicRat) :=
      { add_le_add_left := fun _ _ h c ↦ add_le_add_left h c }
    let M := UnitIntervalPseudoMV (LexLatticeProd ℤ ℤ) ⟨1, 0⟩
    let N := UnitIntervalPseudoMV (LexLatticeProd dyadicRat dyadicRat) ⟨1, 0⟩
    let j : PseudoMVHom M N := UnitIntervalPseudoMV.mapHom critTripleHom
    Function.Injective j ∧ IsStrictSquareRoot critStrictSquareRoot ∧
      Nonempty (PseudoMVEquiv N (mvStrictSquareRootClosure M)) ∧
      Nonempty (MVEquiv N (mvStrictSquareRootClosure M)) ∧
      (¬ ∃ (n : ℕ) (g : LexLatticeProd ℤ ℤ),
        (2 ^ n) • (⟨0, 1⟩ : LexLatticeProd dyadicRat dyadicRat) = critTripleHom g) ∧
      (let x₀ : N := ⟨⟨0, 1⟩,
        LexLatticeProd.le_iff.mpr (Or.inr ⟨rfl, by change (0 : ℚ) ≤ 1; norm_num⟩),
        LexLatticeProd.le_iff.mpr (Or.inl (by change (0 : ℚ) < 1; norm_num))⟩
      ¬ ∃ (n : ℕ) (xs : Fin (2 ^ n) → M),
        (2 ^ n) • x₀.val = ∑ k : Fin (2 ^ n), (j (xs k)).val) ∧
      ¬ IsStrictSquareRootClosure critStrictSquareRoot j := by
  intro instOrdG inst01 instOrdH M N j
  let instM :=
    UnitIntervalPseudoMV.instPseudoMVAlgebraFact (G := LexLatticeProd ℤ ℤ) (u := ⟨1, 0⟩)
  let instN := UnitIntervalPseudoMV.instPseudoMVAlgebraFact
    (G := LexLatticeProd dyadicRat dyadicRat) (u := ⟨1, 0⟩)
  let eM := unitIntervalPMVToMVEquiv' (LexLatticeProd ℤ ℤ) ⟨1, 0⟩
  let ePMV := @IsStrictSquareRootClosure.equiv M N (mvStrictSquareRootClosure M) instM instN
    (instPseudoMVAlgebraMVStrictSquareRootClosure M) critStrictSquareRoot
    (UnitIntervalPseudoMV.mapHom critStdHom) (mvStrictSquareRootClosureRoot M)
    (@PseudoMVHom.comp M M instM (MVAlgebra.toPseudoMVAlgebra M) (mvStrictSquareRootClosure M)
      (instPseudoMVAlgebraMVStrictSquareRootClosure M) (mvStrictSquareRootClosureHom M)
      (@PseudoMVEquiv.toPseudoMVHom M M instM (MVAlgebra.toPseudoMVAlgebra M) eM))
    critStdHom_isStrictSquareRootClosure
    (@IsStrictSquareRootClosure.of_equiv_left M M (mvStrictSquareRootClosure M) instM
      (MVAlgebra.toPseudoMVAlgebra M) (instPseudoMVAlgebraMVStrictSquareRootClosure M)
      (mvStrictSquareRootClosureRoot M) eM (mvStrictSquareRootClosureHom M)
      (isStrictSquareRootClosure_mvStrictSquareRootClosure M))
  let eMV : MVEquiv N (mvStrictSquareRootClosure M) := MVEquiv.equivPseudoMVEquiv.symm <|
    @PseudoMVEquiv.trans N N (MVAlgebra.toPseudoMVAlgebra N) instN (mvStrictSquareRootClosure M)
      (@MVAlgebra.toPseudoMVAlgebra _ (instMVAlgebraMVStrictSquareRootClosure M))
      (@PseudoMVEquiv.symm N N instN (MVAlgebra.toPseudoMVAlgebra N)
        (unitIntervalPMVToMVEquiv' (LexLatticeProd dyadicRat dyadicRat) ⟨1, 0⟩))
      (@PseudoMVEquiv.trans N (mvStrictSquareRootClosure M) instN
        (instPseudoMVAlgebraMVStrictSquareRootClosure M) (mvStrictSquareRootClosure M)
        (@MVAlgebra.toPseudoMVAlgebra _ (instMVAlgebraMVStrictSquareRootClosure M))
        ePMV (mvStrictClosureEquiv' M))
  have hfail_ii : ¬ ∃ (n : ℕ) (g : LexLatticeProd ℤ ℤ),
      (2 ^ n) • (⟨0, 1⟩ : LexLatticeProd dyadicRat dyadicRat) = critTripleHom g := by
    rintro ⟨n, g, hg⟩
    have hsnd := congrArg (fun p : LexLatticeProd dyadicRat dyadicRat ↦ (p.snd : ℚ)) hg
    change (2 ^ n : ℕ) • (1 : ℚ) = (3 : ℚ) * (g.snd : ℚ) at hsnd
    exact not_three_mul_eq_pow_two n g.snd
      (Int.cast_injective (α := ℚ) (by simpa [nsmul_eq_mul] using hsnd))
  refine ⟨(UnitIntervalPseudoMV.mapHom_injective_iff crit_hu critTripleHom).mpr
    critTripleHom_injective, isStrictSquareRoot_critStrictSquareRoot, ⟨ePMV⟩, ⟨eMV⟩, hfail_ii,
    ?_, ?_⟩
  · intro x₀ ⟨n, xs, hxs⟩
    let sndQ : LexLatticeProd dyadicRat dyadicRat →+ ℚ :=
      ⟨⟨fun p ↦ (p.snd : ℚ), rfl⟩, fun _ _ ↦ rfl⟩
    have hsnd := congrArg sndQ hxs
    have hk : ∀ k : Fin (2 ^ n), sndQ (j (xs k)).val = 3 * ((xs k).val.snd : ℚ) := fun k ↦ by
      change ((j (xs k)).val.snd : ℚ) = _; rw [UnitIntervalPseudoMV.val_mapHom_apply,
        critTripleHom_apply, AddSubgroupClass.coe_nsmul, nsmul_eq_mul]; push_cast; rfl
    simp only [map_nsmul, map_sum, nsmul_eq_mul, hk, ← Finset.mul_sum] at hsnd
    change ((2 ^ n : ℕ) : ℚ) * 1 = 3 * ∑ k : Fin (2 ^ n), ((xs k).val.snd : ℚ) at hsnd
    exact not_three_mul_eq_pow_two n (∑ k : Fin (2 ^ n), (xs k).val.snd)
      (Int.cast_injective (α := ℚ) (by simpa using hsnd))
  · rw [isStrictSquareRootClosure_iff_forall_exists_pow_two_nsmul crit_hu crit_hv critTripleHom
      critTripleHom_injective isStrictSquareRoot_critStrictSquareRoot]
    exact fun hall ↦ hfail_ii (hall ⟨0, 1⟩)

end CritCounterexample

section Prop921SubdirectCounterexample

/-- Additive subgroup of sequences `ℕ → dyadicRat` eventually equal to some `m / 2` (`m : ℤ`). -/
@[expose] def eventuallyHalfIntSubgroup : AddSubgroup (ℕ → dyadicRat) where
  carrier := {f | ∃ (N : ℕ) (m : ℤ), ∀ k : ℕ, N ≤ k → (f k : ℚ) = (m : ℚ) / 2}
  zero_mem' := ⟨0, 0, fun _ _ ↦ by norm_num⟩
  add_mem' := fun ⟨N₁, m₁, h₁⟩ ⟨N₂, m₂, h₂⟩ ↦ ⟨max N₁ N₂, m₁ + m₂, fun k hk ↦ by
    change (_ : ℚ) + _ = ((m₁ + m₂ : ℤ) : ℚ) / 2
    rw [h₁ k ((le_max_left _ _).trans hk), h₂ k ((le_max_right _ _).trans hk)]
    push_cast; ring⟩
  neg_mem' := fun ⟨N, m, h⟩ ↦ ⟨N, -m, fun k hk ↦ by
    change -(_ : ℚ) = ((-m : ℤ) : ℚ) / 2; rw [h k hk]; push_cast; ring⟩

/-- Additive lattice-ordered group of sequences `ℕ → dyadicRat` eventually equal to `m / 2`. -/
abbrev EventuallyHalfIntSeq : Type := eventuallyHalfIntSubgroup

namespace EventuallyHalfIntSeq

/-- Coordinatewise `Lattice` instance on `EventuallyHalfIntSeq`. -/
instance instLatticeEventuallyHalfIntSeq : Lattice EventuallyHalfIntSeq where
  __ := (inferInstance : PartialOrder EventuallyHalfIntSeq)
  sup f g := ⟨f.1 ⊔ g.1, let ⟨N₁, m₁, h₁⟩ := f.2; let ⟨N₂, m₂, h₂⟩ := g.2
    ⟨max N₁ N₂, max m₁ m₂, fun k hk ↦ by
      change max (f.1 k : ℚ) (g.1 k : ℚ) = ((max m₁ m₂ : ℤ) : ℚ) / 2
      rw [h₁ k ((le_max_left _ _).trans hk), h₂ k ((le_max_right _ _).trans hk)]
      rcases le_total m₁ m₂ with hm | hm <;>
        [rw [max_eq_right hm, max_eq_right]; rw [max_eq_left hm, max_eq_left]] <;>
        exact div_le_div_of_nonneg_right (Int.cast_le.mpr hm) (by norm_num)⟩⟩
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  sup_le _ _ _ h1 h2 k := sup_le (h1 k) (h2 k)
  inf f g := ⟨f.1 ⊓ g.1, let ⟨N₁, m₁, h₁⟩ := f.2; let ⟨N₂, m₂, h₂⟩ := g.2
    ⟨max N₁ N₂, min m₁ m₂, fun k hk ↦ by
      change min (f.1 k : ℚ) (g.1 k : ℚ) = ((min m₁ m₂ : ℤ) : ℚ) / 2
      rw [h₁ k ((le_max_left _ _).trans hk), h₂ k ((le_max_right _ _).trans hk)]
      rcases le_total m₁ m₂ with hm | hm <;>
        [rw [min_eq_left hm, min_eq_left]; rw [min_eq_right hm, min_eq_right]] <;>
        exact div_le_div_of_nonneg_right (Int.cast_le.mpr hm) (by norm_num)⟩⟩
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h1 h2 k := le_inf (h1 k) (h2 k)

/-- Translation-invariant order instance on `EventuallyHalfIntSeq`. -/
instance instIsOrderedAddMonoidEventuallyHalfIntSeq :
    IsOrderedAddMonoid EventuallyHalfIntSeq where
  add_le_add_left _ _ h c k := add_le_add_left (h k) (c.1 k)

end EventuallyHalfIntSeq

/-- Constant sequence `1` in `EventuallyHalfIntSeq`, serving as strong order unit. -/
@[expose] def eventuallyHalfIntUnit : EventuallyHalfIntSeq :=
  ⟨fun _ ↦ 1, ⟨0, 2, fun _ _ ↦ by norm_num⟩⟩

/-- Coordinate evaluation of `eventuallyHalfIntUnit`. -/
@[simp, grind =] lemma eventuallyHalfIntUnit_val (k : ℕ) : eventuallyHalfIntUnit.1 k = 1 := rfl

/-- Nonnegativity fact for `eventuallyHalfIntUnit`. -/
instance instFactLeZeroEventuallyHalfIntUnit :
    Fact ((0 : EventuallyHalfIntSeq) ≤ eventuallyHalfIntUnit) :=
  ⟨fun _ ↦ by change (0 : ℚ) ≤ 1; norm_num⟩

/-- `eventuallyHalfIntUnit` is a strong order unit of `EventuallyHalfIntSeq`. -/
theorem isStrongOrderUnit_eventuallyHalfIntUnit :
    Order.IsStrongOrderUnit eventuallyHalfIntUnit := by
  rw [Order.isStrongOrderUnit_iff]; refine ⟨Fact.out, fun f ↦ ?_⟩; obtain ⟨N, m, hm⟩ := f.2
  let n : ℕ := max (Int.natAbs m) ((Finset.range N).sup fun k ↦ Nat.ceil |(f.1 k : ℚ)|)
  refine ⟨n, fun k ↦ ?_⟩
  change max (f.1 k : ℚ) (-(f.1 k : ℚ)) ≤ ((n • (1 : dyadicRat) : dyadicRat) : ℚ)
  rw [AddSubgroupClass.coe_nsmul, nsmul_eq_mul, OneMemClass.coe_one, mul_one, ← abs_eq_max_neg]
  by_cases hk : N ≤ k
  · have hm_le : |(m : ℚ)| ≤ n := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]; exact_mod_cast le_max_left _ _
    rw [hm k hk, abs_div, show |(2 : ℚ)| = 2 by norm_num]; linarith [abs_nonneg (m : ℚ)]
  · exact (Nat.le_ceil _).trans (by exact_mod_cast (Finset.le_sup
      (Finset.mem_range.mpr (not_le.mp hk))).trans (le_max_right (Int.natAbs m) _ : _ ≤ n))

/-- Constant sequence `1 / 2` in `EventuallyHalfIntSeq`. -/
@[expose] def eventuallyHalfIntHalfSeq : EventuallyHalfIntSeq :=
  ⟨fun _ ↦ ⟨1 / 2, ⟨1, 1, by norm_num⟩⟩, ⟨0, 1, fun _ _ ↦ by norm_num⟩⟩

/-- Coordinate evaluation of `eventuallyHalfIntHalfSeq`. -/
@[simp, grind =] lemma eventuallyHalfIntHalfSeq_val (k : ℕ) :
    (eventuallyHalfIntHalfSeq.1 k : ℚ) = 1 / 2 := rfl

/-- `2 • eventuallyHalfIntHalfSeq = eventuallyHalfIntUnit` in `EventuallyHalfIntSeq`. -/
theorem two_nsmul_eventuallyHalfIntHalfSeq :
    2 • eventuallyHalfIntHalfSeq = eventuallyHalfIntUnit := by
  ext k; change ((2 • eventuallyHalfIntHalfSeq.1 k : dyadicRat) : ℚ) = 1
  rw [AddSubgroupClass.coe_nsmul, nsmul_eq_mul, eventuallyHalfIntHalfSeq_val]; norm_num

/-- The element `u / 2` in `UnitIntervalPseudoMV EventuallyHalfIntSeq eventuallyHalfIntUnit`. -/
@[expose] def eventuallyHalfIntMid :
    UnitIntervalPseudoMV EventuallyHalfIntSeq eventuallyHalfIntUnit :=
  ⟨eventuallyHalfIntHalfSeq, fun _ ↦ by change (0 : ℚ) ≤ 1 / 2; norm_num,
    fun _ ↦ by change (1 / 2 : ℚ) ≤ 1; norm_num⟩

/-- Subdirect inclusion from `UnitIntervalPseudoMV EventuallyHalfIntSeq eventuallyHalfIntUnit`
into the countable product `∀ _ : ℕ, UnitIntervalPseudoMV dyadicRat 1`. -/
@[expose] def eventuallyHalfIntSubdirectHom :
    let _ : Fact ((0 : dyadicRat) ≤ 1) := ⟨by change (0 : ℚ) ≤ 1; norm_num⟩
    PseudoMVHom (UnitIntervalPseudoMV EventuallyHalfIntSeq eventuallyHalfIntUnit)
      (∀ _ : ℕ, UnitIntervalPseudoMV dyadicRat 1) :=
  let _ : Fact ((0 : dyadicRat) ≤ 1) := ⟨by change (0 : ℚ) ≤ 1; norm_num⟩
  PseudoMVHom.pi fun k ↦ UnitIntervalPseudoMV.mapHom
    { toFun := fun f ↦ f.1 k, map_zero' := rfl, map_add' := fun _ _ ↦ rfl,
      map_sup' := fun _ _ ↦ rfl, map_inf' := fun _ _ ↦ rfl, map_unit' := rfl }

/-- Pointwise evaluation of `eventuallyHalfIntSubdirectHom`. -/
lemma eventuallyHalfIntSubdirectHom_apply
    (x : UnitIntervalPseudoMV EventuallyHalfIntSeq eventuallyHalfIntUnit) (k : ℕ) :
    let _ : Fact ((0 : dyadicRat) ≤ 1) := ⟨by change (0 : ℚ) ≤ 1; norm_num⟩
    (eventuallyHalfIntSubdirectHom x k).val = x.val.1 k := rfl

/-- Counterexample to the subdirect-product converse of Proposition `\label{9.2.1}`(ii)
(`main.tex:1170-1171`): `UnitIntervalPseudoMV EventuallyHalfIntSeq eventuallyHalfIntUnit` is
symmetric, contains `u / 2`, and embeds subdirectly into `∀ _ : ℕ, UnitIntervalPseudoMV 𝔻 1`;
at `x = eventuallyHalfIntMid`, each coordinate `φ x k` has an element square root (witness `3/4`),
YET `x` itself has no element square root in `UnitIntervalPseudoMV EventuallyHalfIntSeq u`. -/
theorem prop9_2_1_subdirect_counterexample :
    let _ : Fact ((0 : dyadicRat) ≤ 1) := ⟨by change (0 : ℚ) ≤ 1; norm_num⟩
    let G := EventuallyHalfIntSeq; let u := eventuallyHalfIntUnit
    let M := UnitIntervalPseudoMV G u
    let φ : PseudoMVHom M (∀ _ : ℕ, UnitIntervalPseudoMV dyadicRat 1) :=
      eventuallyHalfIntSubdirectHom
    Order.IsStrongOrderUnit u ∧ 2 • eventuallyHalfIntHalfSeq = u ∧ IsSymmetricPseudoMV M ∧
      IsSubdirectEmbedding φ ∧ (∀ k : ℕ, HasElementSquareRoot (φ eventuallyHalfIntMid k)) ∧
      ¬ HasElementSquareRoot eventuallyHalfIntMid := by
  intro inst01 G u M φ
  have hsymM : IsSymmetricPseudoMV M :=
    UnitIntervalPseudoMV.isSymmetricPseudoMV_iff_comm_unit.mpr fun x _ _ ↦ add_comm x u
  refine ⟨isStrongOrderUnit_eventuallyHalfIntUnit, two_nsmul_eventuallyHalfIntHalfSeq, hsymM,
    (isSubdirectEmbedding_iff φ).mpr ⟨fun _ _ hxy ↦ UnitIntervalPseudoMV.ext (Subtype.ext
      (funext fun k ↦ congrArg UnitIntervalPseudoMV.val (congrFun hxy k))),
      fun k y ↦ by classical
        let g : G := ⟨fun j ↦ if j = k then y.val else 0,
          ⟨k + 1, 0, fun j hj ↦ by simp [show j ≠ k by omega]⟩⟩
        refine ⟨⟨g, fun j ↦ by dsimp [g]; split_ifs; exacts [y.val_nonneg, le_rfl],
          fun j ↦ by
            change (if j = k then y.val else 0) ≤ eventuallyHalfIntUnit.1 j
            rw [eventuallyHalfIntUnit_val]; split_ifs
            exacts [y.val_le_unit, (by change (0 : ℚ) ≤ 1; norm_num)]⟩,
          UnitIntervalPseudoMV.ext (by
            change (eventuallyHalfIntSubdirectHom _ k).val = y.val
            rw [eventuallyHalfIntSubdirectHom_apply]; simp [g])⟩⟩,
    fun k ↦ ?_, fun hnot ↦ ?_⟩
  · have hsymD : IsSymmetricPseudoMV (UnitIntervalPseudoMV dyadicRat 1) :=
      UnitIntervalPseudoMV.isSymmetricPseudoMV_iff_comm_unit.mpr fun x _ _ ↦ add_comm x 1
    rw [hasElementSquareRoot_iff_exists_half_add_unit hsymD ⟨⟨1 / 2, ⟨1, 1, by norm_num⟩⟩,
      Subtype.ext <| by
        change ((2 • (⟨1 / 2, _⟩ : dyadicRat) : dyadicRat) : ℚ) = 1
        rw [AddSubgroupClass.coe_nsmul, nsmul_eq_mul]; norm_num⟩]
    refine ⟨⟨3 / 4, ⟨3, 2, by norm_num⟩⟩, Subtype.ext <| ?_⟩
    change ((2 • (⟨3 / 4, _⟩ : dyadicRat) : dyadicRat) : ℚ) =
      ((eventuallyHalfIntSubdirectHom eventuallyHalfIntMid k).val : ℚ) + 1
    rw [AddSubgroupClass.coe_nsmul, nsmul_eq_mul, eventuallyHalfIntSubdirectHom_apply]
    change 2 * (3 / 4 : ℚ) = (eventuallyHalfIntHalfSeq.1 k : ℚ) + 1
    rw [eventuallyHalfIntHalfSeq_val]; norm_num
  · rw [hasElementSquareRoot_iff_exists_half_add_unit hsymM
      ⟨eventuallyHalfIntHalfSeq, two_nsmul_eventuallyHalfIntHalfSeq⟩] at hnot
    obtain ⟨a, ha⟩ := hnot; obtain ⟨N, m, hm⟩ := a.2
    have hN := congrArg (fun f : G ↦ (f.1 N : ℚ)) ha
    change ((2 • a.1 N : dyadicRat) : ℚ) =
      (eventuallyHalfIntHalfSeq.1 N : ℚ) + (u.1 N : ℚ) at hN
    rw [AddSubgroupClass.coe_nsmul, nsmul_eq_mul, hm N le_rfl, eventuallyHalfIntHalfSeq_val,
      eventuallyHalfIntUnit_val] at hN
    have hm2 : (2 * m : ℤ) = 3 := Int.cast_injective (α := ℚ) (by
      push_cast; change 2 * ((m : ℚ) / 2) = 1 / 2 + 1 at hN; linarith)
    omega

end Prop921SubdirectCounterexample

section Thm94WeakSquareRootCounterexample

/-- Counterexample to Theorem `\label{9.4}`(i) (`main.tex:1249`):
in `M = UnitIntervalPseudoMV ℤ 4`, `X₁ = elementSquareRootSubalgebra` contains `x = 2` (whose
square root is `a = 3`), yet `a ∉ X₁`, so `X₁` fails `HasWeakSquareRootProperty` and does not
even admit an intrinsic weak square root (`¬ HasWeakSquareRoot X₁`). -/
theorem thm9_4_counterexample :
    let _ : Fact ((0 : ℤ) ≤ 4) := ⟨by decide⟩
    let M := UnitIntervalPseudoMV ℤ (4 : ℤ)
    let h2u : ∃ c : ℤ, 2 • c = (4 : ℤ) := ⟨2, rfl⟩
    let X₁ := elementSquareRootSubalgebra (G := ℤ) (u := (4 : ℤ)) h2u
    let x : M := ⟨2, by decide, by decide⟩; let a : M := ⟨3, by decide, by decide⟩
    IsElementSquareRoot x a ∧ x ∈ X₁ ∧ ¬ HasElementSquareRoot a ∧ a ∉ X₁ ∧
      ¬ HasWeakSquareRootProperty X₁ ∧ ¬ HasWeakSquareRoot X₁ := by
  intro inst04 M h2u X₁ x a
  have hsym : IsSymmetricPseudoMV M :=
    UnitIntervalPseudoMV.isSymmetricPseudoMV_iff_comm_unit.mpr fun z _ _ ↦ add_comm z 4
  have hxa : IsElementSquareRoot x a :=
    (isElementSquareRoot_iff_two_nsmul_eq_add_unit hsym h2u x a).mpr (by decide)
  have hx_mem : x ∈ X₁ := (mem_elementSquareRootSubalgebra h2u).mpr ⟨a, hxa⟩
  have ha_not_root : ¬ HasElementSquareRoot a := by
    rw [hasElementSquareRoot_iff_exists_half_add_unit hsym h2u a]
    rintro ⟨c, hc⟩; change 2 * c = 3 + 4 at hc; omega
  have ha_not_mem : a ∉ X₁ := fun ha ↦ ha_not_root ((mem_elementSquareRootSubalgebra h2u).mp ha)
  refine ⟨hxa, hx_mem, ha_not_root, ha_not_mem, fun hprop ↦ ?_, fun hall ↦ ?_⟩
  · rw [hasWeakSquareRootProperty_iff] at hprop
    obtain ⟨b, hb, hb_mem⟩ := hprop x hx_mem; exact ha_not_mem ((hxa.unique hb) ▸ hb_mem)
  · rw [hasWeakSquareRoot_iff_forall_hasElementSquareRoot] at hall
    obtain ⟨y, hy⟩ := hall ⟨x, hx_mem⟩
    have hmul : ((y.1.val - 4 + y.1.val) ⊔ 0) = 2 := by
      simpa only [PseudoMVSubalgebra.coe_pMul, UnitIntervalPseudoMV.val_pMul] using
        congrArg (fun z : X₁ ↦ z.1.val) hy.1
    obtain ⟨c, hc⟩ := (hasElementSquareRoot_iff_exists_half_add_unit hsym h2u y.1).mp
      ((mem_elementSquareRootSubalgebra h2u).mp y.2)
    change 2 * c = y.1.val + 4 at hc; have hy0 := y.1.val_nonneg; have hy4 := y.1.val_le_unit
    omega

end Thm94WeakSquareRootCounterexample

section ChangAndBooleanM1Counterexamples

/-- Summary re-export of Chang's MV-algebra counterexample (`ChangCounterexample.lean`), refuting
Theorem `\label{n10}`(ii) (`main.tex:869-877`), Remarks `\label{rm:example}`(i),(v), Example
`\label{ex:D(M)}`(5), and answering the Open Problem (`main.tex:1073-1075`) in the negative. -/
theorem changMV_counterexample_summary :
    let _ : IsOrderedAddMonoid (LexLatticeProd ℤ ℤ) :=
      { add_le_add_left := fun _ _ h c ↦ add_le_add_left h c }
    let M := UnitIntervalPseudoMV (LexLatticeProd ℤ ℤ) ⟨1, 0⟩
    let _ : PseudoMVAlgebra M := MVAlgebra.toPseudoMVAlgebra M
    let I₁ := booleanPrimeNormalInf M; let I₂ := nonBooleanPrimeNormalInf M
    let _ : MVAlgebra I₁.Quotient :=
      @PseudoMVAlgebra.toMVAlgebraOfAddComm I₁.Quotient _ fun q₁ q₂ ↦
        I₁.quotient_induction_on q₁ fun x ↦ I₁.quotient_induction_on q₂ fun y ↦ by
          rw [← I₁.quotientMk_add, ← I₁.quotientMk_add,
            show x + y = y + x from MVAlgebra.mvAdd_comm x y]
    let _ : MVAlgebra I₂.Quotient :=
      @PseudoMVAlgebra.toMVAlgebraOfAddComm I₂.Quotient _ fun q₁ q₂ ↦
        I₂.quotient_induction_on q₁ fun x ↦ I₂.quotient_induction_on q₂ fun y ↦ by
          rw [← I₂.quotientMk_add, ← I₂.quotientMk_add,
            show x + y = y + x from MVAlgebra.mvAdd_comm x y]
    nonBooleanPrimeNormalInf M = ⊥ ∧ (booleanPrimeNormalIdeals M).Nonempty ∧
      ¬ HasBoolNonBoolSplit M ∧ ¬ HasSquareRootClosure M ∧
      (∀ (r : mvStrictSquareRootClosure M → mvStrictSquareRootClosure M)
          (i : MVHom M (mvStrictSquareRootClosure M)), ¬ IsSquareRootClosure r i) ∧
      (∀ (r : I₁.Quotient × mvStrictSquareRootClosure I₂.Quotient →
            I₁.Quotient × mvStrictSquareRootClosure I₂.Quotient)
          (i : MVHom M (I₁.Quotient × mvStrictSquareRootClosure I₂.Quotient)),
          ¬ IsSquareRootClosure r i) := by
  intro instOrd M instPMV I₁ I₂ instQ1 instQ2
  exact ⟨changMV_nonBooleanPrimeNormalInf_eq_bot, changMV_booleanPrimeNormalIdeals_nonempty,
    changMV_not_hasBoolNonBoolSplit, changMV_not_hasSquareRootClosure,
    changMV_not_isSquareRootClosure_quotientProd.1,
    changMV_not_isSquareRootClosure_quotientProd.2⟩

private lemma booleanTwoElement_isBoolean : IsBooleanPseudoMV (UnitIntervalPseudoMV ℤ (1 : ℤ)) :=
  fun x ↦ (isBooleanElement_iff x).mpr (UnitIntervalPseudoMV.ext <| by
    rw [UnitIntervalPseudoMV.val_add]; have h0 := x.val_nonneg; have h1 := x.val_le_unit; omega)

private lemma booleanTwoElement_isBoolean_mv :
    @IsBooleanPseudoMV (UnitIntervalPseudoMV ℤ (1 : ℤ))
      (MVAlgebra.toPseudoMVAlgebra (UnitIntervalPseudoMV ℤ (1 : ℤ))) := fun x ↦ by
  let _ : PseudoMVAlgebra (UnitIntervalPseudoMV ℤ (1 : ℤ)) := MVAlgebra.toPseudoMVAlgebra _
  exact (isBooleanElement_iff x).mpr (UnitIntervalPseudoMV.ext <| by
    change (MVAlgebra.mvAdd x x).val = x.val
    rw [UnitIntervalPseudoMV.val_mvAdd]
    have h0 := x.val_nonneg; have h1 := x.val_le_unit; omega)

/-- Refutation of Remark `\label{rm:example}`(iv) (`main.tex:1022`) on the two-element Boolean
MV-algebra `M₁ = UnitIntervalPseudoMV ℤ (1 : ℤ)`. -/
theorem booleanTwoElement_rmk_example_iv_refutation :
    let M₁ := UnitIntervalPseudoMV ℤ (1 : ℤ)
    nonBooleanPrimeNormalIdeals M₁ = ∅ ∧
      (⊤ : PseudoMVIdeal M₁) ∉ nonBooleanPrimeNormalIdeals M₁ ∧
      nonBooleanPrimeNormalInf M₁ = ⊤ ∧ nonBooleanPrimeNormalInf M₁ ≠ ⊥ ∧
      booleanPrimeNormalIdeals M₁ = {⊥} ∧ booleanPrimeNormalInf M₁ = ⊥ ∧
      IsSquareRootClosure (id : M₁ → M₁) (MVHom.id M₁) ∧
      ¬ Nonempty (MVEquiv M₁ (mvStrictSquareRootClosure M₁)) := by
  intro M₁
  have hbot_ne_top : (⊥ : PseudoMVIdeal M₁) ≠ ⊤ := fun h ↦
    absurd (congrArg UnitIntervalPseudoMV.val
      (PseudoMVIdeal.mem_bot.mp (h ▸ PseudoMVIdeal.mem_top (1 : M₁)))) (by decide)
  have _ : Nontrivial M₁ :=
    ⟨⟨0, 1, fun h ↦ absurd (congrArg UnitIntervalPseudoMV.val h) (by decide)⟩⟩
  have hnb : nonBooleanPrimeNormalIdeals M₁ = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun P hP ↦
    ((mem_nonBooleanPrimeNormalIdeals (P := P)).mp hP).2.2
      ⟨((mem_nonBooleanPrimeNormalIdeals (P := P)).mp hP).2.1, fun x ↦ by
        rw [(isBooleanElement_iff_inf_pNegL_eq_zero x).mp (booleanTwoElement_isBoolean x)]
        exact P.zero_mem⟩
  have hI2 : nonBooleanPrimeNormalInf M₁ = ⊤ := by
    rw [nonBooleanPrimeNormalInf_def, hnb, sInf_empty]
  have hb : booleanPrimeNormalIdeals M₁ = {⊥} := by
    ext P; rw [mem_booleanPrimeNormalIdeals, Set.mem_singleton_iff]
    refine ⟨fun ⟨hP, _⟩ ↦ bot_unique fun x hx ↦ ?_, fun hP ↦ hP ▸
      ⟨(PseudoMVIdeal.isPrime_iff (⊥ : PseudoMVIdeal M₁)).mpr ⟨hbot_ne_top, fun a b hab ↦ ?_⟩,
        ⟨PseudoMVIdeal.isNormal_of_add_comm (fun x y ↦ UnitIntervalPseudoMV.ext <| by
          rw [UnitIntervalPseudoMV.val_add, UnitIntervalPseudoMV.val_add, add_comm]) _,
         fun x ↦ by
          rw [(isBooleanElement_iff_inf_pNegL_eq_zero x).mp (booleanTwoElement_isBoolean x)]
          exact zero_mem _⟩⟩⟩
    · have h0 := x.val_nonneg; have h1 := x.val_le_unit
      rcases (by omega : x.val = 0 ∨ x.val = 1) with h0 | h1
      · exact PseudoMVIdeal.mem_bot.mpr (UnitIntervalPseudoMV.ext h0)
      · exact False.elim (hP.ne_top ((PseudoMVIdeal.eq_top_iff_one_mem P).mpr
          (UnitIntervalPseudoMV.ext (h1.trans UnitIntervalPseudoMV.val_one.symm) ▸ hx)))
    · rw [PseudoMVIdeal.mem_bot] at hab ⊢
      have hv := congrArg UnitIntervalPseudoMV.val hab
      rw [UnitIntervalPseudoMV.val_inf, UnitIntervalPseudoMV.val_zero] at hv
      exact (min_eq_iff.mp hv).elim (fun h ↦ Or.inl (UnitIntervalPseudoMV.ext h.1))
        (fun h ↦ Or.inr (UnitIntervalPseudoMV.ext h.1))
  exact ⟨hnb, by rw [hnb]; exact Set.notMem_empty ⊤, hI2, fun h ↦ hbot_ne_top (h.symm.trans hI2),
    hb, by rw [booleanPrimeNormalInf_def, hb, sInf_singleton],
    isSquareRootClosure_id_of_isBoolean booleanTwoElement_isBoolean_mv,
    not_nonempty_mvEquiv_mvStrictSquareRootClosure_of_isBoolean M₁ booleanTwoElement_isBoolean_mv⟩

end ChangAndBooleanM1Counterexamples

section HeisenbergDyadicErratum

/-- Local lexicographic linear order on `Additive (TauCeti.HeisenbergGroup dyadicRat)`. -/
noncomputable local instance instLinearOrderAdditiveHeisenbergDyadic :
    LinearOrder (Additive (TauCeti.HeisenbergGroup dyadicRat)) :=
  heisenbergLexLinearOrder dyadicRat

local instance instAddLeftMonoAdditiveHeisenbergDyadic :
    AddLeftMono (Additive (TauCeti.HeisenbergGroup dyadicRat)) :=
  heisenbergLexLinearOrder_addLeftMono dyadicRat

local instance instAddRightMonoAdditiveHeisenbergDyadic :
    AddRightMono (Additive (TauCeti.HeisenbergGroup dyadicRat)) :=
  heisenbergLexLinearOrder_addRightMono dyadicRat

/-- Counterexample to the divisibility claim for $G_2 = \mathbb{D} \lex \mathbb{D} \lex
\mathbb{D}$ in Example `\label{div001}`(i) (`main.tex:214`): `G₂` is linearly ordered and
$2$-divisible (`isTwoDivisible_heisenbergDyadic`), which suffices for $G_1 \in \mathcal{RDG}$,
yet `G₂` is NOT divisible (`(1, 0, 0)` has no third root because $1/3 \notin \mathbb{D}$). -/
theorem heisenbergDyadic_not_divisible_counterexample :
    let G₂ := Additive (TauCeti.HeisenbergGroup dyadicRat)
    IsTwoDivisible G₂ ∧
      (¬ ∃ x : G₂, 3 • x = heisenbergUnit dyadicRat) ∧
      ¬ Group.IsDivisible (TauCeti.HeisenbergGroup dyadicRat) := by
  intro G₂
  have hnot3 : ¬ ∃ x : G₂, 3 • x = heisenbergUnit dyadicRat := by
    rintro ⟨x, hx⟩
    have ha := congrArg (fun g : G₂ ↦ (g.toMul.x : ℚ)) hx
    rw [toMul_nsmul, TauCeti.HeisenbergGroup.pow_eq, heisenbergUnit_toMul_x] at ha
    change ((3 • x.toMul.x : dyadicRat) : ℚ) = 1 at ha
    rw [AddSubgroupClass.coe_nsmul, nsmul_eq_mul] at ha
    obtain ⟨m, k, hm⟩ := mem_dyadicRat.mp x.toMul.x.2
    rw [hm] at ha
    have h2k : (2 : ℚ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    field_simp at ha
    have h3m : (2 : ℤ) ^ k = 3 * m := by exact_mod_cast ha.symm
    exact not_three_mul_eq_pow_two k m h3m
  refine ⟨isTwoDivisible_heisenbergDyadic, hnot3, fun hdiv ↦ hnot3 ?_⟩
  obtain ⟨x, hx⟩ := hdiv.exists_pow_eq (heisenbergUnit dyadicRat).toMul 3 (by decide)
  exact ⟨Additive.ofMul x, Additive.toMul.injective (by rw [toMul_nsmul, toMul_ofMul]; exact hx)⟩

end HeisenbergDyadicErratum

section FiniteMVOneErrata

private lemma not_isBooleanSubdirectlyIrreducible_of_isBoolean {A : Type*} [PseudoMVAlgebra A]
    [Nontrivial A] (hA : IsBooleanPseudoMV A) : ¬ IsBooleanSubdirectlyIrreducible A := by
  intro hirr
  let _ : Fact ((0 : ℤ) ≤ 0) := ⟨le_rfl⟩
  let N₀ := UnitIntervalPseudoMV ℤ (0 : ℤ)
  have hN₀ : ∀ x : N₀, x = 0 := fun x ↦
    UnitIntervalPseudoMV.ext (le_antisymm x.val_le_unit x.val_nonneg)
  let trivHom : PseudoMVHom A N₀ :=
    { toFun := fun _ ↦ 0
      map_zero' := rfl
      map_add' := fun _ _ ↦ (hN₀ _).symm
      map_pNegL' := fun _ ↦ (hN₀ _).symm
      map_pNegR' := fun _ ↦ (hN₀ _).symm }
  let f : PseudoMVHom A (A × N₀) := PseudoMVHom.prod (PseudoMVHom.id A) trivHom
  have hf : Function.Injective f := fun _ _ h ↦ congrArg Prod.fst h
  have hinj := hirr.snd_comp_injective hA hf
  obtain ⟨a, ha⟩ := exists_ne (0 : A)
  exact ha (hinj (by simp [f, trivHom])).symm

/-- Counterexample to Example `\label{example}`(i) (`main.tex:691-693`) at `n = 1` (under the
paper's convention $\mathbb{N} = \{1, 2, \dots\}$): $M_1 = \Gamma(\mathbb{Z}, 1) = \{0, 1\}$ is
a Boolean algebra, so both $M_1$ and $\prod_{i \in S} M_1$ admit square roots (`id`), while for
every non-empty `S`, neither is Boolean subdirectly irreducible. -/
theorem example691_n_eq_one_counterexample {S : Type*} [Nonempty S] :
    let _ : Fact ((0 : ℤ) ≤ 1) := ⟨zero_le_one⟩
    let M₁ := UnitIntervalPseudoMV ℤ (1 : ℤ)
    HasSquareRoot M₁ ∧ ¬ IsBooleanSubdirectlyIrreducible M₁ ∧
      HasSquareRoot (∀ _ : S, M₁) ∧ ¬ IsBooleanSubdirectlyIrreducible (∀ _ : S, M₁) := by
  intro _ M₁
  have _ : Nontrivial M₁ :=
    ⟨⟨0, 1, fun h ↦ absurd (congrArg UnitIntervalPseudoMV.val h) (by decide)⟩⟩
  have hPi : IsBooleanPseudoMV (∀ _ : S, M₁) :=
    IsBooleanPseudoMV.pi fun _ ↦ booleanTwoElement_isBoolean
  exact ⟨⟨id, isSquareRoot_id_iff_forall_isBooleanElement.mpr booleanTwoElement_isBoolean⟩,
    not_isBooleanSubdirectlyIrreducible_of_isBoolean booleanTwoElement_isBoolean,
    ⟨id, isSquareRoot_id_iff_forall_isBooleanElement.mpr hPi⟩,
    not_isBooleanSubdirectlyIrreducible_of_isBoolean hPi⟩

/-- Counterexample to Example `\label{9.2}`(i) and the Theorem `\label{9.4}` illustration
(`main.tex:1098-1099, 1282`) at `n = 1`: in $M_1 = \Gamma(\mathbb{Z}, 1) = \{0, 1\}$,
$2(n-1)/(2n-1) = 0$ admits the element square root $\sqrt{0} = 0$, and $X_1 = M_1$ is the full
pseudo MV-subalgebra `⊤`. -/
theorem example9_2_odd_n_eq_one_counterexample :
    let _ : Fact ((0 : ℤ) ≤ 1) := ⟨zero_le_one⟩
    let M₁ := UnitIntervalPseudoMV ℤ (1 : ℤ)
    IsElementSquareRoot (0 : M₁) 0 ∧ HasElementSquareRoot (0 : M₁) ∧
      IsElementSquareRoot (1 : M₁) 1 ∧
      ∃ S : PseudoMVSubalgebra M₁, (S : Set M₁) = {x : M₁ | HasElementSquareRoot x} := by
  intro _ M₁
  have h0 : IsElementSquareRoot (0 : M₁) 0 := by
    refine ⟨pMul_zero 0, fun y hy ↦ ?_⟩
    have h1 := UnitIntervalPseudoMV.le_def.mp hy
    rw [UnitIntervalPseudoMV.val_pMul, UnitIntervalPseudoMV.val_zero] at h1
    have hyn := y.val_nonneg; have hyu := y.val_le_unit
    rw [UnitIntervalPseudoMV.le_def, UnitIntervalPseudoMV.val_zero]; omega
  have h1 : IsElementSquareRoot (1 : M₁) 1 := isElementSquareRoot_one
  refine ⟨h0, ⟨0, h0⟩, h1, ⊤, ?_⟩
  rw [PseudoMVSubalgebra.coe_top, eq_comm, Set.eq_univ_iff_forall]
  intro x
  have hxn := x.val_nonneg; have hxu := x.val_le_unit
  rcases (by omega : x.val = 0 ∨ x.val = 1) with hx0 | hx1
  · exact (UnitIntervalPseudoMV.ext hx0 : x = 0) ▸ ⟨0, h0⟩
  · exact (UnitIntervalPseudoMV.ext (hx1.trans UnitIntervalPseudoMV.val_one.symm) : x = 1) ▸
      ⟨1, h1⟩

end FiniteMVOneErrata

end Papers.arxiv_2306_06114
