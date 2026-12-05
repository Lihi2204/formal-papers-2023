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
public import PaperLib.Algebra.Order.LatticeGroup.Product
public import PaperLib.Algebra.PseudoMVAlgebra.Basic
public import PaperLib.Algebra.PseudoMVAlgebra.Hom
public import PaperLib.Algebra.PseudoMVAlgebra.Ideal.Defs
public import PaperLib.Algebra.PseudoMVAlgebra.SquareRoot.Defs
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2306_06114.ElementSquareRoot
public import Papers.arxiv_2306_06114.GreatestWeakSquareRoot
public import Papers.arxiv_2306_06114.RDGExamples
public import Papers.arxiv_2306_06114.SquareRootClosure
public import Papers.arxiv_2306_06114.StrictClosure
public import Papers.arxiv_2306_06114.StrictIdeals
public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Basic

import PaperLib.Algebra.PseudoMVAlgebra.Ideal.Normal
import PaperLib.Algebra.PseudoMVAlgebra.Ideal.Prime
import PaperLib.Algebra.PseudoMVAlgebra.Ideal.Quotient
import PaperLib.Algebra.PseudoMVAlgebra.Ideal.Representable
import PaperLib.Algebra.PseudoMVAlgebra.Interval
import PaperLib.Algebra.PseudoMVAlgebra.Representation.Perfect
import PaperLib.Algebra.PseudoMVAlgebra.SquareRoot.Basic
import PaperLib.Algebra.PseudoMVAlgebra.SquareRoot.Decomposition
import PaperLib.Algebra.PseudoMVAlgebra.SquareRoot.UnitInterval
import Papers.arxiv_2306_06114.ChangCounterexample

/-!
# Concrete Closure, Ideal-Spectrum, and Element Square-Root Examples

Formalization of concrete examples and remarks from Sections 6–7 of
`main.tex` (`arXiv:2306.06114`) under standard Lean axioms:
- Example `\label{example}` (`main.tex:691-695`): Boolean subdirect irreducibility and absence of
  square roots for $M_n$ ($n \ge 2$), direct powers, and at-least-three-element chains.
- Remark `\label{rm:example}` (`main.tex:1015-1031`): prime-normal spectra, $I_1, I_2$,
  `\eqref{nn12}`, and closures for chains/products with $X(M)_1 = \emptyset$, $M_n$ ($n \ge 2$),
  $\Gamma(\mathbb R, 1)$, $M_1$, Chang's MV-algebra, and $B \times [0, 1]$.
- Example `\label{9.2}` & Theorem `\label{9.4}` (`main.tex:1096-1113, 1282`): element square roots
  on $M_3$, $M_{2n-1}$, $M_{2n}$, and $\Gamma(\mathbb{Z} \lex \mathbb{Z} \lex \mathbb{Z},
  (1, 0, 0))$.

## Source correspondence

Corresponds to `main.tex`: Example `\label{example}` (691–695,
repaired `n ≥ 2` in part (i)), Remark `\label{rm:example}` (1015–1031, repaired (i)–(ii)),
Example `\label{9.2}` (1096–1113, repaired `n ≥ 2` for $M_{2n-1}$), and Theorem `\label{9.4}`
illustration (1282, repaired `n ≥ 2` for $M_{2n-1}$).

## Formalization Notes

- Example `\label{example}`(i) (`main.tex:691-693`): under $n \in \mathbb{N} = \{1, 2, \dots\}$,
  the two-element Boolean algebra $M_1$ and its non-empty powers admit square roots and fail
  Boolean subdirect irreducibility, so `(hn : 2 ≤ n)` is required.
- Remarks `\label{rm:example}`(i)–(ii), (iv)–(v) (`main.tex:1015-1024`) inherit the erratum of
  Theorem `\label{n10}`(ii) (requiring $X(M)_1 = \emptyset$ in (i)–(ii)) and misstate the
  spectrum and closures of $M_1$ in (iv) and Chang's MV-algebra in (v).
- Example `\label{9.2}`(i) and Theorem `\label{9.4}` illustration (`main.tex:1098-1099, 1282`):
  at $n = 1$, $M_{2n-1} = M_1$ has $\sqrt{0} = 0$ and $X_1 = M_1$ a subalgebra, so `(hn : 2 ≤ n)`
  is required.
See `README.md#formalization-notes` and `ErrataCounterexamples.lean`.
-/

public section

open PseudoMVAlgebra UnitIntervalPseudoMV

universe u v

namespace Papers.arxiv_2306_06114

section Helpers

private def idPseudoMVEquiv {P : Type*} (inst₁ inst₂ : PseudoMVAlgebra P)
    (hadd : ∀ x y : P, @HAdd.hAdd P P P (@instHAdd P inst₁.toAddMonoid.toAdd) x y =
      @HAdd.hAdd P P P (@instHAdd P inst₂.toAddMonoid.toAdd) x y)
    (hL : ∀ x : P, @pNegL P inst₁ x = @pNegL P inst₂ x)
    (hR : ∀ x : P, @pNegR P inst₁ x = @pNegR P inst₂ x) : @PseudoMVEquiv P P inst₁ inst₂ :=
  @PseudoMVEquiv.mk P P inst₁ inst₂
    (@AddEquiv.mk P P inst₁.toAddMonoid.toAdd inst₂.toAddMonoid.toAdd (Equiv.refl P) hadd) hL hR

private theorem isSquareRoot_prod_mv {A B : Type*} [MVAlgebra A] [MVAlgebra B]
    {rA : A → A} {rB : B → B} (hrA : @IsSquareRoot A (MVAlgebra.toPseudoMVAlgebra A) rA)
    (hrB : @IsSquareRoot B (MVAlgebra.toPseudoMVAlgebra B) rB) :
    @IsSquareRoot (A × B) (MVAlgebra.toPseudoMVAlgebra (A × B)) (Prod.map rA rB) := by
  let instA := MVAlgebra.toPseudoMVAlgebra A; let instB := MVAlgebra.toPseudoMVAlgebra B
  let inst1 := @Prod.instPseudoMVAlgebraProd A B instA instB
  let inst2 := MVAlgebra.toPseudoMVAlgebra (A × B)
  let s₂ := @PseudoMVEquiv.conjSquareRoot (A × B) (A × B) inst1 inst2
    (idPseudoMVEquiv inst1 inst2 (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl))
    (@IsSquareRoot.toSquareRoot (A × B) inst1 (Prod.map rA rB)
      ((@Prod.isSquareRoot_prod_iff A B instA instB rA rB).mpr ⟨hrA, hrB⟩))
  exact (show @DFunLike.coe (@SquareRoot (A × B) inst2) (A × B) (fun _ ↦ A × B)
      (@SquareRoot.instFunLike (A × B) inst2) s₂ = Prod.map rA rB from funext fun _ ↦ rfl) ▸
    s₂.isSquareRoot

private def unitIntervalPMVToMVEquiv (G : Type*) [AddCommGroup G] [Lattice G]
    [IsOrderedAddMonoid G] (u : G) [Fact (0 ≤ u)] :
    @PseudoMVEquiv (UnitIntervalPseudoMV G u) (UnitIntervalPseudoMV G u)
      instPseudoMVAlgebraFact (MVAlgebra.toPseudoMVAlgebra (UnitIntervalPseudoMV G u)) :=
  idPseudoMVEquiv _ _
    (fun x y ↦ UnitIntervalPseudoMV.ext <| (val_add x y).trans (val_mvAdd x y).symm)
    (fun x ↦ UnitIntervalPseudoMV.ext <| by
      rw [val_pNegL, MVAlgebra.pNegL_toPseudoMVAlgebra, val_mvNeg])
    (fun x ↦ UnitIntervalPseudoMV.ext <| by
      rw [val_pNegR, MVAlgebra.pNegR_toPseudoMVAlgebra, val_mvNeg, sub_eq_add_neg, add_comm])

private lemma mvProd_add {M₁ M₂ : Type*} [MVAlgebra M₁] [MVAlgebra M₂] (x y : M₁ × M₂) :
    @HAdd.hAdd (M₁ × M₂) (M₁ × M₂) (M₁ × M₂)
      (@instHAdd _ (MVAlgebra.toPseudoMVAlgebra (M₁ × M₂)).toAddMonoid.toAdd) x y =
      (MVAlgebra.mvAdd x.1 y.1, MVAlgebra.mvAdd x.2 y.2) := rfl

private lemma mvProd_inf {M₁ M₂ : Type*} [MVAlgebra M₁] [MVAlgebra M₂] (x y : M₁ × M₂) :
    let inst1 := MVAlgebra.toPseudoMVAlgebra M₁; let inst2 := MVAlgebra.toPseudoMVAlgebra M₂
    @Min.min (M₁ × M₂) (MVAlgebra.toPseudoMVAlgebra (M₁ × M₂)).toMin x y =
      (@Min.min M₁ inst1.toMin x.1 y.1, @Min.min M₂ inst2.toMin x.2 y.2) := by
  intro inst1 inst2; let instP := MVAlgebra.toPseudoMVAlgebra (M₁ × M₂)
  exact Prod.ext (@map_inf _ _ _ instP.toMin inst1.toMin _ _ (MVHom.fst M₁ M₂).toPseudoMVHom x y)
    (@map_inf _ _ _ instP.toMin inst2.toMin _ _ (MVHom.snd M₁ M₂).toPseudoMVHom x y)

private lemma mvProd_le_iff {M₁ M₂ : Type*} [MVAlgebra M₁] [MVAlgebra M₂] (x y : M₁ × M₂) :
    let inst1 := MVAlgebra.toPseudoMVAlgebra M₁; let inst2 := MVAlgebra.toPseudoMVAlgebra M₂
    let instP := MVAlgebra.toPseudoMVAlgebra (M₁ × M₂)
    @LE.le (M₁ × M₂) instP.toLE x y ↔
      @LE.le M₁ inst1.toLE x.1 y.1 ∧ @LE.le M₂ inst2.toLE x.2 y.2 := by
  intro inst1 inst2 instP; exact ⟨fun h ↦ ⟨@PseudoMVHomClass.monotone _ _ _ instP inst1 _ _
        (MVHom.fst M₁ M₂).toPseudoMVHom x y h,
      @PseudoMVHomClass.monotone _ _ _ instP inst2 _ _ (MVHom.snd M₁ M₂).toPseudoMVHom x y h⟩,
    fun ⟨h1, h2⟩ ↦ (@le_iff_pNegL_add_eq_one (M₁ × M₂) instP x y).mpr (Prod.ext
      ((@le_iff_pNegL_add_eq_one M₁ inst1 x.1 y.1).mp h1)
      ((@le_iff_pNegL_add_eq_one M₂ inst2 x.2 y.2).mp h2))⟩

private lemma unitInterval_nontrivial {G : Type*} [AddCommGroup G] [Lattice G]
    [IsOrderedAddMonoid G] {u : G} [Fact (0 ≤ u)] (hu : 0 < u) :
    Nontrivial (UnitIntervalPseudoMV G u) :=
  ⟨⟨MVAlgebra.mvZero, MVAlgebra.mvOne, fun h ↦
    hu.ne ((val_mvZero (G := G) (u := u)).symm.trans ((congrArg val h).trans val_mvOne))⟩⟩

private lemma unitInterval_chain {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    {u : G} [Fact (0 ≤ u)] (hu : 0 < u) : IsPseudoMVChain (UnitIntervalPseudoMV G u) :=
  (isPseudoMVChain_iff_nontrivial_and_le_total (M := UnitIntervalPseudoMV G u)).mpr
    ⟨unitInterval_nontrivial hu, fun x y ↦ (le_total x.val y.val).imp le_def.mpr le_def.mpr⟩

private lemma ideal_eq_bot_of_ne_top_of_equiv {M N : Type*} [PseudoMVAlgebra M]
    [PseudoMVAlgebra N] (e : PseudoMVEquiv M N) (h : ∀ I : PseudoMVIdeal M, I ≠ ⊤ → I = ⊥) :
    ∀ I : PseudoMVIdeal N, I ≠ ⊤ → I = ⊥ := fun I hne ↦ by
  simpa [e.idealOrderIso_bot] using congrArg e.idealOrderIso (h (e.idealOrderIso.symm I)
    fun htop ↦ hne (by simpa [e.idealOrderIso_top] using congrArg e.idealOrderIso htop))

private lemma bot_isPrime_of_chain {M : Type*} [PseudoMVAlgebra M] (hchain : IsPseudoMVChain M) :
    (⊥ : PseudoMVIdeal M).IsPrime := (PseudoMVIdeal.isPrime_iff _).mpr
  ⟨fun h ↦ hchain.1 (PseudoMVIdeal.mem_bot.mp (h ▸ PseudoMVIdeal.mem_top 1)), fun x y hxy ↦
    (hchain.2 x y).elim (fun h ↦ Or.inl (inf_eq_left.mpr h ▸ hxy))
      (fun h ↦ Or.inr (inf_eq_right.mpr h ▸ hxy))⟩

private lemma spectrum_of_chain_of_not_isBoolean {M : Type*} [PseudoMVAlgebra M]
    (hchain : IsPseudoMVChain M) (hsimple : ∀ I : PseudoMVIdeal M, I ≠ ⊤ → I = ⊥)
    (hnbool : ¬ IsBooleanPseudoMV M) : primeNormalIdeals M = {⊥} ∧
      booleanPrimeNormalIdeals M = ∅ ∧ nonBooleanPrimeNormalIdeals M = {⊥} ∧
      nonBooleanPrimeNormalInf M = ⊥ := by
  have hnb : ¬ IsBooleanIdeal (⊥ : PseudoMVIdeal M) := fun ⟨_, h⟩ ↦ hnbool <|
    (isBooleanPseudoMV_iff_forall_inf_pNegL M).mpr fun x ↦ PseudoMVIdeal.mem_bot.mp (h x)
  have hX2 : nonBooleanPrimeNormalIdeals M = {⊥} := Set.ext fun P ↦ by
    simp only [mem_nonBooleanPrimeNormalIdeals, Set.mem_singleton_iff]
    exact ⟨fun ⟨h, _⟩ ↦ hsimple P h.ne_top,
      (· ▸ ⟨bot_isPrime_of_chain hchain, PseudoMVIdeal.isNormal_bot, hnb⟩)⟩
  exact ⟨Set.ext fun P ↦ by
      simp only [mem_primeNormalIdeals, Set.mem_singleton_iff]
      exact ⟨fun ⟨h, _⟩ ↦ hsimple P h.ne_top,
        (· ▸ ⟨bot_isPrime_of_chain hchain, PseudoMVIdeal.isNormal_bot⟩)⟩,
    Set.eq_empty_iff_forall_notMem.mpr fun P hP ↦
      let ⟨h, hb⟩ := mem_booleanPrimeNormalIdeals.mp hP; hnb (hsimple P h.ne_top ▸ hb),
    hX2, by rw [nonBooleanPrimeNormalInf_def, hX2, sInf_singleton]⟩

private lemma unitIntervalInt_ideal_eq_bot_of_ne_top (n : ℕ) :
    let _ : Fact ((0 : ℤ) ≤ n) := ⟨Int.natCast_nonneg n⟩
    ∀ I : PseudoMVIdeal (UnitIntervalPseudoMV ℤ (n : ℤ)), I ≠ ⊤ → I = ⊥ := by
  intro _ I hne; refine eq_bot_iff.mpr fun x hx ↦ PseudoMVIdeal.mem_bot.mpr <| by
    by_contra hx0; have hx1 : (1 : ℤ) ≤ x.val := by
      have := x.val_nonneg; have hne0 : x.val ≠ 0 := fun h ↦ hx0 (UnitIntervalPseudoMV.ext h); omega
    exact hne ((PseudoMVIdeal.eq_top_iff_one_mem I).mpr ((UnitIntervalPseudoMV.ext <| by
      rw [val_nsmul, val_one, inf_eq_right, nsmul_eq_mul]; nlinarith : n • x = 1) ▸
      I.nsmul_mem hx n))

private lemma unitIntervalReal_ideal_eq_bot_of_ne_top :
    ∀ I : PseudoMVIdeal (UnitIntervalPseudoMV ℝ (1 : ℝ)), I ≠ ⊤ → I = ⊥ := fun I hne ↦
  eq_bot_iff.mpr fun x hx ↦ PseudoMVIdeal.mem_bot.mpr <| by
    by_contra hx0; obtain ⟨k, hk⟩ := Archimedean.arch (1 : ℝ)
      (lt_of_le_of_ne x.val_nonneg fun h ↦ hx0 (UnitIntervalPseudoMV.ext h.symm))
    exact hne ((PseudoMVIdeal.eq_top_iff_one_mem I).mpr ((UnitIntervalPseudoMV.ext
      (by rw [val_nsmul, val_one, inf_eq_right]; exact hk) : k • x = 1) ▸ I.nsmul_mem hx k))

end Helpers

section Example691

/-- Example `\label{example}`(i) (`main.tex:691-693`), single factor: for `n ≥ 2`,
`UnitIntervalPseudoMV ℤ (n : ℤ)` is Boolean subdirectly irreducible. -/
theorem isBooleanSubdirectlyIrreducible_unitInterval_int (n : ℕ) (hn : 2 ≤ n) :
    let _ : Fact ((0 : ℤ) ≤ n) := ⟨Int.natCast_nonneg n⟩
    IsBooleanSubdirectlyIrreducible (UnitIntervalPseudoMV ℤ (n : ℤ)) := by
  intro _; exact IsPseudoMVChain.isBooleanSubdirectlyIrreducible_of_exists_ne
    (unitInterval_chain (by omega)) (x₀ := (⟨1, by omega, by omega⟩ : UnitIntervalPseudoMV ℤ n))
    (fun h ↦ by have hv := congrArg val h; rw [val_zero] at hv; dsimp at hv; omega)
    (fun h ↦ by have hv := congrArg val h; rw [val_one] at hv; dsimp at hv; omega)

/-- Example `\label{example}`(i) (`main.tex:691-693`), single factor: for `n ≥ 2`,
`UnitIntervalPseudoMV ℤ (n : ℤ)` admits no square root. -/
theorem not_hasSquareRoot_unitInterval_int (n : ℕ) (hn : 2 ≤ n) :
    let _ : Fact ((0 : ℤ) ≤ n) := ⟨Int.natCast_nonneg n⟩
    ¬ HasSquareRoot (UnitIntervalPseudoMV ℤ (n : ℤ)) := by
  intro _ hsq; obtain ⟨r, hr⟩ := (isBooleanSubdirectlyIrreducible_iff_hasStrictSquareRoot hsq).mp
    (isBooleanSubdirectlyIrreducible_unitInterval_int n hn)
  have h0 := two_nsmul_val_apply_zero_of_isStrictSquareRoot hr
  have h1 := two_nsmul_val_apply_of_isStrictSquareRoot hr ⟨1, by omega, by omega⟩
  simp only [nsmul_eq_mul] at h0 h1; omega

/-- Example `\label{example}`(i) (`main.tex:691-693`), product: for `n ≥ 2` and any index type
`S`, the direct power `∀ _ : S, UnitIntervalPseudoMV ℤ (n : ℤ)` is Boolean subdirectly
irreducible. -/
theorem isBooleanSubdirectlyIrreducible_pi_unitInterval_int {S : Type u} (n : ℕ) (hn : 2 ≤ n) :
    let _ : Fact ((0 : ℤ) ≤ n) := ⟨Int.natCast_nonneg n⟩
    IsBooleanSubdirectlyIrreducible (∀ _ : S, UnitIntervalPseudoMV ℤ (n : ℤ)) := by
  intro _; exact IsBooleanSubdirectlyIrreducible.pi fun _ ↦
    isBooleanSubdirectlyIrreducible_unitInterval_int n hn

/-- Example `\label{example}`(i) (`main.tex:691-693`), product: for `n ≥ 2` and `[Nonempty S]`,
the direct power `∀ _ : S, UnitIntervalPseudoMV ℤ (n : ℤ)` admits no square root. -/
theorem not_hasSquareRoot_pi_unitInterval_int {S : Type u} [Nonempty S] (n : ℕ) (hn : 2 ≤ n) :
    let _ : Fact ((0 : ℤ) ≤ n) := ⟨Int.natCast_nonneg n⟩
    ¬ HasSquareRoot (∀ _ : S, UnitIntervalPseudoMV ℤ (n : ℤ)) := by
  intro _ hsq; obtain ⟨i₀⟩ := ‹Nonempty S›; exact not_hasSquareRoot_unitInterval_int n hn
    (hsq.of_surjective (f := PseudoMVHom.proj _ i₀) (Function.surjective_eval i₀))

/-- Example `\label{example}`(ii) (`main.tex:694-695`): every linearly ordered pseudo MV-algebra
with more than two elements is Boolean subdirectly irreducible. -/
theorem isBooleanSubdirectlyIrreducible_of_chain_exists_ne {M : Type u} [PseudoMVAlgebra M]
    (hchain : IsPseudoMVChain M) (hx : ∃ x₀ : M, x₀ ≠ 0 ∧ x₀ ≠ 1) :
    IsBooleanSubdirectlyIrreducible M :=
  let ⟨_, h, k⟩ := hx; IsPseudoMVChain.isBooleanSubdirectlyIrreducible_of_exists_ne hchain h k

/-- Example `\label{example}`(ii) (`main.tex:694-695`): every direct product of linearly ordered
pseudo MV-algebras with more than two elements is Boolean subdirectly irreducible. -/
theorem isBooleanSubdirectlyIrreducible_pi_chain_exists_ne {ι : Type v} {F : ι → Type u}
    [∀ i, PseudoMVAlgebra (F i)] (hchain : ∀ i, IsPseudoMVChain (F i))
    (hx : ∀ i, ∃ x₀ : F i, x₀ ≠ 0 ∧ x₀ ≠ 1) : IsBooleanSubdirectlyIrreducible (∀ i, F i) :=
  IsBooleanSubdirectlyIrreducible.pi fun i ↦
    isBooleanSubdirectlyIrreducible_of_chain_exists_ne (hchain i) (hx i)

end Example691

section RemarkExample

/-- Remark `\label{rm:example}`(i) (repaired, `main.tex:1016-1017`): any at-least-three-element
pseudo MV-chain is Boolean subdirectly irreducible and satisfies `nonBooleanPrimeNormalInf M = ⊥`.
-/
theorem nonBooleanPrimeNormalInf_eq_bot_of_chain_exists_ne {M : Type u} [PseudoMVAlgebra M]
    (hchain : IsPseudoMVChain M) (hx : ∃ x₀ : M, x₀ ≠ 0 ∧ x₀ ≠ 1) :
    IsBooleanSubdirectlyIrreducible M ∧ nonBooleanPrimeNormalInf M = ⊥ :=
  have hbsi := isBooleanSubdirectlyIrreducible_of_chain_exists_ne hchain hx
  ⟨hbsi, (isBooleanSubdirectlyIrreducible_iff_nonBooleanPrimeNormalInf_eq_bot
    hchain.isRepresentablePseudoMV).mp hbsi⟩

/-- Remark `\label{rm:example}`(i) (repaired, `main.tex:1016-1017`): for an at-least-three-element
MV-chain `M` with `booleanPrimeNormalIdeals M = ∅`, `mvStrictSquareRootClosure M` is a square root
closure of `M`. -/
theorem squareRootClosure_of_mvChain_of_booleanPrimeNormalIdeals_eq_empty {M : Type u} [MVAlgebra M]
    (hchain : MVAlgebra.IsMVChain M)
    (hx : ∃ x₀ : M, x₀ ≠ MVAlgebra.mvZero ∧ x₀ ≠ MVAlgebra.mvOne)
    (hEmpty : @booleanPrimeNormalIdeals M (MVAlgebra.toPseudoMVAlgebra M) = ∅) :
    let _ : PseudoMVAlgebra M := MVAlgebra.toPseudoMVAlgebra M
    IsBooleanSubdirectlyIrreducible M ∧ nonBooleanPrimeNormalInf M = ⊥ ∧
      IsSquareRootClosure (mvStrictSquareRootClosureRoot M) (mvStrictSquareRootClosureMVHom M) := by
  intro _; obtain ⟨hbsi, hI2⟩ := nonBooleanPrimeNormalInf_eq_bot_of_chain_exists_ne
    ((MVAlgebra.isPseudoMVChain_toPseudoMVAlgebra_iff M).mpr hchain) hx
  exact ⟨hbsi, hI2, isSquareRootClosure_of_booleanPrimeNormalIdeals_eq_empty hEmpty⟩

/-- Remark `\label{rm:example}`(ii) (repaired, `main.tex:1018-1019`): any direct product of
at-least-three-element pseudo MV-chains is Boolean subdirectly irreducible and satisfies
`nonBooleanPrimeNormalInf (∀ i, F i) = ⊥`. -/
theorem nonBooleanPrimeNormalInf_pi_eq_bot_of_chain_exists_ne {ι : Type v} {F : ι → Type u}
    [∀ i, PseudoMVAlgebra (F i)] (hchain : ∀ i, IsPseudoMVChain (F i))
    (hx : ∀ i, ∃ x₀ : F i, x₀ ≠ 0 ∧ x₀ ≠ 1) :
    IsBooleanSubdirectlyIrreducible (∀ i, F i) ∧ nonBooleanPrimeNormalInf (∀ i, F i) = ⊥ :=
  have hbsi := isBooleanSubdirectlyIrreducible_pi_chain_exists_ne hchain hx
  ⟨hbsi, (isBooleanSubdirectlyIrreducible_iff_nonBooleanPrimeNormalInf_eq_bot
    (IsRepresentablePseudoMV.pi fun i ↦ (hchain i).isRepresentablePseudoMV)).mp hbsi⟩

/-- Remark `\label{rm:example}`(ii) (repaired, `main.tex:1018-1019`): for any direct product
`∀ i, F i` of at-least-three-element MV-chains satisfying `booleanPrimeNormalIdeals = ∅`,
`mvStrictSquareRootClosure (∀ i, F i)` is a square root closure. -/
theorem squareRootClosure_pi_mvChain_of_booleanPrimeNormalIdeals_eq_empty {ι : Type v}
    {F : ι → Type u} [∀ i, MVAlgebra (F i)] (hchain : ∀ i, MVAlgebra.IsMVChain (F i))
    (hx : ∀ i, ∃ x₀ : F i, x₀ ≠ MVAlgebra.mvZero ∧ x₀ ≠ MVAlgebra.mvOne)
    (hEmpty : @booleanPrimeNormalIdeals (∀ i, F i) (MVAlgebra.toPseudoMVAlgebra _) = ∅) :
    let _ : PseudoMVAlgebra (∀ i, F i) := MVAlgebra.toPseudoMVAlgebra _
    IsBooleanSubdirectlyIrreducible (∀ i, F i) ∧ nonBooleanPrimeNormalInf (∀ i, F i) = ⊥ ∧
      IsSquareRootClosure (mvStrictSquareRootClosureRoot (∀ i, F i))
        (mvStrictSquareRootClosureMVHom (∀ i, F i)) := by
  let instMV := @MVAlgebra.toPseudoMVAlgebra (∀ i, F i) MVAlgebra.instMVAlgebraPi
  have hbsi := (@IsBooleanSubdirectlyIrreducible.iff_of_equiv _
      (@Pi.instPseudoMVAlgebraPi ι F fun i ↦ MVAlgebra.toPseudoMVAlgebra (F i)) _ instMV
      (idPseudoMVEquiv _ _ (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl))).mp <|
    @isBooleanSubdirectlyIrreducible_pi_chain_exists_ne ι F
      (fun i ↦ MVAlgebra.toPseudoMVAlgebra (F i))
      (fun i ↦ (MVAlgebra.isPseudoMVChain_toPseudoMVAlgebra_iff (F i)).mpr (hchain i)) hx
  exact ⟨hbsi, (@isBooleanSubdirectlyIrreducible_iff_nonBooleanPrimeNormalInf_eq_bot _ instMV
      (@MVAlgebra.isRepresentablePseudoMV _ MVAlgebra.instMVAlgebraPi)).mp hbsi,
    isSquareRootClosure_of_booleanPrimeNormalIdeals_eq_empty hEmpty⟩

private lemma unitInterval_not_isBoolean_spectrum (G : Type) [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] (u : G) [Fact (0 ≤ u)] (hu : 0 < u)
    (hsimple : ∀ I : @PseudoMVIdeal (UnitIntervalPseudoMV G u) instPseudoMVAlgebraFact,
      I ≠ ⊤ → I = ⊥)
    (hnbool : ¬ @IsBooleanPseudoMV (UnitIntervalPseudoMV G u) instPseudoMVAlgebraFact) :
    let M := UnitIntervalPseudoMV G u; let _ : PseudoMVAlgebra M := MVAlgebra.toPseudoMVAlgebra M
    primeNormalIdeals M = {⊥} ∧ booleanPrimeNormalIdeals M = ∅ ∧ booleanPrimeNormalInf M = ⊤ ∧
      nonBooleanPrimeNormalIdeals M = {⊥} ∧ nonBooleanPrimeNormalInf M = ⊥ ∧
      IsBoolNonBoolSplitElement (0 : M) ∧ IsSquareRootClosure
        (mvStrictSquareRootClosureRoot M) (mvStrictSquareRootClosureMVHom M) := by
  intro M instMV; let instF := instPseudoMVAlgebraFact (G := G) (u := u)
  let e := unitIntervalPMVToMVEquiv G u
  obtain ⟨hP, hX1, hX2, hI2⟩ := @spectrum_of_chain_of_not_isBoolean M instMV
    ((@PseudoMVEquiv.isPseudoMVChain_iff M M instF instMV e).mp (unitInterval_chain hu))
    (@ideal_eq_bot_of_ne_top_of_equiv M M instF instMV e hsimple)
    (fun h ↦ hnbool ((@IsBooleanPseudoMV.iff_of_equiv M M instF instMV e).mpr h))
  have hI1 : @booleanPrimeNormalInf M instMV = ⊤ := by
    rw [@booleanPrimeNormalInf_def M instMV, hX1, sInf_empty]
  refine ⟨hP, hX1, hI1, hX2, hI2, (@isBoolNonBoolSplitElement_iff M _ (0 : M)).mpr ⟨?_,
      @PseudoMVIdeal.quotientMk_zero M instMV _ _⟩,
    isSquareRootClosure_of_booleanPrimeNormalIdeals_eq_empty hX1⟩
  rw [@PseudoMVIdeal.quotientMk_zero M instMV _ _, ← @PseudoMVIdeal.quotientMk_one M instMV _ _,
    eq_comm, @PseudoMVIdeal.quotientMk_eq_zero_iff M instMV _ _, hI1]
  exact @PseudoMVIdeal.mem_top M instMV 1

/-- Remark `\label{rm:example}`(iii) (`main.tex:1020`): on `M_n = UnitIntervalPseudoMV ℤ (n : ℤ)`
with `n ≥ 2`, `X(M_n) = {⊥}`, `X(M_n)₁ = ∅`, `I₁ = ⊤`, `X(M_n)₂ = {⊥}`, `I₂ = ⊥`, `0` satisfies
`\eqref{nn12}`, and `mvStrictSquareRootClosure M_n` is a square root closure of `M_n`. -/
theorem unitIntervalInt_two_le_spectrum_and_closure (n : ℕ) (hn : 2 ≤ n) :
    let _ : Fact ((0 : ℤ) ≤ n) := ⟨Int.natCast_nonneg n⟩
    let M := UnitIntervalPseudoMV ℤ (n : ℤ)
    let _ : PseudoMVAlgebra M := MVAlgebra.toPseudoMVAlgebra M
    primeNormalIdeals M = {⊥} ∧ booleanPrimeNormalIdeals M = ∅ ∧ booleanPrimeNormalInf M = ⊤ ∧
      nonBooleanPrimeNormalIdeals M = {⊥} ∧ nonBooleanPrimeNormalInf M = ⊥ ∧
      IsBoolNonBoolSplitElement (0 : M) ∧
      IsSquareRootClosure (mvStrictSquareRootClosureRoot M) (mvStrictSquareRootClosureMVHom M) := by
  intro _; exact unitInterval_not_isBoolean_spectrum ℤ (n : ℤ) (by omega)
    (unitIntervalInt_ideal_eq_bot_of_ne_top n) fun hb ↦ by
      have hv := congrArg val ((isBooleanElement_iff
        (⟨1, by omega, by omega⟩ : UnitIntervalPseudoMV ℤ n)).mp (hb ⟨1, by omega, by omega⟩))
      rw [val_add] at hv; change min (1 + 1 : ℤ) (n : ℤ) = 1 at hv; omega

/-- Remark `\label{rm:example}`(iii) (`main.tex:1020-1021`): on `UnitIntervalPseudoMV ℝ (1 : ℝ)`,
`X(M) = {⊥}`, `X(M)₁ = ∅`, `I₁ = ⊤`, `X(M)₂ = {⊥}`, `I₂ = ⊥`, `0` satisfies `\eqref{nn12}`, and
`mvStrictSquareRootClosure M` is a square root closure of `M`. -/
theorem unitIntervalReal_spectrum_and_closure :
    let M := UnitIntervalPseudoMV ℝ (1 : ℝ)
    let _ : PseudoMVAlgebra M := MVAlgebra.toPseudoMVAlgebra M
    primeNormalIdeals M = {⊥} ∧ booleanPrimeNormalIdeals M = ∅ ∧ booleanPrimeNormalInf M = ⊤ ∧
      nonBooleanPrimeNormalIdeals M = {⊥} ∧ nonBooleanPrimeNormalInf M = ⊥ ∧
      IsBoolNonBoolSplitElement (0 : M) ∧
      IsSquareRootClosure (mvStrictSquareRootClosureRoot M) (mvStrictSquareRootClosureMVHom M) := by
  exact unitInterval_not_isBoolean_spectrum ℝ (1 : ℝ) zero_lt_one
    unitIntervalReal_ideal_eq_bot_of_ne_top fun hb ↦ by
      have hv := congrArg val ((isBooleanElement_iff (⟨1 / 2, by norm_num, by norm_num⟩ :
        UnitIntervalPseudoMV ℝ 1)).mp (hb ⟨1 / 2, by norm_num, by norm_num⟩))
      rw [val_add] at hv; change min ((1 / 2 : ℝ) + 1 / 2) 1 = 1 / 2 at hv; norm_num at hv

/-- Remark `\label{rm:example}`(iv) (`main.tex:1022`): on the two-element Boolean MV-algebra
`M₁ = UnitIntervalPseudoMV ℤ (1 : ℤ)`, `X(M₁) = {⊥}`, `X(M₁)₁ = {⊥}`, `X(M₁)₂ = ∅`, `I₁ = ⊥`,
`I₂ = ⊤`, `1` satisfies `\eqref{nn12}`, and `(M₁, id, MVHom.id M₁)` is a square root closure. -/
theorem unitIntervalInt_one_spectrum_and_closure :
    let M₁ := UnitIntervalPseudoMV ℤ (1 : ℤ)
    let _ : PseudoMVAlgebra M₁ := MVAlgebra.toPseudoMVAlgebra M₁
    primeNormalIdeals M₁ = {⊥} ∧ booleanPrimeNormalIdeals M₁ = {⊥} ∧
      nonBooleanPrimeNormalIdeals M₁ = ∅ ∧ booleanPrimeNormalInf M₁ = ⊥ ∧
      nonBooleanPrimeNormalInf M₁ = ⊤ ∧ IsBoolNonBoolSplitElement (1 : M₁) ∧
      IsSquareRootClosure (id : M₁ → M₁) (MVHom.id M₁) := by
  intro M₁ instMV; let instF := instPseudoMVAlgebraFact (G := ℤ) (u := (1 : ℤ))
  let e := unitIntervalPMVToMVEquiv ℤ (1 : ℤ)
  have hsimple := @ideal_eq_bot_of_ne_top_of_equiv M₁ M₁ instF instMV e
    (unitIntervalInt_ideal_eq_bot_of_ne_top 1)
  have hbm : @PseudoMVIdeal.IsPrime M₁ instMV ⊥ ∧ @IsBooleanIdeal M₁ instMV ⊥ :=
    ⟨@bot_isPrime_of_chain M₁ instMV ((@PseudoMVEquiv.isPseudoMVChain_iff M₁ M₁ instF instMV
        e).mp (unitInterval_chain (by decide))), @PseudoMVIdeal.isNormal_bot M₁ instMV,
      fun x ↦ (@PseudoMVIdeal.mem_bot M₁ instMV _).mpr ((@isBooleanElement_iff_inf_pNegL_eq_zero
        M₁ instMV x).mp ((@IsBooleanPseudoMV.iff_of_equiv M₁ M₁ instF instMV e).mp
          (fun y ↦ (isBooleanElement_iff y).mpr (UnitIntervalPseudoMV.ext <| by
            rw [val_add]; have := y.val_nonneg; have := y.val_le_unit; omega)) x))⟩
  have hX1 : @booleanPrimeNormalIdeals M₁ instMV = {⊥} := Set.ext fun P ↦ by
    simp only [@mem_booleanPrimeNormalIdeals M₁ instMV, Set.mem_singleton_iff]
    exact ⟨fun ⟨hp, _⟩ ↦ hsimple P (@PseudoMVIdeal.IsPrime.ne_top M₁ instMV P hp), (· ▸ hbm)⟩
  have hX2 : @nonBooleanPrimeNormalIdeals M₁ instMV = ∅ := Set.ext fun P ↦ by
    simp only [@mem_nonBooleanPrimeNormalIdeals M₁ instMV, Set.mem_empty_iff_false, iff_false]
    exact fun ⟨hp, _, nb⟩ ↦ nb (hsimple P (@PseudoMVIdeal.IsPrime.ne_top M₁ instMV P hp) ▸ hbm.2)
  have hI1 : @booleanPrimeNormalInf M₁ instMV = ⊥ := by
    rw [booleanPrimeNormalInf_def, hX1, sInf_singleton]
  have hI2 : @nonBooleanPrimeNormalInf M₁ instMV = ⊤ := by
    rw [nonBooleanPrimeNormalInf_def, hX2, sInf_empty]
  exact ⟨Set.ext fun P ↦ by
      simp only [@mem_primeNormalIdeals M₁ instMV, Set.mem_singleton_iff]
      exact ⟨fun ⟨hp, _⟩ ↦ hsimple P (@PseudoMVIdeal.IsPrime.ne_top M₁ instMV P hp),
        (· ▸ ⟨hbm.1, hbm.2.1⟩)⟩,
    hX1, hX2, hI1, hI2, (@isBoolNonBoolSplitElement_iff M₁ _ (1 : M₁)).mpr
      ⟨@PseudoMVIdeal.quotientMk_one M₁ instMV _ _,
        (@PseudoMVIdeal.quotientMk_eq_zero_iff M₁ instMV _ _).mpr
          (hI2.symm ▸ @PseudoMVIdeal.mem_top M₁ instMV 1)⟩,
    isSquareRootClosure_of_booleanPrimeNormalInf_eq_bot hI1⟩

private def changFstHom :
    @PseudoMVHom (UnitIntervalPseudoMV (LexLatticeProd ℤ ℤ) ⟨1, 0⟩) (UnitIntervalPseudoMV ℤ (1 : ℤ))
      (@MVAlgebra.toPseudoMVAlgebra _
        (@UnitIntervalPseudoMV.instMVAlgebra (LexLatticeProd ℤ ℤ) _ _
          { add_le_add_left := fun _ _ h c ↦ add_le_add_left h c } ⟨1, 0⟩ _))
      (instPseudoMVAlgebraFact (G := ℤ) (u := (1 : ℤ))) :=
  let _ : IsOrderedAddMonoid (LexLatticeProd ℤ ℤ) :=
    { add_le_add_left := fun _ _ h c ↦ add_le_add_left h c }
  let M := UnitIntervalPseudoMV (LexLatticeProd ℤ ℤ) ⟨1, 0⟩
  let instF := instPseudoMVAlgebraFact (G := LexLatticeProd ℤ ℤ) (u := ⟨1, 0⟩)
  let instM := MVAlgebra.toPseudoMVAlgebra M
  @PseudoMVHom.comp M M instM instF (UnitIntervalPseudoMV ℤ 1) _
    (lexFstHom (H := ℤ) (G := ℤ) (u := (1 : ℤ))) (@PseudoMVEquiv.toPseudoMVHom M M instM instF
      (@PseudoMVEquiv.symm M M instF instM (unitIntervalPMVToMVEquiv (LexLatticeProd ℤ ℤ) ⟨1, 0⟩)))

/-- The unique maximal (infinitesimal) prime normal ideal `{0} × ℤ⁺` of Chang's MV-algebra
`UnitIntervalPseudoMV (LexLatticeProd ℤ ℤ) ⟨1, 0⟩`, defined as the transferred kernel of
`UnitIntervalPseudoMV.lexFstHom`. -/
def changMV_infinitesimalIdeal :
    @PseudoMVIdeal (UnitIntervalPseudoMV (LexLatticeProd ℤ ℤ) ⟨1, 0⟩)
      (@MVAlgebra.toPseudoMVAlgebra _
        (@UnitIntervalPseudoMV.instMVAlgebra (LexLatticeProd ℤ ℤ) _ _
          { add_le_add_left := fun _ _ h c ↦ add_le_add_left h c } ⟨1, 0⟩ _)) :=
  @PseudoMVHom.ker _ _ (@MVAlgebra.toPseudoMVAlgebra _
    (@UnitIntervalPseudoMV.instMVAlgebra (LexLatticeProd ℤ ℤ) _ _
      { add_le_add_left := fun _ _ h c ↦ add_le_add_left h c } ⟨1, 0⟩ _))
    (instPseudoMVAlgebraFact (G := ℤ) (u := (1 : ℤ))) changFstHom

/-- Membership characterization for `changMV_infinitesimalIdeal`: `x ∈ K ↔ x.val.fst = 0`. -/
@[simp]
theorem mem_changMV_infinitesimalIdeal (x : UnitIntervalPseudoMV (LexLatticeProd ℤ ℤ) ⟨1, 0⟩) :
    @Membership.mem (UnitIntervalPseudoMV (LexLatticeProd ℤ ℤ) ⟨1, 0⟩)
      (@PseudoMVIdeal (UnitIntervalPseudoMV (LexLatticeProd ℤ ℤ) ⟨1, 0⟩)
        (@MVAlgebra.toPseudoMVAlgebra _
          (@UnitIntervalPseudoMV.instMVAlgebra (LexLatticeProd ℤ ℤ) _ _
            { add_le_add_left := fun _ _ h c ↦ add_le_add_left h c } ⟨1, 0⟩ _)))
      (@SetLike.instMembership _ _ (@PseudoMVIdeal.instSetLike _
        (@MVAlgebra.toPseudoMVAlgebra _
          (@UnitIntervalPseudoMV.instMVAlgebra (LexLatticeProd ℤ ℤ) _ _
            { add_le_add_left := fun _ _ h c ↦ add_le_add_left h c } ⟨1, 0⟩ _))))
      changMV_infinitesimalIdeal x ↔ x.val.fst = 0 := by
  let _ : IsOrderedAddMonoid (LexLatticeProd ℤ ℤ) :=
    { add_le_add_left := fun _ _ h c ↦ add_le_add_left h c }
  let M := UnitIntervalPseudoMV (LexLatticeProd ℤ ℤ) ⟨1, 0⟩
  let instM := MVAlgebra.toPseudoMVAlgebra M; let instZ := instPseudoMVAlgebraFact (G := ℤ) (u := 1)
  change x ∈ @PseudoMVHom.ker M (UnitIntervalPseudoMV ℤ (1 : ℤ)) instM instZ changFstHom ↔ _
  rw [@PseudoMVHom.mem_ker M (UnitIntervalPseudoMV ℤ (1 : ℤ)) instM instZ changFstHom]
  have hx : (changFstHom x).val = x.val.fst := val_lexFstHom_apply x
  exact ⟨fun h ↦ by have hv := congrArg val h; rwa [hx, val_zero] at hv,
    fun h ↦ UnitIntervalPseudoMV.ext (hx.trans (h.trans val_zero.symm))⟩

/-- Carrier set definition of `changMV_infinitesimalIdeal`. -/
lemma changMV_infinitesimalIdeal_def :
    let _ : IsOrderedAddMonoid (LexLatticeProd ℤ ℤ) :=
      { add_le_add_left := fun _ _ h c ↦ add_le_add_left h c }
    let M := UnitIntervalPseudoMV (LexLatticeProd ℤ ℤ) ⟨1, 0⟩
    (@SetLike.coe (@PseudoMVIdeal M (MVAlgebra.toPseudoMVAlgebra M)) M _
      changMV_infinitesimalIdeal) = {x : M | x.val.fst = 0} := by
  intro _ M; ext x; exact mem_changMV_infinitesimalIdeal x

private lemma lexLatticeProd_nonneg_snd {p : LexLatticeProd ℤ ℤ}
    (hp : let _ : IsOrderedAddMonoid (LexLatticeProd ℤ ℤ) :=
        { add_le_add_left := fun _ _ h c ↦ add_le_add_left h c }
      0 ≤ p) (hf : p.fst = 0) : 0 ≤ p.snd :=
  (LexLatticeProd.le_iff.mp hp).elim (fun h ↦ absurd hf h.ne') And.right

private lemma changMV_ideal_eq_bot_or_infinitesimal :
    let _ : IsOrderedAddMonoid (LexLatticeProd ℤ ℤ) :=
      { add_le_add_left := fun _ _ h c ↦ add_le_add_left h c }
    let M := UnitIntervalPseudoMV (LexLatticeProd ℤ ℤ) ⟨1, 0⟩
    ∀ I : @PseudoMVIdeal M (MVAlgebra.toPseudoMVAlgebra M),
      I ≠ ⊤ → I = ⊥ ∨ I = changMV_infinitesimalIdeal := by
  intro _ M I hne; let instF := instPseudoMVAlgebraFact (G := LexLatticeProd ℤ ℤ) (u := ⟨1, 0⟩)
  let instM := MVAlgebra.toPseudoMVAlgebra M
  let e := unitIntervalPMVToMVEquiv (LexLatticeProd ℤ ℤ) ⟨1, 0⟩
  let φ := @PseudoMVEquiv.idealOrderIso M M instF instM e
  let I₀ : @PseudoMVIdeal M instF := φ.symm I
  have hI_eq : φ I₀ = I := φ.apply_symm_apply I
  have hI₀_ne : I₀ ≠ ⊤ := fun h ↦ hne <| by
    rw [← hI_eq, h, @PseudoMVEquiv.idealOrderIso_top M M instF instM e]
  have hI₀_le : ∀ x : M, x ∈ I₀ → x.val.fst = 0 := fun x hx ↦ by
    have h0f : 0 ≤ x.val.fst := val_lexFstHom_apply x ▸ (changFstHom x).val_nonneg
    have h1f : x.val.fst ≤ 1 := val_lexFstHom_apply x ▸ (changFstHom x).val_le_unit
    by_contra hx0
    have h2 : @HAdd.hAdd M M M (@instHAdd M instF.toAddMonoid.toAdd) x x =
        @One.one M instF.toOne := UnitIntervalPseudoMV.ext <| by
      change (x.val + x.val) ⊓ ⟨1, 0⟩ = (⟨1, 0⟩ : LexLatticeProd ℤ ℤ); rw [inf_eq_right]
      exact LexLatticeProd.le_iff.mpr (Or.inl (by
        rw [LexLatticeProd.add_fst, show x.val.fst = 1 by omega]; decide))
    have hm := I₀.add_mem' hx hx; rw [h2] at hm
    exact hI₀_ne ((@PseudoMVIdeal.eq_top_iff_one_mem M instF I₀).mpr hm)
  by_cases hbot : I₀ = ⊥
  · exact Or.inl (by rw [← hI_eq, hbot, @PseudoMVEquiv.idealOrderIso_bot M M instF instM e])
  · obtain ⟨x₀, hx₀, hx₀0⟩ : ∃ x₀ : M, x₀ ∈ I₀ ∧ @Ne M x₀ (@Zero.zero M instF.toZero) := by
      by_contra hno; push Not at hno
      exact hbot (eq_bot_iff.mpr fun x hx ↦ (@PseudoMVIdeal.mem_bot M instF x).mpr (hno x hx))
    have hx₀f : x₀.val.fst = 0 := hI₀_le x₀ hx₀
    have hx₀s : 1 ≤ x₀.val.snd := by
      have := lexLatticeProd_nonneg_snd x₀.val_nonneg hx₀f
      have : x₀.val.snd ≠ 0 :=
        fun hs ↦ hx₀0 (UnitIntervalPseudoMV.ext (LexLatticeProd.ext hx₀f hs)); omega
    refine Or.inr (le_antisymm (fun y hy ↦ (mem_changMV_infinitesimalIdeal y).mpr <| by
        rw [← hI_eq, @PseudoMVEquiv.mem_idealOrderIso M M instF instM e] at hy; exact hI₀_le y hy)
      fun y hy ↦ ?_)
    rw [mem_changMV_infinitesimalIdeal] at hy; rw [← hI_eq,
      @PseudoMVEquiv.mem_idealOrderIso M M instF instM e]
    refine @PseudoMVIdeal.mem_of_le M instF I₀ _ _ ?_ (_root_.nsmul_mem hx₀ y.val.snd.natAbs)
    change y.val ≤ (y.val.snd.natAbs • x₀).val; rw [val_nsmul]
    refine le_inf (LexLatticeProd.le_iff.mpr (Or.inr ⟨by
      rw [hy, LexLatticeProd.nsmul_fst, hx₀f, nsmul_zero], by
      rw [LexLatticeProd.nsmul_snd, nsmul_eq_mul]
      have := Int.natAbs_of_nonneg (lexLatticeProd_nonneg_snd y.val_nonneg hy); nlinarith⟩))
      y.val_le_unit

/-- Remark `\label{rm:example}`(v) (`main.tex:1024`, including the negative resolution of
`\eqref{nn12}` and square root closure): on Chang's MV-algebra
`UnitIntervalPseudoMV (LexLatticeProd ℤ ℤ) ⟨1, 0⟩`, `X(M) = {⊥, K}`, `X(M)₁ = {K}`,
`X(M)₂ = {⊥}`, `I₁ = K`, `I₂ = ⊥`, `\eqref{nn12}` fails, and no square root closure exists. -/
theorem changMV_spectrum_and_not_closure :
    let _ : IsOrderedAddMonoid (LexLatticeProd ℤ ℤ) :=
      { add_le_add_left := fun _ _ h c ↦ add_le_add_left h c }
    let M := UnitIntervalPseudoMV (LexLatticeProd ℤ ℤ) ⟨1, 0⟩
    let _ : PseudoMVAlgebra M := MVAlgebra.toPseudoMVAlgebra M
    primeNormalIdeals M = {⊥, changMV_infinitesimalIdeal} ∧
      booleanPrimeNormalIdeals M = {changMV_infinitesimalIdeal} ∧
      nonBooleanPrimeNormalIdeals M = {⊥} ∧ booleanPrimeNormalInf M = changMV_infinitesimalIdeal ∧
      nonBooleanPrimeNormalInf M = ⊥ ∧ ¬ HasBoolNonBoolSplit M ∧ ¬ HasSquareRootClosure M := by
  intro _ M instMV
  have hne : (@nonBooleanPrimeNormalIdeals M instMV).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr fun hE ↦ absurd (congrArg (fun x : M ↦ x.val.fst) <|
      (@PseudoMVIdeal.mem_bot M instMV 1).mp <| changMV_nonBooleanPrimeNormalInf_eq_bot ▸
        (show (@nonBooleanPrimeNormalInf M instMV) = ⊤ by
          rw [@nonBooleanPrimeNormalInf_def M instMV, hE, sInf_empty]) ▸
        @PseudoMVIdeal.mem_top M instMV 1) (by decide)
  obtain ⟨P₀, hP₀⟩ := hne; rw [@mem_nonBooleanPrimeNormalIdeals M instMV] at hP₀
  have hbot_nb : ¬ @IsBooleanIdeal M instMV ⊥ := fun hb ↦
    hP₀.2.2 ⟨hP₀.2.1, fun x ↦ (@PseudoMVIdeal.mem_bot M instMV _).mp (hb.2 x) ▸ P₀.zero_mem⟩
  obtain ⟨K₀, hK₀⟩ := changMV_booleanPrimeNormalIdeals_nonempty
  rw [@mem_booleanPrimeNormalIdeals M instMV] at hK₀
  have hK_mem := ((changMV_ideal_eq_bot_or_infinitesimal K₀
      (@PseudoMVIdeal.IsPrime.ne_top M instMV K₀ hK₀.1)).resolve_left
    fun h ↦ hbot_nb (h ▸ hK₀.2)) ▸ hK₀
  have hbot_mem := ((changMV_ideal_eq_bot_or_infinitesimal P₀
      (@PseudoMVIdeal.IsPrime.ne_top M instMV P₀ hP₀.1)).resolve_right
    fun h ↦ hP₀.2.2 (h ▸ hK_mem.2)) ▸ hP₀
  have hX1 : @booleanPrimeNormalIdeals M instMV = {changMV_infinitesimalIdeal} :=
    Set.ext fun P ↦ by
      simp only [@mem_booleanPrimeNormalIdeals M instMV, Set.mem_singleton_iff]
      exact ⟨fun ⟨hp, hb⟩ ↦ (changMV_ideal_eq_bot_or_infinitesimal P
          (@PseudoMVIdeal.IsPrime.ne_top M instMV P hp)).elim
        (fun h ↦ absurd (h ▸ hb) hbot_nb) id, (· ▸ hK_mem)⟩
  have hX2 : @nonBooleanPrimeNormalIdeals M instMV = {⊥} := Set.ext fun P ↦ by
    simp only [@mem_nonBooleanPrimeNormalIdeals M instMV, Set.mem_singleton_iff]
    exact ⟨fun ⟨hp, _, nb⟩ ↦ (changMV_ideal_eq_bot_or_infinitesimal P
        (@PseudoMVIdeal.IsPrime.ne_top M instMV P hp)).elim id (fun h ↦ absurd (h ▸ hK_mem.2) nb),
      (· ▸ hbot_mem)⟩
  exact ⟨Set.ext fun P ↦ by
      simp only [@mem_primeNormalIdeals M instMV, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun ⟨hp, _⟩ ↦ changMV_ideal_eq_bot_or_infinitesimal P
          (@PseudoMVIdeal.IsPrime.ne_top M instMV P hp),
        (·.elim (· ▸ ⟨hbot_mem.1, hbot_mem.2.1⟩) (· ▸ ⟨hK_mem.1, hK_mem.2.1⟩))⟩,
    hX1, hX2, by rw [@booleanPrimeNormalInf_def M instMV, hX1, sInf_singleton],
    changMV_nonBooleanPrimeNormalInf_eq_bot, changMV_not_hasBoolNonBoolSplit,
    changMV_not_hasSquareRootClosure⟩

section BooleanProdReal

/-- Product ideal `I₁ × I₂` in the MV-algebra product `M₁ × M₂`. -/
def prodIdeal {M₁ M₂ : Type*} [MVAlgebra M₁] [MVAlgebra M₂]
    (I₁ : @PseudoMVIdeal M₁ (MVAlgebra.toPseudoMVAlgebra M₁))
    (I₂ : @PseudoMVIdeal M₂ (MVAlgebra.toPseudoMVAlgebra M₂)) :
    @PseudoMVIdeal (M₁ × M₂) (MVAlgebra.toPseudoMVAlgebra (M₁ × M₂)) :=
  let _ := MVAlgebra.toPseudoMVAlgebra M₁; let _ := MVAlgebra.toPseudoMVAlgebra M₂
  let _ := MVAlgebra.toPseudoMVAlgebra (M₁ × M₂)
  { carrier := {p : M₁ × M₂ | p.1 ∈ I₁ ∧ p.2 ∈ I₂}, zero_mem' := ⟨I₁.zero_mem, I₂.zero_mem⟩
    add_mem' := fun ⟨hx₁, hx₂⟩ ⟨hy₁, hy₂⟩ ↦ ⟨I₁.add_mem hx₁ hy₁, I₂.add_mem hx₂ hy₂⟩
    mem_of_le' := fun {x y} hyx ⟨hx₁, hx₂⟩ ↦
      let h := (mvProd_le_iff y x).mp hyx; ⟨I₁.mem_of_le h.1 hx₁, I₂.mem_of_le h.2 hx₂⟩ }

/-- Membership characterization for `prodIdeal`. -/
@[simp, grind =]
theorem mem_prodIdeal {M₁ M₂ : Type*} [MVAlgebra M₁] [MVAlgebra M₂]
    (I₁ : @PseudoMVIdeal M₁ (MVAlgebra.toPseudoMVAlgebra M₁))
    (I₂ : @PseudoMVIdeal M₂ (MVAlgebra.toPseudoMVAlgebra M₂)) (p : M₁ × M₂) :
    @Membership.mem (M₁ × M₂) (@PseudoMVIdeal (M₁ × M₂) (MVAlgebra.toPseudoMVAlgebra (M₁ × M₂)))
      (@SetLike.instMembership _ _ (@PseudoMVIdeal.instSetLike _
        (MVAlgebra.toPseudoMVAlgebra (M₁ × M₂)))) (prodIdeal I₁ I₂) p ↔
      @Membership.mem M₁ (@PseudoMVIdeal M₁ (MVAlgebra.toPseudoMVAlgebra M₁))
        (@SetLike.instMembership _ _ (@PseudoMVIdeal.instSetLike _
          (MVAlgebra.toPseudoMVAlgebra M₁))) I₁ p.1 ∧
      @Membership.mem M₂ (@PseudoMVIdeal M₂ (MVAlgebra.toPseudoMVAlgebra M₂))
        (@SetLike.instMembership _ _ (@PseudoMVIdeal.instSetLike _
          (MVAlgebra.toPseudoMVAlgebra M₂))) I₂ p.2 := Iff.rfl

/-- Carrier set definition of `prodIdeal`. -/
lemma prodIdeal_def {M₁ M₂ : Type*} [MVAlgebra M₁] [MVAlgebra M₂]
    (I₁ : @PseudoMVIdeal M₁ (MVAlgebra.toPseudoMVAlgebra M₁))
    (I₂ : @PseudoMVIdeal M₂ (MVAlgebra.toPseudoMVAlgebra M₂)) :
    let _ := MVAlgebra.toPseudoMVAlgebra M₁; let _ := MVAlgebra.toPseudoMVAlgebra M₂
    let _ := MVAlgebra.toPseudoMVAlgebra (M₁ × M₂)
    (prodIdeal I₁ I₂ : Set (M₁ × M₂)) = {p : M₁ × M₂ | p.1 ∈ I₁ ∧ p.2 ∈ I₂} := by
  intro _ _ _; ext p; exact mem_prodIdeal I₁ I₂ p

private lemma prodIdeal_eq_top_iff {M₁ M₂ : Type*} [MVAlgebra M₁] [MVAlgebra M₂]
    (I₁ : @PseudoMVIdeal M₁ (MVAlgebra.toPseudoMVAlgebra M₁))
    (I₂ : @PseudoMVIdeal M₂ (MVAlgebra.toPseudoMVAlgebra M₂)) :
    let _ := MVAlgebra.toPseudoMVAlgebra M₁; let _ := MVAlgebra.toPseudoMVAlgebra M₂
    let _ := MVAlgebra.toPseudoMVAlgebra (M₁ × M₂)
    prodIdeal I₁ I₂ = ⊤ ↔ I₁ = ⊤ ∧ I₂ = ⊤ := by
  intro _ _ _; rw [PseudoMVIdeal.eq_top_iff_one_mem, PseudoMVIdeal.eq_top_iff_one_mem,
    PseudoMVIdeal.eq_top_iff_one_mem, mem_prodIdeal]; rfl

private lemma eq_prodIdeal {M₁ M₂ : Type*} [MVAlgebra M₁] [MVAlgebra M₂]
    (I : @PseudoMVIdeal (M₁ × M₂) (MVAlgebra.toPseudoMVAlgebra (M₁ × M₂))) :
    ∃ (I₁ : @PseudoMVIdeal M₁ (MVAlgebra.toPseudoMVAlgebra M₁))
      (I₂ : @PseudoMVIdeal M₂ (MVAlgebra.toPseudoMVAlgebra M₂)), I = prodIdeal I₁ I₂ := by
  let _ := MVAlgebra.toPseudoMVAlgebra M₁; let _ := MVAlgebra.toPseudoMVAlgebra M₂
  let _ := MVAlgebra.toPseudoMVAlgebra (M₁ × M₂)
  refine ⟨{
    carrier := {x | (x, MVAlgebra.mvZero) ∈ I}, zero_mem' := I.zero_mem'
    add_mem' := fun hx hy ↦ by
      have h := I.add_mem' hx hy; rwa [mvProd_add (M₁ := M₁), MVAlgebra.mvAdd_zero] at h
    mem_of_le' := fun {x y} h (hx : (x, MVAlgebra.mvZero) ∈ I) ↦ I.mem_of_le
      ((mvProd_le_iff (y, MVAlgebra.mvZero) (x, MVAlgebra.mvZero)).mpr ⟨h, le_rfl⟩) hx }, {
    carrier := {y | (MVAlgebra.mvZero, y) ∈ I}, zero_mem' := I.zero_mem'
    add_mem' := fun hx hy ↦ by
      have h := I.add_mem' hx hy; rwa [mvProd_add (M₁ := M₁), MVAlgebra.mvAdd_zero] at h
    mem_of_le' := fun {x y} h (hx : (MVAlgebra.mvZero, x) ∈ I) ↦ I.mem_of_le
      ((mvProd_le_iff (MVAlgebra.mvZero, y) (MVAlgebra.mvZero, x)).mpr ⟨le_rfl, h⟩) hx },
    PseudoMVIdeal.ext fun ⟨x, y⟩ ↦ ⟨fun h ↦ ⟨I.mem_of_le ((mvProd_le_iff (x, MVAlgebra.mvZero)
        (x, y)).mpr ⟨le_rfl, zero_le y⟩) h, I.mem_of_le ((mvProd_le_iff (MVAlgebra.mvZero, y)
        (x, y)).mpr ⟨zero_le x, le_rfl⟩) h⟩, fun ⟨hx, hy⟩ ↦ by
      have h := I.add_mem' hx hy
      rwa [mvProd_add (M₁ := M₁), MVAlgebra.mvAdd_zero, MVAlgebra.zero_mvAdd] at h⟩⟩

private lemma isPrime_prodIdeal_iff {M₁ M₂ : Type*} [MVAlgebra M₁] [MVAlgebra M₂]
    (I₁ : @PseudoMVIdeal M₁ (MVAlgebra.toPseudoMVAlgebra M₁))
    (I₂ : @PseudoMVIdeal M₂ (MVAlgebra.toPseudoMVAlgebra M₂)) :
    let _ := MVAlgebra.toPseudoMVAlgebra M₁; let _ := MVAlgebra.toPseudoMVAlgebra M₂
    let _ := MVAlgebra.toPseudoMVAlgebra (M₁ × M₂)
    (prodIdeal I₁ I₂).IsPrime ↔ (I₁.IsPrime ∧ I₂ = ⊤) ∨ (I₁ = ⊤ ∧ I₂.IsPrime) := by
  intro inst1 inst2 instP; rw [@PseudoMVIdeal.isPrime_iff _ instP]; constructor
  · rintro ⟨hne, hmin⟩
    have h0 : @Min.min (M₁ × M₂) instP.toMin (MVAlgebra.mvOne, MVAlgebra.mvZero)
        (MVAlgebra.mvZero, MVAlgebra.mvOne) ∈ prodIdeal I₁ I₂ := by
      rw [mvProd_inf]; dsimp only
      rw [(@inf_eq_right M₁ inst1.toSemilatticeInf MVAlgebra.mvOne MVAlgebra.mvZero).mpr
        (@zero_le M₁ inst1 _), (@inf_eq_left M₂ inst2.toSemilatticeInf MVAlgebra.mvZero
        MVAlgebra.mvOne).mpr (@zero_le M₂ inst2 _)]; exact (prodIdeal I₁ I₂).zero_mem
    rcases hmin h0 with h1 | h2
    · have hI1 :=
        (@PseudoMVIdeal.eq_top_iff_one_mem M₁ inst1 I₁).mpr ((mem_prodIdeal _ _ _).mp h1).1
      exact Or.inr ⟨hI1, (@PseudoMVIdeal.isPrime_iff M₂ inst2 I₂).mpr ⟨fun hI2 ↦
        hne ((prodIdeal_eq_top_iff I₁ I₂).mpr ⟨hI1, hI2⟩), fun x y hxy ↦
        (@hmin (MVAlgebra.mvZero, x) (MVAlgebra.mvZero, y) (by
          simp only [mvProd_inf, mem_prodIdeal, @inf_idem M₁ inst1.toSemilatticeInf
            MVAlgebra.mvZero]; exact ⟨I₁.zero_mem, hxy⟩)).imp And.right And.right⟩⟩
    · have hI2 :=
        (@PseudoMVIdeal.eq_top_iff_one_mem M₂ inst2 I₂).mpr ((mem_prodIdeal _ _ _).mp h2).2
      exact Or.inl ⟨(@PseudoMVIdeal.isPrime_iff M₁ inst1 I₁).mpr ⟨fun hI1 ↦
        hne ((prodIdeal_eq_top_iff I₁ I₂).mpr ⟨hI1, hI2⟩), fun x y hxy ↦
        (@hmin (x, MVAlgebra.mvZero) (y, MVAlgebra.mvZero) (by
          simp only [mvProd_inf, mem_prodIdeal, @inf_idem M₂ inst2.toSemilatticeInf
            MVAlgebra.mvZero]; exact ⟨hxy, I₂.zero_mem⟩)).imp And.left And.left⟩, hI2⟩
  · rintro (⟨h1, rfl⟩ | ⟨rfl, h2⟩)
    · exact ⟨fun ht ↦ h1.ne_top ((prodIdeal_eq_top_iff I₁ ⊤).mp ht).1, fun p q hpq ↦
        (h1.mem_or_mem ((mem_prodIdeal _ _ _).mp (mvProd_inf p q ▸ hpq)).1).imp
          (⟨·, PseudoMVIdeal.mem_top _⟩) (⟨·, PseudoMVIdeal.mem_top _⟩)⟩
    · exact ⟨fun ht ↦ h2.ne_top ((prodIdeal_eq_top_iff ⊤ I₂).mp ht).2, fun p q hpq ↦
        (h2.mem_or_mem ((mem_prodIdeal _ _ _).mp (mvProd_inf p q ▸ hpq)).2).imp
          (⟨PseudoMVIdeal.mem_top _, ·⟩) (⟨PseudoMVIdeal.mem_top _, ·⟩)⟩

private lemma booleanAlgebra_isBooleanPseudoMV_mv (B : Type*) [BooleanAlgebra B] :
    let _ : MVAlgebra B := BooleanAlgebra.toMVAlgebra B
    @IsBooleanPseudoMV B (MVAlgebra.toPseudoMVAlgebra B) :=
  (@IsBooleanPseudoMV.iff_of_equiv B B (BooleanAlgebra.toPseudoMVAlgebra B)
    (@MVAlgebra.toPseudoMVAlgebra B (BooleanAlgebra.toMVAlgebra B))
    (idPseudoMVEquiv _ _ (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl))).mp
    (BooleanAlgebra.isBooleanPseudoMV B)

private lemma mvIdeal_isNormal {N : Type*} [MVAlgebra N]
    (J : @PseudoMVIdeal N (MVAlgebra.toPseudoMVAlgebra N)) :
    @PseudoMVIdeal.IsNormal N (MVAlgebra.toPseudoMVAlgebra N) J :=
  @PseudoMVIdeal.isNormal_of_add_comm N (MVAlgebra.toPseudoMVAlgebra N) MVAlgebra.mvAdd_comm J

/-- Remark `\label{rm:example}`(vi) (`main.tex:1026-1031`), prime-normal spectrum, Boolean and
non-Boolean ideal decomposition, infima `I₁`, `I₂`, and splitting element `((1 : B), (0 : A))`:
for any Boolean algebra `B` (`BooleanAlgebra.toMVAlgebra B`) and
`A = UnitIntervalPseudoMV ℝ (1 : ℝ)`, every proper prime normal ideal of `B × A` is `prodIdeal P ⊤`
(`P ∈ X(B)`) or `prodIdeal ⊤ ⊥`, `X(B × A)₁ = {prodIdeal P ⊤ | P ∈ X(B)}`, `I₁ = prodIdeal ⊥ ⊤`,
`X(B × A)₂ = {prodIdeal ⊤ ⊥}`, `I₂ = prodIdeal ⊤ ⊥`, and `((1 : B), (0 : A))` satisfies
`\eqref{nn12}`. -/
theorem booleanProdReal_spectrum_and_split (B : Type u) [BooleanAlgebra B] :
    let _ : MVAlgebra B := BooleanAlgebra.toMVAlgebra B
    let _ : PseudoMVAlgebra B := MVAlgebra.toPseudoMVAlgebra B
    let A := UnitIntervalPseudoMV ℝ (1 : ℝ)
    let _ : PseudoMVAlgebra A := MVAlgebra.toPseudoMVAlgebra A
    let _ : PseudoMVAlgebra (B × A) := MVAlgebra.toPseudoMVAlgebra (B × A)
    primeNormalIdeals (B × A) = ((fun P ↦ prodIdeal P ⊤) '' primeNormalIdeals B) ∪ {prodIdeal ⊤ ⊥} ∧
      booleanPrimeNormalIdeals (B × A) = (fun P ↦ prodIdeal P ⊤) '' primeNormalIdeals B ∧
      nonBooleanPrimeNormalIdeals (B × A) = {prodIdeal ⊤ ⊥} ∧
      booleanPrimeNormalInf (B × A) = prodIdeal ⊥ ⊤ ∧
      nonBooleanPrimeNormalInf (B × A) = prodIdeal ⊤ ⊥ ∧
      IsBoolNonBoolSplitElement (((1 : B), (0 : A))) := by
  intro _ instB A instA instP; have hB_bool := booleanAlgebra_isBooleanPseudoMV_mv B
  have hreal : primeNormalIdeals A = {⊥} := unitIntervalReal_spectrum_and_closure.1
  have hX : primeNormalIdeals (B × A) =
      ((fun P ↦ prodIdeal P ⊤) '' primeNormalIdeals B) ∪ {prodIdeal ⊤ ⊥} := Set.ext fun I ↦ by
    simp only [mem_primeNormalIdeals, Set.mem_union, Set.mem_image, Set.mem_singleton_iff]
    refine ⟨?_, (·.elim (fun ⟨P, hP, hE⟩ ↦ hE ▸ ⟨(isPrime_prodIdeal_iff P ⊤).mpr (Or.inl
        ⟨hP.1, rfl⟩), mvIdeal_isNormal (N := B × A) _⟩) (fun hE ↦ hE ▸ ⟨(isPrime_prodIdeal_iff
      ⊤ ⊥).mpr (Or.inr ⟨rfl, (mem_primeNormalIdeals.mp (hreal ▸ Set.mem_singleton _)).1⟩),
      mvIdeal_isNormal (N := B × A) _⟩))⟩
    rintro ⟨hIp, _⟩; obtain ⟨J₁, J₂, rfl⟩ := eq_prodIdeal I
    rcases (isPrime_prodIdeal_iff J₁ J₂).mp hIp with ⟨hJ₁, rfl⟩ | ⟨rfl, hJ₂⟩
    · exact Or.inl ⟨J₁, ⟨hJ₁, mvIdeal_isNormal J₁⟩, rfl⟩
    · exact Or.inr (congrArg (prodIdeal ⊤) (Set.mem_singleton_iff.mp <| hreal ▸
        mem_primeNormalIdeals.mpr ⟨hJ₂, mvIdeal_isNormal J₂⟩))
  have hbot_nb : ¬ IsBooleanIdeal (prodIdeal (⊤ : PseudoMVIdeal B) (⊥ : PseudoMVIdeal A)) :=
    fun ⟨_, h⟩ ↦ (mem_nonBooleanPrimeNormalIdeals.mp
      (unitIntervalReal_spectrum_and_closure.2.2.2.1 ▸ Set.mem_singleton _)).2.2
      ⟨PseudoMVIdeal.isNormal_bot, fun y ↦ by
        have hm := (mem_prodIdeal ⊤ ⊥ _).mp (h (MVAlgebra.mvZero, y))
        rw [mvProd_inf, MVAlgebra.pNegL_toPseudoMVAlgebra] at hm
        rw [MVAlgebra.pNegL_toPseudoMVAlgebra]; exact hm.2⟩
  have hX1 : booleanPrimeNormalIdeals (B × A) = (fun P ↦ prodIdeal P ⊤) '' primeNormalIdeals B :=
    Set.ext fun I ↦ mem_booleanPrimeNormalIdeals.trans
      ⟨fun ⟨hIp, hIb⟩ ↦ (hX ▸ mem_primeNormalIdeals.mpr ⟨hIp, hIb.1⟩).elim id
          fun h ↦ absurd (Set.mem_singleton_iff.mp h ▸ hIb) hbot_nb,
        fun ⟨P, hP, hE⟩ ↦ hE ▸ ⟨(isPrime_prodIdeal_iff P ⊤).mpr (Or.inl ⟨hP.1, rfl⟩),
          mvIdeal_isNormal (N := B × A) _, fun p ↦ by
            rw [mvProd_inf, MVAlgebra.pNegL_toPseudoMVAlgebra, mem_prodIdeal]
            exact ⟨(PseudoMVIdeal.mem_bot.mpr ((@isBooleanElement_iff_inf_pNegL_eq_zero B instB
              p.1).mp (hB_bool p.1))) ▸ P.zero_mem, PseudoMVIdeal.mem_top _⟩⟩⟩
  have hX2 : nonBooleanPrimeNormalIdeals (B × A) = {prodIdeal ⊤ ⊥} := Set.ext fun I ↦ by
    simp only [mem_nonBooleanPrimeNormalIdeals, Set.mem_singleton_iff]
    exact ⟨fun ⟨hp, hn, nb⟩ ↦ (hX ▸ mem_primeNormalIdeals.mpr ⟨hp, hn⟩).elim
      (fun h ↦ absurd (hX1 ▸ h).2 nb) id, fun h ↦
        have hp := (@mem_primeNormalIdeals (B × A) instP _).mp (hX ▸ Set.mem_union_right _ rfl)
        h ▸ ⟨hp.1, hp.2, hbot_nb⟩⟩
  have hI1 : booleanPrimeNormalInf (B × A) = prodIdeal ⊥ ⊤ := by
    rw [booleanPrimeNormalInf_def, hX1]; ext ⟨b, a⟩; rw [PseudoMVIdeal.mem_sInf, mem_prodIdeal]
    refine ⟨fun h ↦ ⟨?_, PseudoMVIdeal.mem_top _⟩, fun ⟨hb, _⟩ _ ⟨P, _, hE⟩ ↦ hE ▸
      (mem_prodIdeal P ⊤ (b, a)).mpr ⟨(PseudoMVIdeal.mem_bot.mp hb) ▸ P.zero_mem,
        PseudoMVIdeal.mem_top _⟩⟩
    dsimp only; rw [← (isRepresentablePseudoMV_iff B).mp (MVAlgebra.isRepresentablePseudoMV B),
      PseudoMVIdeal.mem_sInf]
    exact fun P hP ↦ ((mem_prodIdeal P ⊤ (b, a)).mp (h _ ⟨P, hP, rfl⟩)).1
  have hI2 : nonBooleanPrimeNormalInf (B × A) = prodIdeal ⊤ ⊥ := by
    rw [nonBooleanPrimeNormalInf_def, hX2, sInf_singleton]
  refine ⟨hX, hX1, hX2, hI1, hI2, (isBoolNonBoolSplitElement_iff _).mpr ⟨?_, ?_⟩⟩
  · rw [← pNegL_inj, ← PseudoMVIdeal.quotientMk_pNegL, pNegL_one_eq_zero,
      PseudoMVIdeal.quotientMk_eq_zero_iff, hI1, mem_prodIdeal]
    exact ⟨PseudoMVIdeal.mem_bot.mpr (@pNegL_one_eq_zero B instB), PseudoMVIdeal.mem_top _⟩
  · rw [PseudoMVIdeal.quotientMk_eq_zero_iff, hI2, mem_prodIdeal]
    exact ⟨PseudoMVIdeal.mem_top _, PseudoMVIdeal.mem_bot.mpr
      (UnitIntervalPseudoMV.ext ((val_zero (G := ℝ) (u := (1 : ℝ))).trans val_mvZero.symm))⟩

private lemma mvStrictClosureCongr_spec {X : Type u} {Y : Type v} [MVAlgebra X] [MVAlgebra Y]
    (e : MVEquiv X Y) :
    ∃ eC : MVEquiv (mvStrictSquareRootClosure X) (mvStrictSquareRootClosure Y),
      eC.toMVHom.comp (mvStrictSquareRootClosureMVHom X) =
        (mvStrictSquareRootClosureMVHom Y).comp e.toMVHom := by
  let instX := MVAlgebra.toPseudoMVAlgebra X; let instY := MVAlgebra.toPseudoMVAlgebra Y
  let CX := mvStrictSquareRootClosure X; let CY := mvStrictSquareRootClosure Y
  let instCX := instPseudoMVAlgebraMVStrictSquareRootClosure X
  let instCY := instPseudoMVAlgebraMVStrictSquareRootClosure Y
  let hclX := isStrictSquareRootClosure_mvStrictSquareRootClosure X
  let hclY := isStrictSquareRootClosure_mvStrictSquareRootClosure Y
  let ePMV := MVEquiv.equivPseudoMVEquiv e
  obtain ⟨fwd, ⟨hfwd_inj, hfwd_comp, _⟩, _⟩ := @mvStrictSquareRootClosure_universal X _ CY instCY
    (mvStrictSquareRootClosureRoot Y) hclY.1 (@PseudoMVHom.comp X Y instX instY CY instCY
      (mvStrictSquareRootClosureHom Y) (@PseudoMVEquiv.toPseudoMVHom X Y instX instY ePMV))
    (hclY.2.1.comp ePMV.injective)
  obtain ⟨bwd, ⟨hbwd_inj, hbwd_comp, _⟩, _⟩ := @mvStrictSquareRootClosure_universal Y _ CX instCX
    (mvStrictSquareRootClosureRoot X) hclX.1 (@PseudoMVHom.comp Y X instY instX CX instCX
      (mvStrictSquareRootClosureHom X) (@PseudoMVEquiv.toPseudoMVHom Y X instY instX ePMV.symm))
    (hclX.2.1.comp ePMV.symm.injective)
  have hfwd_app (x : X) : fwd (mvStrictSquareRootClosureHom X x) =
      mvStrictSquareRootClosureHom Y (e x) := DFunLike.congr_fun hfwd_comp x
  have hbwd_app (y : Y) : bwd (mvStrictSquareRootClosureHom Y y) =
      mvStrictSquareRootClosureHom X (e.symm y) := DFunLike.congr_fun hbwd_comp y
  exact ⟨{
    toFun := fwd, invFun := bwd, map_mvNeg' := fwd.map_pNegL', map_mvAdd' := fwd.map_add'
    left_inv := DFunLike.congr_fun <| @IsStrictSquareRootClosure.eq_id_of_comp_eq X CX instX
      instCX _ _ hclX (@PseudoMVHom.comp CX CY instCX instCY CX instCX bwd fwd)
      (hbwd_inj.comp hfwd_inj) (@PseudoMVHom.ext X CX instX instCX _ _ fun x ↦ by
        change bwd (fwd (mvStrictSquareRootClosureHom X x)) = mvStrictSquareRootClosureHom X x
        rw [hfwd_app, hbwd_app, e.symm_apply_apply])
    right_inv := DFunLike.congr_fun <| @IsStrictSquareRootClosure.eq_id_of_comp_eq Y CY instY
      instCY _ _ hclY (@PseudoMVHom.comp CY CX instCY instCX CY instCY fwd bwd)
      (hfwd_inj.comp hbwd_inj) (@PseudoMVHom.ext Y CY instY instCY _ _ fun y ↦ by
        change fwd (bwd (mvStrictSquareRootClosureHom Y y)) = mvStrictSquareRootClosureHom Y y
        rw [hbwd_app, hfwd_app, e.apply_symm_apply])
    map_mvZero' := ((congrArg fwd (UnitIntervalPseudoMV.ext (val_zero.trans val_mvZero.symm) :
        (MVAlgebra.mvZero : CX) = 0)).trans fwd.map_zero').trans
      (UnitIntervalPseudoMV.ext (val_zero.trans val_mvZero.symm)).symm }, MVHom.ext hfwd_app⟩

/-- Remark `\label{rm:example}`(vi) (`main.tex:1026-1031`), square root closure via Case (iii):
`B × mvStrictSquareRootClosure (UnitIntervalPseudoMV ℝ (1 : ℝ))` is a square root closure of
`B × UnitIntervalPseudoMV ℝ (1 : ℝ)` for every Boolean algebra `B`. -/
theorem booleanProdReal_isSquareRootClosure (B : Type u) [BooleanAlgebra B] :
    let _ : MVAlgebra B := BooleanAlgebra.toMVAlgebra B
    let A := UnitIntervalPseudoMV ℝ (1 : ℝ)
    IsSquareRootClosure (Prod.map id (mvStrictSquareRootClosureRoot A))
      (MVHom.prod (MVHom.fst B A) ((mvStrictSquareRootClosureMVHom A).comp (MVHom.snd B A))) := by
  intro _ A; let instB := MVAlgebra.toPseudoMVAlgebra B; let instA := MVAlgebra.toPseudoMVAlgebra A
  let instP := MVAlgebra.toPseudoMVAlgebra (B × A); let a : B × A := ((1 : B), (0 : A))
  let a' := @pNegL (B × A) instP a
  have ha : IsBoolNonBoolSplitElement a := (booleanProdReal_spectrum_and_split B).2.2.2.2.2
  let _ : MVAlgebra (IntervalZero (B × A) a) := intervalZeroMVAlgebra a
  let _ : MVAlgebra (IntervalZero (B × A) a') := intervalZeroMVAlgebra a'
  have hneg0A : @pNegL A instA (0 : A) = @One.one A instA.toOne :=
    (UnitIntervalPseudoMV.ext ((val_zero (G := ℝ) (u := (1 : ℝ))).trans val_mvZero.symm) :
      (0 : A) = MVAlgebra.mvZero) ▸ @pNegL_zero A instA
  let e₁ : MVEquiv (IntervalZero (B × A) a) B := {
    toFun := (·.val.1), right_inv := fun _ ↦ rfl, map_mvZero' := rfl
    invFun := fun b ↦ ⟨(b, 0),
      (mvProd_le_iff _ _).mpr ⟨@le_one B instB b, @le_refl A instA.toPreorder (0 : A)⟩⟩
    left_inv := fun z ↦ IntervalZero.ext <| Prod.ext rfl <| (@le_antisymm A instA.toPartialOrder
      _ _ ((mvProd_le_iff z.val a).mp z.val_le).2 (@zero_le A instA z.val.2)).symm
    map_mvNeg' := fun z ↦ by
      change (@pNegL (IntervalZero (B × A) a) _ z).val.1 = MVAlgebra.mvNeg z.val.1
      rw [IntervalZero.val_pNegL, MVAlgebra.pMul_toPseudoMVAlgebra,
        MVAlgebra.pNegL_toPseudoMVAlgebra]; exact MVAlgebra.one_mvMul _
    map_mvAdd' := fun z₁ z₂ ↦
      congrArg Prod.fst (IntervalZero.val_add_of_isBooleanElement ha.isBooleanElement z₁ z₂) }
  let e₂ : MVEquiv (IntervalZero (B × A) a') A := {
    toFun := (·.val.2), right_inv := fun _ ↦ rfl, map_mvZero' := rfl
    invFun := fun y ↦ ⟨(MVAlgebra.mvZero, y), (mvProd_le_iff _ _).mpr ⟨@zero_le B instB _, by
      change @LE.le A instA.toLE y (@pNegL A instA (0 : A))
      rw [hneg0A]; exact @le_one A instA y⟩⟩
    left_inv := fun z ↦ IntervalZero.ext <| Prod.ext (@le_antisymm B instB.toPartialOrder _ _
      (@zero_le B instB z.val.1) <| by
        have h : @LE.le B instB.toLE z.val.1 (@pNegL B instB 1) :=
          ((mvProd_le_iff z.val a').mp z.val_le).1
        rwa [@pNegL_one_eq_zero B instB] at h) rfl
    map_mvNeg' := fun z ↦ by
      change (@pNegL (IntervalZero (B × A) _) _ z).val.2 = MVAlgebra.mvNeg z.val.2
      rw [IntervalZero.val_pNegL, MVAlgebra.pMul_toPseudoMVAlgebra]
      change MVAlgebra.mvMul (@pNegL A instA (0 : A)) (MVAlgebra.mvNeg z.val.2) = _
      rw [hneg0A]; exact MVAlgebra.one_mvMul _
    map_mvAdd' := fun z₁ z₂ ↦
      congrArg Prod.snd (IntervalZero.val_add_of_isBooleanElement ha.isBooleanElement.pNegL z₁ z₂) }
  obtain ⟨eC, heC⟩ := mvStrictClosureCongr_spec e₂
  let eProd : MVEquiv (IntervalZero (B × A) a × mvStrictSquareRootClosure _)
      (B × mvStrictSquareRootClosure A) := {
    toFun := Prod.map e₁ eC, invFun := Prod.map e₁.symm eC.symm
    left_inv := fun p ↦ Prod.ext (e₁.symm_apply_apply p.1) (eC.symm_apply_apply p.2)
    right_inv := fun q ↦ Prod.ext (e₁.apply_symm_apply q.1) (eC.apply_symm_apply q.2)
    map_mvZero' := Prod.ext e₁.map_mvZero eC.map_mvZero
    map_mvNeg' := fun p ↦ Prod.ext (e₁.map_mvNeg p.1) (eC.map_mvNeg p.2)
    map_mvAdd' := fun p q ↦ Prod.ext (e₁.map_mvAdd p.1 q.1) (eC.map_mvAdd p.2 q.2) }
  have hcomp_eq : eProd.toMVHom.comp (splitClosureInclusion ha) =
      MVHom.prod (MVHom.fst B A) ((mvStrictSquareRootClosureMVHom A).comp (MVHom.snd B A)) :=
    MVHom.ext fun p ↦ Prod.ext
      (by change (@Min.min (B × A) instP.toMin p a).1 = p.1; rw [mvProd_inf]
          exact (@inf_eq_left B instB.toSemilatticeInf p.1 1).mpr (@le_one B instB p.1))
      (by change (eC.toMVHom.comp (mvStrictSquareRootClosureMVHom _))
              ⟨@Min.min (B × A) instP.toMin p _, _⟩ = mvStrictSquareRootClosureMVHom A p.2
          rw [heC]; refine congrArg (mvStrictSquareRootClosureMVHom A) ?_
          change (@Min.min (B × A) instP.toMin p a').2 = p.2
          rw [mvProd_inf, show a'.2 = @One.one A instA.toOne from hneg0A]
          exact (@inf_eq_left A instA.toSemilatticeInf p.2 _).mpr (@le_one A instA p.2))
  exact hcomp_eq ▸ (isSquareRootClosure_of_isBoolNonBoolSplitElement ha).of_equiv_right eProd
    (isSquareRoot_prod_mv ((@isSquareRoot_id_iff_forall_isBooleanElement B instB).mpr
      (booleanAlgebra_isBooleanPseudoMV_mv B))
      (isSquareRootClosure_of_booleanPrimeNormalIdeals_eq_empty
        unitIntervalReal_spectrum_and_closure.2.1).isSquareRoot)

end BooleanProdReal

end RemarkExample

section Example9_2And9_4

private lemma unitIntervalInt_isElementSquareRoot_of_eq (u a x : ℤ) (hu : 0 ≤ u := by omega)
    (hx0 : 0 ≤ x := by omega) (hxu : x ≤ u := by omega) (ha0 : 0 ≤ a := by omega)
    (hau : a ≤ u := by omega) (hpmul : (a - u + a) ⊔ 0 = x := by omega) (hmax : ∀ y : ℤ,
      0 ≤ y → y ≤ u → (y - u + y) ⊔ 0 ≤ x → y ≤ a := by intro y _ _ hy; omega) :
    let _ : Fact ((0 : ℤ) ≤ u) := ⟨hu⟩
    IsElementSquareRoot (⟨x, hx0, hxu⟩ : UnitIntervalPseudoMV ℤ u) ⟨a, ha0, hau⟩ := by
  intro _; exact ⟨UnitIntervalPseudoMV.ext (by rw [val_pMul]; exact hpmul), fun y hy ↦
    le_def.mpr (hmax y.val y.val_nonneg y.val_le_unit (by rwa [le_def, val_pMul] at hy))⟩

/-- Example `\label{9.2}`(i) (`main.tex:1097-1098`): in `M_3 = UnitIntervalPseudoMV ℤ (3 : ℤ)`,
`√0 = 1/3`, `√(1/3) = 2/3`, `√1 = 1`, and `2/3` has no square root. -/
theorem unitIntervalInt3_elementSquareRoots :
    let _ : Fact ((0 : ℤ) ≤ 3) := ⟨by decide⟩; let M₃ := UnitIntervalPseudoMV ℤ (3 : ℤ)
    IsElementSquareRoot (0 : M₃) ⟨1, by decide, by decide⟩ ∧
      IsElementSquareRoot (⟨1, by decide, by decide⟩ : M₃) ⟨2, by decide, by decide⟩ ∧
      IsElementSquareRoot (1 : M₃) 1 ∧ ¬ HasElementSquareRoot (⟨2, by decide, by decide⟩ : M₃) := by
  intro _ M₃; refine ⟨unitIntervalInt_isElementSquareRoot_of_eq 3 1 0,
    unitIntervalInt_isElementSquareRoot_of_eq 3 2 1, isElementSquareRoot_one, fun ⟨a, ha⟩ ↦ by
      have h1 := congrArg val ha.1; rw [val_pMul] at h1
      change max (a.val - 3 + a.val) 0 = 2 at h1; omega⟩

/-- Example `\label{9.2}`(i) and Theorem `\label{9.4}` illustration (`main.tex:1098-1099, 1282`):
in `M_{2n-1} = UnitIntervalPseudoMV ℤ (2 * n - 1 : ℤ)` (`n ≥ 2`), `1/(2n-1)` has square root
`n/(2n-1)`, `(2n-2)/(2n-1) = (1/(2n-1))'` has no square root, and the set of elements with a
square root does not form a pseudo MV-subalgebra. -/
theorem unitIntervalInt_odd_elementSquareRoots (n : ℕ) (hn : 2 ≤ n) :
    let _ : Fact ((0 : ℤ) ≤ 2 * (n : ℤ) - 1) := ⟨by omega⟩
    let M := UnitIntervalPseudoMV ℤ (2 * (n : ℤ) - 1)
    IsElementSquareRoot (⟨1, by omega, by omega⟩ : M) ⟨(n : ℤ), by omega, by omega⟩ ∧
      ¬ HasElementSquareRoot (⟨2 * (n : ℤ) - 2, by omega, by omega⟩ : M) ∧
      ¬ ∃ S : PseudoMVSubalgebra M, (S : Set M) = {x : M | HasElementSquareRoot x} := by
  intro _ M; let x₁ : M := ⟨1, by omega, by omega⟩; let a₁ : M := ⟨(n : ℤ), by omega, by omega⟩
  let xneg : M := ⟨2 * (n : ℤ) - 2, by omega, by omega⟩
  have hx₁ : IsElementSquareRoot x₁ a₁ := unitIntervalInt_isElementSquareRoot_of_eq _ n 1
  have hxn : ¬ HasElementSquareRoot xneg := fun ⟨a, ha⟩ ↦ by
    have h1 := congrArg val ha.1; rw [val_pMul] at h1
    change max (a.val - (2 * (n : ℤ) - 1) + a.val) 0 = 2 * (n : ℤ) - 2 at h1; omega
  refine ⟨hx₁, hxn, fun ⟨S, hS⟩ ↦ hxn <| by
    change xneg ∈ {x : M | HasElementSquareRoot x}; rw [← hS]
    exact (UnitIntervalPseudoMV.ext (by rw [val_pNegL]; dsimp [x₁, xneg]; omega) :
      pNegL x₁ = xneg) ▸ S.pNegL_mem (by rw [← SetLike.mem_coe, hS]; exact ⟨a₁, hx₁⟩)⟩

/-- Example `\label{9.2}`(i) and Theorem `\label{9.4}` illustration (`main.tex:1099, 1282`): in
`M_{2n} = UnitIntervalPseudoMV ℤ (2 * n : ℤ)` (`n ≥ 1`), `√0 = n/(2n)`, `1/(2n)` has no square
root, and `elementSquareRootSubalgebra` consists exactly of the elements with even numerator. -/
theorem unitIntervalInt_even_elementSquareRoots (n : ℕ) (hn : 1 ≤ n) :
    let _ : Fact ((0 : ℤ) ≤ 2 * (n : ℤ)) := ⟨by omega⟩
    let M := UnitIntervalPseudoMV ℤ (2 * (n : ℤ))
    IsElementSquareRoot (0 : M) ⟨(n : ℤ), by omega, by omega⟩ ∧
      ¬ HasElementSquareRoot (⟨1, by omega, by omega⟩ : M) ∧ ∀ x : M, x ∈
        elementSquareRootSubalgebra (G := ℤ) (u := 2 * (n : ℤ))
          ⟨(n : ℤ), by rw [two_nsmul, two_mul]⟩ ↔ Even x.val := by
  intro _ M; have hc : 2 • (n : ℤ) = 2 * (n : ℤ) := by rw [two_nsmul, two_mul]
  have hiff := hasElementSquareRoot_iff_exists_half_add_unit
    (isSymmetricPseudoMV_iff_comm_unit.mpr fun x _ _ ↦ add_comm x _) ⟨(n : ℤ), hc⟩
  refine ⟨unitIntervalInt_isElementSquareRoot_of_eq (2 * (n : ℤ)) n 0,
    fun h ↦ by obtain ⟨a, ha⟩ := (hiff _).mp h; rw [nsmul_eq_mul] at ha; dsimp at ha; omega,
    fun x ↦ by
      rw [mem_elementSquareRootSubalgebra, hiff]
      exact ⟨fun ⟨a, ha⟩ ↦ ⟨a - (n : ℤ), by rw [nsmul_eq_mul] at ha; omega⟩,
        fun ⟨k, hk⟩ ↦ ⟨k + (n : ℤ), by rw [nsmul_eq_mul]; omega⟩⟩⟩

/-- Local lexicographic linear order instance on `Additive (TauCeti.HeisenbergGroup ℤ)`. -/
noncomputable local instance instLinearOrderAdditiveHeisenbergInt :
    LinearOrder (Additive (TauCeti.HeisenbergGroup ℤ)) :=
  heisenbergLexLinearOrder ℤ

local instance instAddLeftMonoAdditiveHeisenbergInt :
    AddLeftMono (Additive (TauCeti.HeisenbergGroup ℤ)) :=
  heisenbergLexLinearOrder_addLeftMono ℤ

local instance instAddRightMonoAdditiveHeisenbergInt :
    AddRightMono (Additive (TauCeti.HeisenbergGroup ℤ)) :=
  heisenbergLexLinearOrder_addRightMono ℤ

local instance instFactZeroLeHeisenbergUnitInt :
    Fact ((0 : Additive (TauCeti.HeisenbergGroup ℤ)) ≤ heisenbergUnit ℤ) :=
  ⟨heisenbergUnit_nonneg Int.zero_lt_one⟩

private lemma sub_heisenbergUnit_add_eq (p : Additive (TauCeti.HeisenbergGroup ℤ)) :
    p - heisenbergUnit ℤ + p =
      Additive.ofMul ⟨2 * p.toMul.x - 1, 2 * p.toMul.y,
        2 * p.toMul.z + (p.toMul.x - 1) * p.toMul.y⟩ := by
  apply Additive.toMul.injective
  rw [sub_eq_add_neg, toMul_add, toMul_add, toMul_neg, toMul_ofMul]
  refine TauCeti.HeisenbergGroup.ext ?_ ?_ ?_ <;>
    simp only [TauCeti.HeisenbergGroup.mul_x, TauCeti.HeisenbergGroup.mul_y,
      TauCeti.HeisenbergGroup.mul_z, TauCeti.HeisenbergGroup.inv_x,
      TauCeti.HeisenbergGroup.inv_y, TauCeti.HeisenbergGroup.inv_z,
      heisenbergUnit_toMul_x, heisenbergUnit_toMul_y, heisenbergUnit_toMul_z] <;>
    ring

/-- Example `\label{9.2}`(ii) (`main.tex:1107`): in `UnitIntervalPseudoMV (Additive
(TauCeti.HeisenbergGroup ℤ)) (heisenbergUnit ℤ)`, `0` has no square root (and hence the algebra
admits no square root). -/
theorem heisenbergInt_not_hasElementSquareRoot_zero :
    let u := heisenbergUnit ℤ
    ¬ HasElementSquareRoot (0 : UnitIntervalPseudoMV (Additive (TauCeti.HeisenbergGroup ℤ)) u) ∧
      ¬ HasSquareRoot (UnitIntervalPseudoMV (Additive (TauCeti.HeisenbergGroup ℤ)) u) := by
  let H := Additive (TauCeti.HeisenbergGroup ℤ)
  let u := heisenbergUnit ℤ
  let M := UnitIntervalPseudoMV H u
  have h0 : ¬ HasElementSquareRoot (0 : M) := fun ⟨z, hz⟩ ↦ by
    have h0le := z.val_nonneg
    have hle1 := z.val_le_unit
    rw [heisenbergLexLinearOrder_le_iff] at h0le hle1
    simp only [toMul_zero, TauCeti.HeisenbergGroup.one_x, TauCeti.HeisenbergGroup.one_y,
      TauCeti.HeisenbergGroup.one_z, heisenbergUnit_toMul_x, u] at h0le hle1
    have hzx : z.val.toMul.x = 1 := by
      by_contra hne
      have hx0 : z.val.toMul.x = 0 := by omega
      let y : M := ⟨Additive.ofMul ⟨0, z.val.toMul.y + 1, 0⟩,
        (heisenbergLexLinearOrder_le_iff _ _).mpr (Or.inr ⟨rfl, Or.inl (by simp; omega)⟩),
        (heisenbergLexLinearOrder_le_iff _ _).mpr
          (Or.inl (by simp [heisenbergUnit_toMul_x, u]))⟩
      have hy0 : y.val - u + y.val =
          Additive.ofMul ⟨-1, 2 * (z.val.toMul.y + 1), -(z.val.toMul.y + 1)⟩ := by
        dsimp only [u]
        rw [sub_heisenbergUnit_add_eq]
        simp only [y, toMul_ofMul]
        ring_nf
      have hyz := hz.2 y (UnitIntervalPseudoMV.ext (by
        rw [val_pMul, val_zero, hy0, sup_eq_right]
        exact (heisenbergLexLinearOrder_le_iff _ _).mpr
          (Or.inl (by simp [TauCeti.HeisenbergGroup.one_x])))).le
      rw [le_def, heisenbergLexLinearOrder_le_iff] at hyz
      simp only [hx0, toMul_ofMul, y] at hyz
      omega
    have hsq := congrArg val hz.1
    have hsq_eq : z.val - u + z.val = Additive.ofMul ⟨1, 2 * z.val.toMul.y, 2 * z.val.toMul.z⟩ := by
      dsimp only [u]
      rw [sub_heisenbergUnit_add_eq, hzx]
      ring_nf
    rw [val_pMul, val_zero, hsq_eq, sup_eq_left.mpr ((heisenbergLexLinearOrder_le_iff _ _).mpr
      (Or.inl (by simp [TauCeti.HeisenbergGroup.one_x])))] at hsq
    have hx := congrArg (fun g : H ↦ g.toMul.x) hsq
    simp [TauCeti.HeisenbergGroup.one_x] at hx
  exact ⟨h0, fun ⟨r, hr⟩ ↦
    h0 ⟨r 0, (isWeakSquareRoot_iff_forall_isElementSquareRoot r).mp hr.isWeakSquareRoot 0⟩⟩

/-- Example `\label{9.2}`(ii) (`main.tex:1107-1112`): for all `n ≥ 1` and `m : ℤ`, the element
`(1, -2n, 2m)` in `UnitIntervalPseudoMV (Additive (TauCeti.HeisenbergGroup ℤ))
(heisenbergUnit ℤ)` has square root `(1, -n, m)`. -/
theorem heisenbergInt_isElementSquareRoot_mk (n : ℕ) (hn : 1 ≤ n) (m : ℤ) :
    let H := Additive (TauCeti.HeisenbergGroup ℤ)
    let u := heisenbergUnit ℤ
    let M := UnitIntervalPseudoMV H u
    let x : M := ⟨Additive.ofMul ⟨1, -2 * (n : ℤ), 2 * m⟩,
      (heisenbergLexLinearOrder_le_iff _ _).mpr
        (Or.inl (by simp [TauCeti.HeisenbergGroup.one_x])),
      (heisenbergLexLinearOrder_le_iff _ _).mpr
        (Or.inr ⟨by simp [heisenbergUnit_toMul_x, u],
          Or.inl (by simp [heisenbergUnit_toMul_y, u]; omega)⟩)⟩
    let a : M := ⟨Additive.ofMul ⟨1, -(n : ℤ), m⟩,
      (heisenbergLexLinearOrder_le_iff _ _).mpr
        (Or.inl (by simp [TauCeti.HeisenbergGroup.one_x])),
      (heisenbergLexLinearOrder_le_iff _ _).mpr
        (Or.inr ⟨by simp [heisenbergUnit_toMul_x, u],
          Or.inl (by simp [heisenbergUnit_toMul_y, u]; omega)⟩)⟩
    IsElementSquareRoot x a := by
  intro H u M x a
  have hax : a.val - u + a.val = x.val := by
    dsimp only [u, a, x]
    rw [sub_heisenbergUnit_add_eq]
    simp only [toMul_ofMul]
    ring_nf
  refine ⟨UnitIntervalPseudoMV.ext (by rw [val_pMul, hax, sup_eq_left.mpr x.val_nonneg]),
    fun y hy ↦ ?_⟩
  rw [le_def, val_pMul] at hy
  rw [le_def, heisenbergLexLinearOrder_le_iff]
  have hy0 := y.val_nonneg
  have hy1 := y.val_le_unit
  rw [heisenbergLexLinearOrder_le_iff] at hy0 hy1
  simp only [toMul_zero, TauCeti.HeisenbergGroup.one_x, heisenbergUnit_toMul_x, u] at hy0 hy1
  rcases (show y.val.toMul.x = 0 ∨ y.val.toMul.x = 1 by omega) with h0 | h1
  · exact Or.inl (by simp [a, h0])
  · have hprod : y.val - u + y.val =
        Additive.ofMul ⟨1, 2 * y.val.toMul.y, 2 * y.val.toMul.z⟩ := by
      dsimp only [u]
      rw [sub_heisenbergUnit_add_eq, h1]
      ring_nf
    rw [hprod, sup_eq_left.mpr ((heisenbergLexLinearOrder_le_iff _ _).mpr
      (Or.inl (by simp [TauCeti.HeisenbergGroup.one_x])))] at hy
    rw [heisenbergLexLinearOrder_le_iff] at hy
    simp only [x, toMul_ofMul] at hy
    exact Or.inr ⟨by simp [a, h1], by simp only [a, toMul_ofMul]; omega⟩

end Example9_2And9_4

end Papers.arxiv_2306_06114
