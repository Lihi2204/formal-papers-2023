module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sándor Jenei, "Densification in classes of
   involutive commutative residuated lattices", arXiv:2312.05845,
   https://arxiv.org/abs/2312.05845. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2312.05845/README.md.
-/

public import PaperLib.ModelTheory.UniversalAlgebra.Quasivariety
public import PaperLib.ModelTheory.UniversalAlgebra.Variety
public import Papers.arxiv_2312_05845.FLeAndBunch

/-!
# Equational Varieties of Odd Involutive $\mathrm{FL}_e$-Algebras

This module defines the first-order algebraic languages `FLeLanguage` and `BoundedFLeLanguage`,
compatibility classes linking Lean algebraic instances to `FirstOrder.Language.Structure`, and the
equational varieties $\mathfrak{I}_0$ (`oddInvolutiveFLeVariety`), $\mathfrak{I}^{\mathfrak{sl}}_0$
(`semilinearOddInvolutiveFLeVariety`), $\mathfrak{I}^{\mathfrak{sl}}_{0,\mathfrak{symm}}$
(`idempSymmSemilinearOddInvolutiveFLeVariety`), bounded odd involutive $\mathrm{FL}_e$-algebras,
and $\mathbf{IUL}^{fp}$ (`iulFpVariety`) from Sections 2 and 4 of `arXiv:2312.05845`.

## Main declarations

- `FLeFunc`, `FLeLanguage`, `FLeTerm`, `CompatibleFLe`, `fleHomOfLangHom`, `langHomOfFLeHom`,
  `fleEmbeddingOfLangEmbedding`, `langEmbeddingOfFLeEmbedding`.
- `BoundedFLeFunc`, `BoundedFLeLanguage`, `fleToBoundedLHom`, `BoundedFLeTerm`,
  `CompatibleBoundedFLe`, `boundedFLeEmbeddingOfLangEmbedding`,
  `langEmbeddingOfBoundedFLeEmbedding`.
- `OddInvolutiveFLeAxiom`, `oddInvolutiveFLeVariety`, `prelinearityEquation`,
  `semilinearOddInvolutiveFLeVariety`, `idempSymmEquation`,
  `idempSymmSemilinearOddInvolutiveFLeVariety`, `boundedOddInvolutiveFLeVariety`, `iulFpVariety`.
- `IsIULfpChain`, `latticeOfAxioms`, `fleAlgebraOfModels`, `boundedFLeAlgebraOfModels`,
  `mem_oddInvolutiveFLeVariety_iff`, `mem_semilinearOddInvolutiveFLeVariety_iff`,
  `models_semilinear_of_isLinear`, `models_iulFpVariety_of_isIULfpChain`.

## Source correspondence

- `IULfp_SSC.tex` (Sections 2 and 4, lines 431–458, 552–565,
  1378–1380): equational varieties $\mathfrak{I}_0$, $\mathfrak{I}^{\mathfrak{sl}}_0$,
  $\mathfrak{I}^{\mathfrak{sl}}_{0,\mathfrak{symm}}$, and $\mathbf{IUL}^{fp}$.

-/

@[expose] public section

namespace Papers.arxiv_2312_05845

open FirstOrder Cardinal
open FirstOrder.Language

section AlgebraicLanguages

/-- Function symbols of $\mathrm{FL}_e$-algebras: `⊔`, `⊓`, `*`, `⇨` (binary), `1`, `f` (0-ary). -/
inductive FLeFunc : ℕ → Type
  | sup : FLeFunc 2 | inf : FLeFunc 2 | mul : FLeFunc 2 | himp : FLeFunc 2
  | one : FLeFunc 0 | falsum : FLeFunc 0
  deriving DecidableEq

/-- The algebraic first-order language `FLeLanguage` of $\mathrm{FL}_e$-algebras. -/
abbrev FLeLanguage : FirstOrder.Language.{0, 0} := ⟨FLeFunc, fun _ ↦ Empty⟩

instance instIsAlgebraicFLeLanguage : FLeLanguage.IsAlgebraic := fun _ ↦ inferInstance

private def fleFuncCode : (Σ l : ℕ, FLeFunc l) → Fin 6
  | ⟨2, .sup⟩ => 0 | ⟨2, .inf⟩ => 1 | ⟨2, .mul⟩ => 2
  | ⟨2, .himp⟩ => 3 | ⟨0, .one⟩ => 4 | ⟨0, .falsum⟩ => 5

/-- `FLeLanguage` has countably many symbols. -/
instance instCountableFLeSymbols : Countable FLeLanguage.Symbols := by
  have _ : Countable (Σ l : ℕ, FLeLanguage.Functions l) := Function.Embedding.countable
    ⟨fleFuncCode, by rintro ⟨_, f₁⟩ ⟨_, f₂⟩ h; cases f₁ <;> cases f₂ <;> simp [fleFuncCode] at h ⊢⟩
  have _ : IsEmpty (Σ l : ℕ, FLeLanguage.Relations l) := ⟨fun ⟨_, r⟩ ↦ Empty.elim r⟩
  exact inferInstance

/-- The cardinality of `FLeLanguage` is at most $\aleph_0$. -/
theorem fleLanguage_card_le_aleph0 : FLeLanguage.card ≤ ℵ₀ := Cardinal.mk_le_aleph0

namespace FLeTerm
variable {α : Type*}
/-- Term for `⊔`. -/ def sup (t₁ t₂ : FLeLanguage.Term α) := Functions.apply₂ FLeFunc.sup t₁ t₂
/-- Term for `⊓`. -/ def inf (t₁ t₂ : FLeLanguage.Term α) := Functions.apply₂ FLeFunc.inf t₁ t₂
/-- Term for `*`. -/ def mul (t₁ t₂ : FLeLanguage.Term α) := Functions.apply₂ FLeFunc.mul t₁ t₂
/-- Term for `⇨`. -/ def himp (t₁ t₂ : FLeLanguage.Term α) := Functions.apply₂ FLeFunc.himp t₁ t₂
/-- Term for `1`. -/ def one : FLeLanguage.Term α := Constants.term FLeFunc.one
/-- Term for `falsum`. -/ def falsum : FLeLanguage.Term α := Constants.term FLeFunc.falsum
/-- Term for `t' = t ⇨ f`. -/ def resCompl (t : FLeLanguage.Term α) := himp t falsum
end FLeTerm

/-- Compatibility asserting that an `FLeLanguage.Structure` on `M` agrees with `FLeAlgebra M`. -/
class CompatibleFLe (M : Type*) [FLeAlgebra M] extends FLeLanguage.Structure M where
  /-- `sup` interprets as `⊔`. -/
  funMap_sup : ∀ x y : M, Structure.funMap (L := FLeLanguage) .sup ![x, y] = x ⊔ y
  /-- `inf` interprets as `⊓`. -/
  funMap_inf : ∀ x y : M, Structure.funMap (L := FLeLanguage) .inf ![x, y] = x ⊓ y
  /-- `mul` interprets as `*`. -/
  funMap_mul : ∀ x y : M, Structure.funMap (L := FLeLanguage) .mul ![x, y] = x * y
  /-- `himp` interprets as `⇨`. -/
  funMap_himp : ∀ x y : M, Structure.funMap (L := FLeLanguage) .himp ![x, y] = x ⇨ y
  /-- `one` interprets as `1`. -/
  funMap_one : Structure.funMap (L := FLeLanguage) .one (![] : Fin 0 → M) = (1 : M)
  /-- `falsum` interprets as `FLeAlgebra.falsum`. -/
  funMap_falsum :
    Structure.funMap (L := FLeLanguage) .falsum (![] : Fin 0 → M) = (FLeAlgebra.falsum : M)

/-- Canonical `CompatibleFLe M` induced by an `[FLeAlgebra M]` instance. -/
@[instance_reducible]
def compatibleFLeOfFLeAlgebra (M : Type*) [FLeAlgebra M] : CompatibleFLe M where
  funMap {n} f x := match n, f with
    | _, .sup => x 0 ⊔ x 1 | _, .inf => x 0 ⊓ x 1 | _, .mul => x 0 * x 1
    | _, .himp => x 0 ⇨ x 1 | _, .one => 1 | _, .falsum => FLeAlgebra.falsum
  RelMap {_} r := Empty.elim r
  funMap_sup _ _ := rfl; funMap_inf _ _ := rfl; funMap_mul _ _ := rfl
  funMap_himp _ _ := rfl; funMap_one := rfl; funMap_falsum := rfl

theorem fin2_vec_eq {M : Type*} (x : Fin 2 → M) : ![x 0, x 1] = x := by
  funext i; fin_cases i <;> rfl

theorem fin0_vec_eq {M : Type*} (x : Fin 0 → M) : ![] = x :=
  funext fun i ↦ Fin.elim0 i

theorem comp_fin2 {M N : Type*} (f : M → N) (x : Fin 2 → M) :
    f ∘ x = ![f (x 0), f (x 1)] :=
  (fin2_vec_eq (f ∘ x)).symm

theorem comp_fin0 {M N : Type*} (f : M → N) (x : Fin 0 → M) : f ∘ x = ![] :=
  (fin0_vec_eq (f ∘ x)).symm

private lemma map_bin2 {M N : Type*} (f : M → N) {opM : M → M → M} {opN : N → N → N}
    {gM : (Fin 2 → M) → M} {gN : (Fin 2 → N) → N} (hm : ∀ a b, gM ![a, b] = opM a b)
    (hn : ∀ a b, gN ![a, b] = opN a b) (hf : ∀ a b, f (opM a b) = opN (f a) (f b))
    (x : Fin 2 → M) : f (gM x) = gN (f ∘ x) :=
  calc f (gM x) = f (gM ![x 0, x 1]) := by rw [fin2_vec_eq]
    _ = f (opM (x 0) (x 1)) := by rw [hm]
    _ = opN (f (x 0)) (f (x 1)) := hf _ _
    _ = gN ![f (x 0), f (x 1)] := (hn _ _).symm
    _ = gN (f ∘ x) := by rw [← comp_fin2]

private lemma map_c0 {M N : Type*} (f : M → N) {cM : M} {cN : N}
    {gM : (Fin 0 → M) → M} {gN : (Fin 0 → N) → N} (hm : gM ![] = cM) (hn : gN ![] = cN)
    (hf : f cM = cN) (x : Fin 0 → M) : f (gM x) = gN (f ∘ x) := by
  rw [← fin0_vec_eq x, comp_fin0 f, hm, hn, hf]

private lemma lang_bin2 {L : FirstOrder.Language} {M N : Type*} [L.Structure M] [L.Structure N]
    (f : M →[L] N) (s : L.Functions 2) {opM : M → M → M} {opN : N → N → N}
    (hm : ∀ a b, Structure.funMap s ![a, b] = opM a b)
    (hn : ∀ a b, Structure.funMap s ![a, b] = opN a b)
    (x y : M) : f (opM x y) = opN (f x) (f y) := by
  simpa [hm, hn, comp_fin2] using f.map_fun s ![x, y]

private lemma lang_c0 {L : FirstOrder.Language} {M N : Type*} [L.Structure M] [L.Structure N]
    (f : M →[L] N) (s : L.Functions 0) {cM : M} {cN : N}
    (hm : Structure.funMap s ![] = cM) (hn : Structure.funMap s ![] = cN) : f cM = cN := by
  simpa [hm, hn, comp_fin0] using f.map_fun s (![] : Fin 0 → M)

section CompatibleFLeSimp
variable {M : Type*} [FLeAlgebra M] [CompatibleFLe M] {α : Type*} (v : α → M)
@[simp] theorem realize_fleSup (t₁ t₂ : FLeLanguage.Term α) :
    (FLeTerm.sup t₁ t₂).realize v = t₁.realize v ⊔ t₂.realize v := by
  rw [FLeTerm.sup, Term.realize_functions_apply₂, CompatibleFLe.funMap_sup]
@[simp] theorem realize_fleInf (t₁ t₂ : FLeLanguage.Term α) :
    (FLeTerm.inf t₁ t₂).realize v = t₁.realize v ⊓ t₂.realize v := by
  rw [FLeTerm.inf, Term.realize_functions_apply₂, CompatibleFLe.funMap_inf]
@[simp] theorem realize_fleMul (t₁ t₂ : FLeLanguage.Term α) :
    (FLeTerm.mul t₁ t₂).realize v = t₁.realize v * t₂.realize v := by
  rw [FLeTerm.mul, Term.realize_functions_apply₂, CompatibleFLe.funMap_mul]
@[simp] theorem realize_fleHimp (t₁ t₂ : FLeLanguage.Term α) :
    (FLeTerm.himp t₁ t₂).realize v = t₁.realize v ⇨ t₂.realize v := by
  rw [FLeTerm.himp, Term.realize_functions_apply₂, CompatibleFLe.funMap_himp]
@[simp] theorem realize_fleOne : (FLeTerm.one : FLeLanguage.Term α).realize v = 1 := by
  rw [FLeTerm.one, Term.realize_constants,
    ← @funMap_eq_coe_constants FLeLanguage M _ .one (![] : Fin 0 → M), CompatibleFLe.funMap_one]
@[simp] theorem realize_fleFalsum :
    (FLeTerm.falsum : FLeLanguage.Term α).realize v = FLeAlgebra.falsum := by
  rw [FLeTerm.falsum, Term.realize_constants,
    ← @funMap_eq_coe_constants FLeLanguage M _ .falsum (![] : Fin 0 → M),
    CompatibleFLe.funMap_falsum]
@[simp] theorem realize_fleResCompl (t : FLeLanguage.Term α) :
    (FLeTerm.resCompl t).realize v = resCompl (t.realize v) := by
  simp [FLeTerm.resCompl, resCompl_def]
end CompatibleFLeSimp

/-- Convert an `FLeLanguage`-homomorphism into an `FLeHom`. -/
def fleHomOfLangHom {M N : Type*} [FLeAlgebra M] [FLeAlgebra N] [CompatibleFLe M]
    [CompatibleFLe N] (f : M →[FLeLanguage] N) : FLeHom M N where
  toFun := f
  map_sup' x y := by
    exact lang_bin2 f .sup CompatibleFLe.funMap_sup CompatibleFLe.funMap_sup x y
  map_inf' x y := by
    exact lang_bin2 f .inf CompatibleFLe.funMap_inf CompatibleFLe.funMap_inf x y
  map_mul' x y := by
    exact lang_bin2 f .mul CompatibleFLe.funMap_mul CompatibleFLe.funMap_mul x y
  map_himp' x y := by
    exact lang_bin2 f .himp CompatibleFLe.funMap_himp CompatibleFLe.funMap_himp x y
  map_one' := by exact lang_c0 f .one CompatibleFLe.funMap_one CompatibleFLe.funMap_one
  map_falsum' := by
    exact lang_c0 f .falsum CompatibleFLe.funMap_falsum CompatibleFLe.funMap_falsum

/-- Convert an `FLeHom` into an `FLeLanguage`-homomorphism. -/
def langHomOfFLeHom {M N : Type*} [FLeAlgebra M] [FLeAlgebra N] [CompatibleFLe M]
    [CompatibleFLe N] (f : FLeHom M N) : M →[FLeLanguage] N where
  toFun := f; map_rel' {_} r := Empty.elim r
  map_fun' {n} op x := match n, op with
    | _, .sup => by
      exact map_bin2 f CompatibleFLe.funMap_sup CompatibleFLe.funMap_sup f.map_sup x
    | _, .inf => by
      exact map_bin2 f CompatibleFLe.funMap_inf CompatibleFLe.funMap_inf f.map_inf x
    | _, .mul => by
      exact map_bin2 f CompatibleFLe.funMap_mul CompatibleFLe.funMap_mul f.map_mul x
    | _, .himp => by
      exact map_bin2 f CompatibleFLe.funMap_himp CompatibleFLe.funMap_himp f.map_himp x
    | _, .one => by
      exact map_c0 f CompatibleFLe.funMap_one CompatibleFLe.funMap_one f.map_one x
    | _, .falsum => by
      exact map_c0 f CompatibleFLe.funMap_falsum CompatibleFLe.funMap_falsum f.map_falsum x

/-- Convert an `FLeLanguage`-embedding into an `FLeEmbedding`. -/
def fleEmbeddingOfLangEmbedding {M N : Type*} [FLeAlgebra M] [FLeAlgebra N] [CompatibleFLe M]
    [CompatibleFLe N] (e : M ↪[FLeLanguage] N) : FLeEmbedding M N :=
  ⟨fleHomOfLangHom e.toHom, e.injective⟩

/-- Convert an `FLeEmbedding` into an `FLeLanguage`-embedding. -/
def langEmbeddingOfFLeEmbedding {M N : Type*} [FLeAlgebra M] [FLeAlgebra N] [CompatibleFLe M]
    [CompatibleFLe N] (e : FLeEmbedding M N) : M ↪[FLeLanguage] N where
  toFun := e; inj' := e.injective
  map_fun' {_} op x := (langHomOfFLeHom e.toFLeHom).map_fun' op x
  map_rel' {_} r := Empty.elim r

/-- Function symbols of bounded $\mathrm{FL}_e$-algebras. -/
inductive BoundedFLeFunc : ℕ → Type
  | sup : BoundedFLeFunc 2 | inf : BoundedFLeFunc 2
  | mul : BoundedFLeFunc 2 | himp : BoundedFLeFunc 2
  | one : BoundedFLeFunc 0 | falsum : BoundedFLeFunc 0
  | bot : BoundedFLeFunc 0 | top : BoundedFLeFunc 0
  deriving DecidableEq

/-- The algebraic first-order language `BoundedFLeLanguage` of bounded $\mathrm{FL}_e$-algebras. -/
abbrev BoundedFLeLanguage : FirstOrder.Language.{0, 0} := ⟨BoundedFLeFunc, fun _ ↦ Empty⟩

instance instIsAlgebraicBoundedFLeLanguage : BoundedFLeLanguage.IsAlgebraic :=
  fun _ ↦ inferInstance

private def boundedFLeFuncCode : (Σ l : ℕ, BoundedFLeFunc l) → Fin 8
  | ⟨2, .sup⟩ => 0 | ⟨2, .inf⟩ => 1 | ⟨2, .mul⟩ => 2 | ⟨2, .himp⟩ => 3
  | ⟨0, .one⟩ => 4 | ⟨0, .falsum⟩ => 5 | ⟨0, .bot⟩ => 6 | ⟨0, .top⟩ => 7

/-- `BoundedFLeLanguage` has countably many symbols. -/
instance instCountableBoundedFLeSymbols : Countable BoundedFLeLanguage.Symbols := by
  have _ : Countable (Σ l : ℕ, BoundedFLeLanguage.Functions l) := Function.Embedding.countable
    ⟨boundedFLeFuncCode, by
      rintro ⟨_, f₁⟩ ⟨_, f₂⟩ h; cases f₁ <;> cases f₂ <;> simp [boundedFLeFuncCode] at h ⊢⟩
  have _ : IsEmpty (Σ l : ℕ, BoundedFLeLanguage.Relations l) := ⟨fun ⟨_, r⟩ ↦ Empty.elim r⟩
  exact inferInstance

/-- The cardinality of `BoundedFLeLanguage` is at most $\aleph_0$. -/
theorem boundedFLeLanguage_card_le_aleph0 : BoundedFLeLanguage.card ≤ ℵ₀ := Cardinal.mk_le_aleph0

/-- Language inclusion `FLeLanguage →ᴸ BoundedFLeLanguage`. -/
def fleToBoundedLHom : FLeLanguage →ᴸ BoundedFLeLanguage where
  onFunction
    | _, .sup => .sup | _, .inf => .inf | _, .mul => .mul
    | _, .himp => .himp | _, .one => .one | _, .falsum => .falsum
  onRelation {_} r := Empty.elim r

namespace BoundedFLeTerm
variable {α : Type*}
/-- Lift an `FLeLanguage`-term to `BoundedFLeLanguage`. -/
def ofFLe (t : FLeLanguage.Term α) : BoundedFLeLanguage.Term α := fleToBoundedLHom.onTerm t
/-- Term for `⊥`. -/ def bot : BoundedFLeLanguage.Term α := Constants.term BoundedFLeFunc.bot
/-- Term for `⊤`. -/ def top : BoundedFLeLanguage.Term α := Constants.term BoundedFLeFunc.top
/-- Definitional unfolding of `BoundedFLeTerm.ofFLe`. -/
theorem ofFLe_def (t : FLeLanguage.Term α) : ofFLe t = fleToBoundedLHom.onTerm t := rfl
@[simp] theorem ofFLe_var (a : α) : ofFLe (Term.var a) = Term.var a := rfl
@[simp] theorem ofFLe_sup (t₁ t₂ : FLeLanguage.Term α) :
    ofFLe (FLeTerm.sup t₁ t₂) = Functions.apply₂ BoundedFLeFunc.sup (ofFLe t₁) (ofFLe t₂) := by
  simp only [ofFLe, FLeTerm.sup, Functions.apply₂, LHom.onTerm, fleToBoundedLHom]
  congr 1; funext i; fin_cases i <;> rfl
@[simp] theorem ofFLe_inf (t₁ t₂ : FLeLanguage.Term α) :
    ofFLe (FLeTerm.inf t₁ t₂) = Functions.apply₂ BoundedFLeFunc.inf (ofFLe t₁) (ofFLe t₂) := by
  simp only [ofFLe, FLeTerm.inf, Functions.apply₂, LHom.onTerm, fleToBoundedLHom]
  congr 1; funext i; fin_cases i <;> rfl
end BoundedFLeTerm

/-- Compatibility asserting that a `BoundedFLeLanguage.Structure` agrees with
`BoundedFLeAlgebra`. -/
class CompatibleBoundedFLe (M : Type*) [BoundedFLeAlgebra M]
    extends BoundedFLeLanguage.Structure M where
  /-- `sup` interprets as `⊔`. -/
  funMap_sup : ∀ x y : M, Structure.funMap (L := BoundedFLeLanguage) .sup ![x, y] = x ⊔ y
  /-- `inf` interprets as `⊓`. -/
  funMap_inf : ∀ x y : M, Structure.funMap (L := BoundedFLeLanguage) .inf ![x, y] = x ⊓ y
  /-- `mul` interprets as `*`. -/
  funMap_mul : ∀ x y : M, Structure.funMap (L := BoundedFLeLanguage) .mul ![x, y] = x * y
  /-- `himp` interprets as `⇨`. -/
  funMap_himp : ∀ x y : M, Structure.funMap (L := BoundedFLeLanguage) .himp ![x, y] = x ⇨ y
  /-- `one` interprets as `1`. -/
  funMap_one : Structure.funMap (L := BoundedFLeLanguage) .one (![] : Fin 0 → M) = (1 : M)
  /-- `falsum` interprets as `FLeAlgebra.falsum`. -/
  funMap_falsum :
    Structure.funMap (L := BoundedFLeLanguage) .falsum (![] : Fin 0 → M) = (FLeAlgebra.falsum : M)
  /-- `bot` interprets as `⊥`. -/
  funMap_bot : Structure.funMap (L := BoundedFLeLanguage) .bot (![] : Fin 0 → M) = (⊥ : M)
  /-- `top` interprets as `⊤`. -/
  funMap_top : Structure.funMap (L := BoundedFLeLanguage) .top (![] : Fin 0 → M) = (⊤ : M)

/-- Canonical `CompatibleBoundedFLe M` induced by `[BoundedFLeAlgebra M]`. -/
@[instance_reducible]
def compatibleBoundedFLeOfBoundedFLeAlgebra (M : Type*) [BoundedFLeAlgebra M] :
    CompatibleBoundedFLe M where
  funMap {n} f x := match n, f with
    | _, .sup => x 0 ⊔ x 1 | _, .inf => x 0 ⊓ x 1 | _, .mul => x 0 * x 1
    | _, .himp => x 0 ⇨ x 1 | _, .one => 1 | _, .falsum => FLeAlgebra.falsum
    | _, .bot => ⊥ | _, .top => ⊤
  RelMap {_} r := Empty.elim r
  funMap_sup _ _ := rfl; funMap_inf _ _ := rfl; funMap_mul _ _ := rfl
  funMap_himp _ _ := rfl; funMap_one := rfl; funMap_falsum := rfl
  funMap_bot := rfl; funMap_top := rfl

/-- Induced `CompatibleFLe M` on the `fleToBoundedLHom`-reduct of `CompatibleBoundedFLe M`. -/
@[reducible]
def compatibleFLeOfCompatibleBoundedFLe (M : Type*) [BoundedFLeAlgebra M]
    [CompatibleBoundedFLe M] : CompatibleFLe M where
  toStructure := fleToBoundedLHom.reduct M
  funMap_sup := CompatibleBoundedFLe.funMap_sup; funMap_inf := CompatibleBoundedFLe.funMap_inf
  funMap_mul := CompatibleBoundedFLe.funMap_mul; funMap_himp := CompatibleBoundedFLe.funMap_himp
  funMap_one := CompatibleBoundedFLe.funMap_one; funMap_falsum := CompatibleBoundedFLe.funMap_falsum

/-- Convert a `BoundedFLeLanguage`-embedding into a `BoundedFLeEmbedding`. -/
def boundedFLeEmbeddingOfLangEmbedding {M N : Type*} [BoundedFLeAlgebra M] [BoundedFLeAlgebra N]
    [CompatibleBoundedFLe M] [CompatibleBoundedFLe N] (e : M ↪[BoundedFLeLanguage] N) :
    BoundedFLeEmbedding M N where
  toFun := e; inj' := e.injective
  map_sup' x y := by
    exact lang_bin2 e.toHom .sup CompatibleBoundedFLe.funMap_sup CompatibleBoundedFLe.funMap_sup x y
  map_inf' x y := by
    exact lang_bin2 e.toHom .inf CompatibleBoundedFLe.funMap_inf CompatibleBoundedFLe.funMap_inf x y
  map_mul' x y := by
    exact lang_bin2 e.toHom .mul CompatibleBoundedFLe.funMap_mul CompatibleBoundedFLe.funMap_mul x y
  map_himp' x y := by
    exact lang_bin2 e.toHom .himp CompatibleBoundedFLe.funMap_himp
      CompatibleBoundedFLe.funMap_himp x y
  map_one' := by
    exact lang_c0 e.toHom .one CompatibleBoundedFLe.funMap_one CompatibleBoundedFLe.funMap_one
  map_falsum' := by
    exact lang_c0 e.toHom .falsum CompatibleBoundedFLe.funMap_falsum
      CompatibleBoundedFLe.funMap_falsum
  map_bot' := by
    exact lang_c0 e.toHom .bot CompatibleBoundedFLe.funMap_bot CompatibleBoundedFLe.funMap_bot
  map_top' := by
    exact lang_c0 e.toHom .top CompatibleBoundedFLe.funMap_top CompatibleBoundedFLe.funMap_top

/-- Convert a `BoundedFLeEmbedding` into a `BoundedFLeLanguage`-embedding. -/
def langEmbeddingOfBoundedFLeEmbedding {M N : Type*} [BoundedFLeAlgebra M] [BoundedFLeAlgebra N]
    [CompatibleBoundedFLe M] [CompatibleBoundedFLe N] (e : BoundedFLeEmbedding M N) :
    M ↪[BoundedFLeLanguage] N where
  toFun := e; inj' := e.injective; map_rel' {_} r := Empty.elim r
  map_fun' {n} op x := match n, op with
    | _, .sup => by
      exact map_bin2 e CompatibleBoundedFLe.funMap_sup CompatibleBoundedFLe.funMap_sup
        e.toFLeEmbedding.map_sup x
    | _, .inf => by
      exact map_bin2 e CompatibleBoundedFLe.funMap_inf CompatibleBoundedFLe.funMap_inf
        e.toFLeEmbedding.map_inf x
    | _, .mul => by
      exact map_bin2 e CompatibleBoundedFLe.funMap_mul CompatibleBoundedFLe.funMap_mul
        e.toFLeEmbedding.map_mul x
    | _, .himp => by
      exact map_bin2 e CompatibleBoundedFLe.funMap_himp CompatibleBoundedFLe.funMap_himp
        e.toFLeEmbedding.map_himp x
    | _, .one => by
      exact map_c0 e CompatibleBoundedFLe.funMap_one CompatibleBoundedFLe.funMap_one
        e.toFLeEmbedding.map_one x
    | _, .falsum => by
      exact map_c0 e CompatibleBoundedFLe.funMap_falsum CompatibleBoundedFLe.funMap_falsum
        e.toFLeEmbedding.map_falsum x
    | _, .bot => by
      exact map_c0 e CompatibleBoundedFLe.funMap_bot CompatibleBoundedFLe.funMap_bot e.map_bot x
    | _, .top => by
      exact map_c0 e CompatibleBoundedFLe.funMap_top CompatibleBoundedFLe.funMap_top e.map_top x

end AlgebraicLanguages

section EquationalVarieties

/-- The 13 equational axioms defining odd involutive $\mathrm{FL}_e$-algebras (`ℑ₀`). -/
inductive OddInvolutiveFLeAxiom : Type
  | supComm | supAssoc | supInfAbsorb | infComm | infAssoc | infSupAbsorb
  | mulAssoc | mulComm | oneMul | resAdj1 | resAdj2 | involutive | odd
  deriving DecidableEq

/-- Finitary `FLeLanguage`-equation associated to each `OddInvolutiveFLeAxiom`. -/
def OddInvolutiveFLeAxiom.toFinEquation : OddInvolutiveFLeAxiom → FLeLanguage.FinEquation
  | .supComm => ⟨2, FLeTerm.sup (.var 0) (.var 1), FLeTerm.sup (.var 1) (.var 0)⟩
  | .supAssoc => ⟨3, FLeTerm.sup (FLeTerm.sup (.var 0) (.var 1)) (.var 2),
      FLeTerm.sup (.var 0) (FLeTerm.sup (.var 1) (.var 2))⟩
  | .supInfAbsorb => ⟨2, FLeTerm.sup (.var 0) (FLeTerm.inf (.var 0) (.var 1)), .var 0⟩
  | .infComm => ⟨2, FLeTerm.inf (.var 0) (.var 1), FLeTerm.inf (.var 1) (.var 0)⟩
  | .infAssoc => ⟨3, FLeTerm.inf (FLeTerm.inf (.var 0) (.var 1)) (.var 2),
      FLeTerm.inf (.var 0) (FLeTerm.inf (.var 1) (.var 2))⟩
  | .infSupAbsorb => ⟨2, FLeTerm.inf (.var 0) (FLeTerm.sup (.var 0) (.var 1)), .var 0⟩
  | .mulAssoc => ⟨3, FLeTerm.mul (FLeTerm.mul (.var 0) (.var 1)) (.var 2),
      FLeTerm.mul (.var 0) (FLeTerm.mul (.var 1) (.var 2))⟩
  | .mulComm => ⟨2, FLeTerm.mul (.var 0) (.var 1), FLeTerm.mul (.var 1) (.var 0)⟩
  | .oneMul => ⟨1, FLeTerm.mul FLeTerm.one (.var 0), .var 0⟩
  | .resAdj1 => ⟨3, FLeTerm.sup (FLeTerm.mul (.var 0)
      (FLeTerm.inf (FLeTerm.himp (.var 0) (.var 2)) (.var 1))) (.var 2), .var 2⟩
  | .resAdj2 => ⟨3, FLeTerm.inf (.var 1) (FLeTerm.himp (.var 0)
      (FLeTerm.sup (FLeTerm.mul (.var 0) (.var 1)) (.var 2))), .var 1⟩
  | .involutive => ⟨1, FLeTerm.resCompl (FLeTerm.resCompl (.var 0)), .var 0⟩
  | .odd => ⟨0, FLeTerm.falsum, FLeTerm.one⟩

/-- Lattice equations extracted from `OddInvolutiveFLeAxiom.toFinEquation`. -/
theorem OddInvolutiveFLeAxiom.toFinEquation_supComm :
    OddInvolutiveFLeAxiom.toFinEquation .supComm =
      ⟨2, FLeTerm.sup (.var 0) (.var 1), FLeTerm.sup (.var 1) (.var 0)⟩ := rfl
theorem OddInvolutiveFLeAxiom.toFinEquation_supAssoc :
    OddInvolutiveFLeAxiom.toFinEquation .supAssoc =
      ⟨3, FLeTerm.sup (FLeTerm.sup (.var 0) (.var 1)) (.var 2),
        FLeTerm.sup (.var 0) (FLeTerm.sup (.var 1) (.var 2))⟩ := rfl
theorem OddInvolutiveFLeAxiom.toFinEquation_supInfAbsorb :
    OddInvolutiveFLeAxiom.toFinEquation .supInfAbsorb =
      ⟨2, FLeTerm.sup (.var 0) (FLeTerm.inf (.var 0) (.var 1)), .var 0⟩ := rfl
theorem OddInvolutiveFLeAxiom.toFinEquation_infComm :
    OddInvolutiveFLeAxiom.toFinEquation .infComm =
      ⟨2, FLeTerm.inf (.var 0) (.var 1), FLeTerm.inf (.var 1) (.var 0)⟩ := rfl
theorem OddInvolutiveFLeAxiom.toFinEquation_infAssoc :
    OddInvolutiveFLeAxiom.toFinEquation .infAssoc =
      ⟨3, FLeTerm.inf (FLeTerm.inf (.var 0) (.var 1)) (.var 2),
        FLeTerm.inf (.var 0) (FLeTerm.inf (.var 1) (.var 2))⟩ := rfl
theorem OddInvolutiveFLeAxiom.toFinEquation_infSupAbsorb :
    OddInvolutiveFLeAxiom.toFinEquation .infSupAbsorb =
      ⟨2, FLeTerm.inf (.var 0) (FLeTerm.sup (.var 0) (.var 1)), .var 0⟩ := rfl

/-- The variety $\mathfrak{I}_0$ of odd involutive $\mathrm{FL}_e$-algebras. -/
def oddInvolutiveFLeVariety : FLeLanguage.Variety := ⟨Set.range OddInvolutiveFLeAxiom.toFinEquation⟩
/-- Definitional equality for `oddInvolutiveFLeVariety`. -/
theorem oddInvolutiveFLeVariety_def :
    oddInvolutiveFLeVariety = ⟨Set.range OddInvolutiveFLeAxiom.toFinEquation⟩ := rfl
/-- The prelinearity equation `((x ⇨ y) ⊓ 1) ⊔ ((y ⇨ x) ⊓ 1) = 1`. -/
def prelinearityEquation : FLeLanguage.FinEquation :=
  ⟨2, FLeTerm.sup (FLeTerm.inf (FLeTerm.himp (.var 0) (.var 1)) FLeTerm.one)
      (FLeTerm.inf (FLeTerm.himp (.var 1) (.var 0)) FLeTerm.one), FLeTerm.one⟩
/-- Definitional unfolding of `prelinearityEquation`. -/
theorem prelinearityEquation_def : prelinearityEquation =
    ⟨2, FLeTerm.sup (FLeTerm.inf (FLeTerm.himp (.var 0) (.var 1)) FLeTerm.one)
        (FLeTerm.inf (FLeTerm.himp (.var 1) (.var 0)) FLeTerm.one), FLeTerm.one⟩ := rfl
/-- The semilinear variety $\mathfrak{I}^{\mathfrak{sl}}_0$. -/
def semilinearOddInvolutiveFLeVariety : FLeLanguage.Variety :=
  ⟨insert prelinearityEquation oddInvolutiveFLeVariety.equations⟩
/-- Definitional equality for `semilinearOddInvolutiveFLeVariety`. -/
theorem semilinearOddInvolutiveFLeVariety_def : semilinearOddInvolutiveFLeVariety =
    ⟨insert prelinearityEquation oddInvolutiveFLeVariety.equations⟩ := rfl
/-- The idempotent-symmetry equation `(x ⇨ x)' * (x ⇨ x)' = (x ⇨ x)'`. -/
def idempSymmEquation : FLeLanguage.FinEquation :=
  ⟨1, FLeTerm.mul (FLeTerm.resCompl (FLeTerm.himp (.var 0) (.var 0)))
      (FLeTerm.resCompl (FLeTerm.himp (.var 0) (.var 0))),
    FLeTerm.resCompl (FLeTerm.himp (.var 0) (.var 0))⟩
/-- Definitional unfolding of `idempSymmEquation`. -/
theorem idempSymmEquation_def : idempSymmEquation =
    ⟨1, FLeTerm.mul (FLeTerm.resCompl (FLeTerm.himp (.var 0) (.var 0)))
        (FLeTerm.resCompl (FLeTerm.himp (.var 0) (.var 0))),
      FLeTerm.resCompl (FLeTerm.himp (.var 0) (.var 0))⟩ := rfl
/-- The idempotent-symmetric semilinear variety
$\mathfrak{I}^{\mathfrak{sl}}_{0,\mathfrak{symm}}$. -/
def idempSymmSemilinearOddInvolutiveFLeVariety : FLeLanguage.Variety :=
  ⟨insert idempSymmEquation semilinearOddInvolutiveFLeVariety.equations⟩
/-- Definitional equality for `idempSymmSemilinearOddInvolutiveFLeVariety`. -/
theorem idempSymmSemilinearOddInvolutiveFLeVariety_def :
    idempSymmSemilinearOddInvolutiveFLeVariety =
      ⟨insert idempSymmEquation semilinearOddInvolutiveFLeVariety.equations⟩ := rfl
/-- Lift an `FLeLanguage`-equation to `BoundedFLeLanguage`. -/
def liftFLeEquation (e : FLeLanguage.FinEquation) : BoundedFLeLanguage.FinEquation :=
  ⟨e.1, BoundedFLeTerm.ofFLe e.2.1, BoundedFLeTerm.ofFLe e.2.2⟩
/-- Definitional unfolding of `liftFLeEquation`. -/
theorem liftFLeEquation_def (e : FLeLanguage.FinEquation) :
    liftFLeEquation e = ⟨e.1, BoundedFLeTerm.ofFLe e.2.1, BoundedFLeTerm.ofFLe e.2.2⟩ := rfl
/-- Bottom lattice axiom `⊥ ⊔ x = x`. -/
def botSupEquation : BoundedFLeLanguage.FinEquation :=
  ⟨1, Functions.apply₂ BoundedFLeFunc.sup BoundedFLeTerm.bot (.var 0), .var 0⟩
/-- Top lattice axiom `x ⊔ ⊤ = ⊤`. -/
def supTopEquation : BoundedFLeLanguage.FinEquation :=
  ⟨1, Functions.apply₂ BoundedFLeFunc.sup (.var 0) BoundedFLeTerm.top, BoundedFLeTerm.top⟩
/-- The variety of bounded odd involutive $\mathrm{FL}_e$-algebras. -/
def boundedOddInvolutiveFLeVariety : BoundedFLeLanguage.Variety :=
  ⟨insert botSupEquation (insert supTopEquation
    (liftFLeEquation '' oddInvolutiveFLeVariety.equations))⟩
/-- The variety $\mathbf{IUL}^{fp}$ of bounded semilinear odd involutive
$\mathrm{FL}_e$-algebras. -/
def iulFpVariety : BoundedFLeLanguage.Variety :=
  ⟨insert (liftFLeEquation prelinearityEquation) boundedOddInvolutiveFLeVariety.equations⟩
/-- Definitional equality for `iulFpVariety`. -/
theorem iulFpVariety_def : iulFpVariety =
    ⟨insert (liftFLeEquation prelinearityEquation)
      boundedOddInvolutiveFLeVariety.equations⟩ := rfl
/-- An $\mathbf{IUL}^{fp}$-chain: a nontrivial bounded odd involutive $\mathrm{FL}_e$-chain. -/
def IsIULfpChain (M : Type*) [BoundedFLeAlgebra M] : Prop :=
  Nontrivial M ∧ IsInvolutiveFLe M ∧ IsOddFLe M ∧ IsLinearFLe M
/-- Unfolding lemma for `IsIULfpChain`. -/
@[simp, grind =] theorem isIULfpChain_iff {M : Type*} [BoundedFLeAlgebra M] :
    IsIULfpChain M ↔ Nontrivial M ∧ IsInvolutiveFLe M ∧ IsOddFLe M ∧ IsLinearFLe M := Iff.rfl

/-- Extract a `Lattice M` from `supOp, infOp` satisfying the six lattice axioms. -/
@[instance_reducible]
def latticeOfAxioms {M : Type*} (supOp infOp : M → M → M)
    (hSupComm : ∀ x y, supOp x y = supOp y x)
    (hSupAssoc : ∀ x y z, supOp (supOp x y) z = supOp x (supOp y z))
    (hSupInf : ∀ x y, supOp x (infOp x y) = x) (hInfComm : ∀ x y, infOp x y = infOp y x)
    (hInfAssoc : ∀ x y z, infOp (infOp x y) z = infOp x (infOp y z))
    (hInfSup : ∀ x y, infOp x (supOp x y) = x) : Lattice M :=
  have hInfIdem (x : M) : infOp x x = x := by
    have h1 := hSupInf x x; have h2 := hInfSup x (infOp x x); rwa [h1] at h2
  have hSupIdem (x : M) : supOp x x = x := by
    have h1 := hInfSup x x; have h2 := hSupInf x (supOp x x); rwa [h1] at h2
  have hIff (x y : M) : supOp x y = y ↔ infOp x y = x :=
    ⟨fun h ↦ by rw [← h, hInfSup], fun h ↦ by rw [← h, hSupComm, hInfComm, hSupInf]⟩
  { sup := supOp, inf := infOp, le x y := supOp x y = y
    lt x y := supOp x y = y ∧ ¬ supOp y x = x, le_refl := hSupIdem
    le_trans x y z hxy hyz := by rw [← hyz, ← hSupAssoc, hxy, hyz]
    lt_iff_le_not_ge _ _ := Iff.rfl, le_antisymm _ _ hxy hyx := by rw [← hyx, hSupComm, hxy]
    le_sup_left a b := by rw [← hSupAssoc, hSupIdem]
    le_sup_right a b := by
      calc supOp b (supOp a b) = supOp b (supOp b a) := by rw [hSupComm a b]
        _ = supOp (supOp b b) a := (hSupAssoc b b a).symm
        _ = supOp b a := by rw [hSupIdem]
        _ = supOp a b := hSupComm b a
    sup_le a b c hxz hyz := by rw [hSupAssoc, hyz, hxz]
    inf_le_left _ _ := by rw [hSupComm, hSupInf]
    inf_le_right _ _ := by rw [hSupComm, hInfComm, hSupInf]
    le_inf _ _ _ hxy hxz := by rw [hIff, ← hInfAssoc, (hIff _ _).mp hxy, (hIff _ _).mp hxz] }

/-- Construct an `FLeAlgebra M` from `[FLeLanguage.Structure M]` modeling
`oddInvolutiveFLeVariety`. -/
@[instance_reducible]
noncomputable def fleAlgebraOfModels (M : Type*) [FLeLanguage.Structure M]
    (hM : oddInvolutiveFLeVariety.Models M) : FLeAlgebra M :=
  let supOp (x y : M) : M := Structure.funMap (L := FLeLanguage) .sup ![x, y]
  let infOp (x y : M) : M := Structure.funMap (L := FLeLanguage) .inf ![x, y]
  let mulOp (x y : M) : M := Structure.funMap (L := FLeLanguage) .mul ![x, y]
  let himpOp (x y : M) : M := Structure.funMap (L := FLeLanguage) .himp ![x, y]
  let oneVal : M := Structure.funMap (L := FLeLanguage) .one (![] : Fin 0 → M)
  let falsumVal : M := Structure.funMap (L := FLeLanguage) .falsum (![] : Fin 0 → M)
  have hax (ax : OddInvolutiveFLeAxiom) (v : Fin ax.toFinEquation.1 → M) :
      ax.toFinEquation.2.1.realize v = ax.toFinEquation.2.2.realize v :=
    satisfiesEquation_iff.mp (hM ax.toFinEquation ⟨ax, rfl⟩) v
  let lat : Lattice M := latticeOfAxioms supOp infOp
    (fun a b ↦ by
      have h := hax .supComm ![a, b]; dsimp only [OddInvolutiveFLeAxiom.toFinEquation] at h
      simpa [supOp, FLeTerm.sup] using h)
    (fun a b c ↦ by
      have h := hax .supAssoc ![a, b, c]; dsimp only [OddInvolutiveFLeAxiom.toFinEquation] at h
      simpa [supOp, FLeTerm.sup] using h)
    (fun a b ↦ by
      have h := hax .supInfAbsorb ![a, b]; dsimp only [OddInvolutiveFLeAxiom.toFinEquation] at h
      simpa [supOp, infOp, FLeTerm.sup, FLeTerm.inf] using h)
    (fun a b ↦ by
      have h := hax .infComm ![a, b]; dsimp only [OddInvolutiveFLeAxiom.toFinEquation] at h
      simpa [infOp, FLeTerm.inf] using h)
    (fun a b c ↦ by
      have h := hax .infAssoc ![a, b, c]; dsimp only [OddInvolutiveFLeAxiom.toFinEquation] at h
      simpa [infOp, FLeTerm.inf] using h)
    (fun a b ↦ by
      have h := hax .infSupAbsorb ![a, b]; dsimp only [OddInvolutiveFLeAxiom.toFinEquation] at h
      simpa [supOp, infOp, FLeTerm.sup, FLeTerm.inf] using h)
  let cm : CommMonoid M :=
    { mul := mulOp, one := oneVal
      mul_assoc a b c := by
        change mulOp (mulOp a b) c = mulOp a (mulOp b c)
        have h := hax .mulAssoc ![a, b, c]; dsimp only [OddInvolutiveFLeAxiom.toFinEquation] at h
        simpa [mulOp, FLeTerm.mul] using h
      one_mul a := by
        change mulOp oneVal a = a
        have h := hax .oneMul ![a]; dsimp only [OddInvolutiveFLeAxiom.toFinEquation] at h
        simpa [mulOp, FLeTerm.mul, FLeTerm.one,
          ← @funMap_eq_coe_constants FLeLanguage M _ FLeFunc.one (![] : Fin 0 → M)] using h
      mul_comm a b := by
        change mulOp a b = mulOp b a
        have h := hax .mulComm ![a, b]; dsimp only [OddInvolutiveFLeAxiom.toFinEquation] at h
        simpa [mulOp, FLeTerm.mul] using h
      mul_one a := by
        change mulOp a oneVal = a
        have hc := hax .mulComm ![a, oneVal]; have ho := hax .oneMul ![a]
        dsimp only [OddInvolutiveFLeAxiom.toFinEquation] at hc ho
        simp only [FLeTerm.mul, FLeTerm.one, Term.realize_functions_apply₂, Term.realize_constants,
          Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one,
          ← @funMap_eq_coe_constants FLeLanguage M _ FLeFunc.one (![] : Fin 0 → M)] at hc ho
        exact hc.trans ho }
  let h1 : ∀ a b c : M, mulOp a (infOp (himpOp a c) b) ≤ c :=
    fun a b c ↦ by
      change supOp (mulOp a (infOp (himpOp a c) b)) c = c
      have h := hax .resAdj1 ![a, b, c]; dsimp only [OddInvolutiveFLeAxiom.toFinEquation] at h
      simpa [supOp, mulOp, infOp, himpOp, FLeTerm.sup, FLeTerm.mul, FLeTerm.inf, FLeTerm.himp]
        using h
  let h2 : ∀ a b c : M, b ≤ himpOp a (supOp (mulOp a b) c) := fun a b c ↦ by
    have hinf : infOp b (himpOp a (supOp (mulOp a b) c)) = b := by
      have h := hax .resAdj2 ![a, b, c]; dsimp only [OddInvolutiveFLeAxiom.toFinEquation] at h
      simpa [supOp, mulOp, infOp, himpOp, FLeTerm.inf, FLeTerm.himp, FLeTerm.sup, FLeTerm.mul]
        using h
    exact (@inf_eq_left M lat.toSemilatticeInf _ _).mp hinf
  let h3 : ∀ a b c : M, mulOp (infOp (himpOp b c) a) b ≤ c :=
    fun a b c ↦ by
      have hmc : mulOp (infOp (himpOp b c) a) b = mulOp b (infOp (himpOp b c) a) :=
        cm.mul_comm _ _
      rw [hmc]; exact h1 b a c
  let h4 : ∀ a b c : M, a ≤ himpOp b (supOp (mulOp a b) c) := fun a b c ↦ by
    have hmc : mulOp a b = mulOp b a := cm.mul_comm a b
    rw [hmc]; exact h2 b a c
  { toLattice := lat, toCommMonoid := cm, himp := himpOp, falsum := falsumVal
    mul_le_iff_le_himp {x y z} := ((@ResiduatedLattice.residuation_iff_equational M lat
      cm.toMonoid himpOp (flip himpOp)).mpr ⟨h1, h2, h3, h4⟩ x y z).1 }

/-- Compatibility instance linking `fleAlgebraOfModels` back to the ambient structure. -/
@[reducible]
noncomputable def compatibleFLeOfModels (M : Type*) [s : FLeLanguage.Structure M]
    (hM : oddInvolutiveFLeVariety.Models M) : @CompatibleFLe M (fleAlgebraOfModels M hM) :=
  let _ := fleAlgebraOfModels M hM
  { toStructure := s, funMap_sup _ _ := rfl, funMap_inf _ _ := rfl, funMap_mul _ _ := rfl,
    funMap_himp _ _ := rfl, funMap_one := rfl, funMap_falsum := rfl }

/-- A structure modeling `oddInvolutiveFLeVariety` satisfies `IsInvolutiveFLe` and `IsOddFLe`. -/
theorem isInvolutive_and_isOdd_of_models (M : Type*) [FLeLanguage.Structure M]
    (hM : oddInvolutiveFLeVariety.Models M) :
    let _ := fleAlgebraOfModels M hM
    IsInvolutiveFLe M ∧ IsOddFLe M := by
  dsimp only
  let _ := fleAlgebraOfModels M hM
  let _ := compatibleFLeOfModels M hM
  refine ⟨⟨fun x ↦ ?_⟩, isOddFLe_iff_falsum_eq_one.mpr ?_⟩
  · have h := satisfiesEquation_iff.mp
      (hM OddInvolutiveFLeAxiom.involutive.toFinEquation ⟨.involutive, rfl⟩) ![x]
    simpa [OddInvolutiveFLeAxiom.toFinEquation] using h
  · have h := satisfiesEquation_iff.mp
      (hM OddInvolutiveFLeAxiom.odd.toFinEquation ⟨.odd, rfl⟩) Fin.elim0
    simpa [OddInvolutiveFLeAxiom.toFinEquation] using h

/-- An `[FLeAlgebra M]` with `[CompatibleFLe M]` models `oddInvolutiveFLeVariety` iff it is
involutive and odd. -/
theorem mem_oddInvolutiveFLeVariety_iff {M : Type*} [FLeAlgebra M] [CompatibleFLe M] :
    oddInvolutiveFLeVariety.Models M ↔ IsInvolutiveFLe M ∧ IsOddFLe M := by
  refine ⟨fun hM ↦ ⟨⟨fun x ↦ ?_⟩, isOddFLe_iff_falsum_eq_one.mpr ?_⟩, fun ⟨hinv, hodd⟩ e he ↦ ?_⟩
  · simpa [OddInvolutiveFLeAxiom.toFinEquation] using satisfiesEquation_iff.mp
      (hM OddInvolutiveFLeAxiom.involutive.toFinEquation ⟨.involutive, rfl⟩) ![x]
  · simpa [OddInvolutiveFLeAxiom.toFinEquation] using satisfiesEquation_iff.mp
      (hM OddInvolutiveFLeAxiom.odd.toFinEquation ⟨.odd, rfl⟩) Fin.elim0
  · rcases he with ⟨ax, rfl⟩
    cases ax <;> rw [OddInvolutiveFLeAxiom.toFinEquation, satisfiesEquation_iff] <;> intro v
    · simp [sup_comm]
    · simp [sup_assoc]
    · simp
    · simp [inf_comm]
    · simp [inf_assoc]
    · simp
    · simp [mul_assoc]
    · simp [mul_comm]
    · simp
    · simp only [realize_fleSup, realize_fleMul, realize_fleInf, realize_fleHimp, Term.realize_var]
      exact sup_eq_right.mpr ((ResiduatedLattice.mul_mono le_rfl inf_le_left).trans
        (CommResiduatedLattice.mul_himp_le _ _))
    · simp only [realize_fleInf, Term.realize_var, realize_fleHimp, realize_fleSup, realize_fleMul]
      exact inf_eq_left.mpr (CommResiduatedLattice.mul_le_iff_le_himp.mp le_sup_left)
    · simp [resCompl_resCompl]
    · simp

/-- Characterization of models of `semilinearOddInvolutiveFLeVariety`. -/
theorem mem_semilinearOddInvolutiveFLeVariety_iff {M : Type*} [FLeAlgebra M] [CompatibleFLe M] :
    semilinearOddInvolutiveFLeVariety.Models M ↔ IsInvolutiveFLe M ∧ IsOddFLe M ∧
      ∀ x y : M, ((x ⇨ y) ⊓ 1) ⊔ ((y ⇨ x) ⊓ 1) = 1 := by
  rw [semilinearOddInvolutiveFLeVariety_def, Variety.models_iff]
  refine ⟨fun h ↦ ?_, fun ⟨hinv, hodd, hpre⟩ e he ↦ ?_⟩
  · obtain ⟨h1, h2⟩ :=
      mem_oddInvolutiveFLeVariety_iff.mp fun e he ↦ h e (Set.mem_insert_of_mem _ he)
    refine ⟨h1, h2, fun x y ↦ ?_⟩
    have hp := satisfiesEquation_iff.mp (h prelinearityEquation (Set.mem_insert _ _)) ![x, y]
    simpa [prelinearityEquation] using hp
  · rcases he with rfl | he
    · rw [prelinearityEquation, satisfiesEquation_iff]; intro v; simp [hpre]
    · exact (mem_oddInvolutiveFLeVariety_iff.mpr ⟨hinv, hodd⟩) e he

/-- Every linearly ordered odd involutive $\mathrm{FL}_e$-algebra models
`semilinearOddInvolutiveFLeVariety`. -/
theorem models_semilinear_of_isLinear {M : Type*} [FLeAlgebra M] [CompatibleFLe M]
    [IsInvolutiveFLe M] [IsOddFLe M] [IsLinearFLe M] :
    semilinearOddInvolutiveFLeVariety.Models M := by
  rw [mem_semilinearOddInvolutiveFLeVariety_iff]
  refine ⟨inferInstance, inferInstance, fun x y ↦ ?_⟩
  rcases linearFLe_le_total x y with hxy | hyx
  · rw [inf_eq_right.mpr (CommResiduatedLattice.one_le_himp_iff.mpr hxy), sup_eq_left]
    exact inf_le_right
  · rw [inf_eq_right.mpr (CommResiduatedLattice.one_le_himp_iff.mpr hyx), sup_eq_right]
    exact inf_le_right

/-- Construct a `BoundedFLeAlgebra M` from `[BoundedFLeLanguage.Structure M]` modeling
`boundedOddInvolutiveFLeVariety`. -/
@[instance_reducible]
noncomputable def boundedFLeAlgebraOfModels (M : Type*) [s : BoundedFLeLanguage.Structure M]
    (hM : boundedOddInvolutiveFLeVariety.Models M) : BoundedFLeAlgebra M :=
  let _ := fleToBoundedLHom.reduct M
  have hodd : oddInvolutiveFLeVariety.Models M := fun e he ↦ by
    have h1 := hM (liftFLeEquation e) (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
      (Set.mem_image_of_mem _ he)))
    simpa [liftFLeEquation, BoundedFLeTerm.ofFLe, satisfiesEquation_iff, LHom.realize_onTerm]
      using h1
  let fa := fleAlgebraOfModels M hodd
  let botVal : M := s.funMap .bot (![] : Fin 0 → M)
  let topVal : M := s.funMap .top (![] : Fin 0 → M)
  { toFLeAlgebra := fa, bot := botVal, top := topVal
    bot_le x := (@sup_eq_right M fa.toSemilatticeSup botVal x).mp <| by
      have hb := satisfiesEquation_iff.mp (hM botSupEquation (Set.mem_insert _ _)) ![x]
      change s.funMap .sup ![botVal, x] = x
      simpa [botSupEquation, BoundedFLeTerm.bot,
        ← @funMap_eq_coe_constants BoundedFLeLanguage M s .bot (![] : Fin 0 → M)] using hb
    le_top x := (@sup_eq_right M fa.toSemilatticeSup x topVal).mp <| by
      have ht := satisfiesEquation_iff.mp
        (hM supTopEquation (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) ![x]
      change s.funMap .sup ![x, topVal] = topVal
      simpa [supTopEquation, BoundedFLeTerm.top,
        ← @funMap_eq_coe_constants BoundedFLeLanguage M s .top (![] : Fin 0 → M)] using ht }

/-- Compatibility instance linking `boundedFLeAlgebraOfModels` back to the ambient structure. -/
@[reducible]
noncomputable def compatibleBoundedFLeOfModels (M : Type*) [s : BoundedFLeLanguage.Structure M]
    (hM : boundedOddInvolutiveFLeVariety.Models M) :
    @CompatibleBoundedFLe M (boundedFLeAlgebraOfModels M hM) :=
  let _ := boundedFLeAlgebraOfModels M hM
  { toStructure := s, funMap_sup _ _ := rfl, funMap_inf _ _ := rfl, funMap_mul _ _ := rfl,
    funMap_himp _ _ := rfl, funMap_one := rfl, funMap_falsum := rfl,
    funMap_bot := rfl, funMap_top := rfl }

/-- Every $\mathbf{IUL}^{fp}$-chain with `[CompatibleBoundedFLe M]` models `iulFpVariety`. -/
theorem models_iulFpVariety_of_isIULfpChain {M : Type*} [BoundedFLeAlgebra M]
    [CompatibleBoundedFLe M] (hM : IsIULfpChain M) : iulFpVariety.Models M := by
  let _ := compatibleFLeOfCompatibleBoundedFLe M
  have : IsInvolutiveFLe M := hM.2.1; have : IsOddFLe M := hM.2.2.1
  have : IsLinearFLe M := hM.2.2.2
  have hsl : semilinearOddInvolutiveFLeVariety.Models M := models_semilinear_of_isLinear
  intro e he
  rcases he with rfl | rfl | rfl | ⟨e₀, he₀, rfl⟩
  · simpa [liftFLeEquation, BoundedFLeTerm.ofFLe, satisfiesEquation_iff, LHom.realize_onTerm] using
      hsl prelinearityEquation (Set.mem_insert _ _)
  · rw [botSupEquation, satisfiesEquation_iff]; intro v
    simp only [BoundedFLeTerm.bot, Term.realize_functions_apply₂, Term.realize_constants,
      Term.realize_var, CompatibleBoundedFLe.funMap_sup,
      ← @funMap_eq_coe_constants BoundedFLeLanguage M _ .bot (![] : Fin 0 → M),
      CompatibleBoundedFLe.funMap_bot]
    exact sup_eq_right.mpr bot_le
  · rw [supTopEquation, satisfiesEquation_iff]; intro v
    simp only [BoundedFLeTerm.top, Term.realize_functions_apply₂, Term.realize_constants,
      Term.realize_var, CompatibleBoundedFLe.funMap_sup,
      ← @funMap_eq_coe_constants BoundedFLeLanguage M _ .top (![] : Fin 0 → M),
      CompatibleBoundedFLe.funMap_top]
    exact sup_eq_right.mpr le_top
  · simpa [liftFLeEquation, BoundedFLeTerm.ofFLe, satisfiesEquation_iff, LHom.realize_onTerm] using
      hsl e₀ (Set.mem_insert_of_mem _ he₀)

end EquationalVarieties

end Papers.arxiv_2312_05845
