module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Corradetti, David Chester,
   Raymond Aschheim, and Klee Irwin, "Three Fibonacci-Chain Aperiodic Algebras", arXiv:2302.04044
   (DOI: 10.2989/16073606.2023.2178984), https://arxiv.org/abs/2302.04044. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.FibonacciWord
public import PaperLib.LinearAlgebra.TensorProduct.StructureConstant
public import PaperLib.NumberTheory.DiophantineApproximation.GoldenRatioExpansion.FibonacciModelSet
public import Mathlib.Algebra.Jordan.Basic
public import Mathlib.Algebra.Lie.Semisimple.Basic
public import TauCeti.Algebra.Lie.Cochain
public import TauCeti.Algebra.Lie.Extension.Basic

/-!
# Shared Carriers and Core Definitions for `arXiv:2302.04044`

Core definitions, canonical carrier recalls, and algebraic structures for Daniele Corradetti,
David Chester, Raymond Aschheim, and Klee Irwin, *Three Fibonacci-Chain Aperiodic Algebras*
(`arXiv:2302.04044`, `Final-3.2-Aperiodic-Algebras.tex`).
-/

namespace Papers.arxiv_2302_04044

public section

open PaperLib

/-- Two-letter alphabet `{A, B}` of the Fibonacci substitution chain. -/
inductive FibSymbol : Type
  | A : FibSymbol
  | B : FibSymbol
  deriving DecidableEq, Repr

/-- Letter `A` of the Fibonacci substitution alphabet. -/
abbrev fibA : FibSymbol := FibSymbol.A

/-- Letter `B` of the Fibonacci substitution alphabet. -/
abbrev fibB : FibSymbol := FibSymbol.B

/-- Boolean encoding sending `FibSymbol.A ↦ false` and `FibSymbol.B ↦ true`. -/
@[expose] def fibSymbolToBool : FibSymbol → Bool
  | .A => false
  | .B => true

/-- Decoding `Bool` back to `FibSymbol`. -/
@[expose] def fibSymbolOfBool : Bool → FibSymbol
  | false => .A
  | true => .B

/-- Canonical equivalence `FibSymbol ≃ Bool`. -/
@[expose] def fibSymbolEquivBool : FibSymbol ≃ Bool where
  toFun := fibSymbolToBool
  invFun := fibSymbolOfBool
  left_inv s := by cases s <;> rfl
  right_inv b := by cases b <;> rfl

instance instFintypeFibSymbol : Fintype FibSymbol :=
  Fintype.ofEquiv Bool fibSymbolEquivBool.symm

/-- Fibonacci substitution rule `A ↦ [A, B]`, `B ↦ [A]`. -/
@[expose] def fibSubst : FibSymbol → List FibSymbol
  | .A => [.A, .B]
  | .B => [.A]

/-- Finite Fibonacci chain $S_k$ with $S_0 = [B]$ and
$S_{k+1} = \mathrm{flatMap}(\mathrm{fibSubst}, S_k)$. -/
@[expose] def fibChain : ℕ → List FibSymbol
  | 0 => [.B]
  | k + 1 => (fibChain k).flatMap fibSubst

/-- Number of occurrences of `fibA` (`A`) in a word `w : List FibSymbol`. -/
@[expose] def countA (w : List FibSymbol) : ℕ := w.count fibA

/-- Number of occurrences of `fibB` (`B`) in a word `w : List FibSymbol`. -/
@[expose] def countB (w : List FibSymbol) : ℕ := w.count fibB

/-- The Dirichlet ring $\mathbb{Z}[\tau] = \mathbb{Z} + \tau\mathbb{Z}$. -/
abbrev DirichletInt := GoldenRatioExpansion.DirichletInt
/-- Distinguished generator $\tau \in \mathbb{Z}[\tau]$. -/
abbrev dirichletTau := GoldenRatioExpansion.dirichletTau
/-- Canonical ring embedding `DirichletInt →+* ℝ`. -/
noncomputable abbrev dirichletToReal := GoldenRatioExpansion.dirichletToReal
/-- Galois conjugation star involution on `DirichletInt`. -/
abbrev dirichletStar := GoldenRatioExpansion.dirichletStar
/-- Fibonacci cut-and-project model set $\mathcal{F}(\Omega)$. -/
abbrev fibModelSet := GoldenRatioExpansion.fibModelSet
/-- Characteristic indicator $\chi_\Omega : \mathbb{R} \to \mathbb{Z}$. -/
noncomputable abbrev fibChi := GoldenRatioExpansion.fibChi
/-- Explicit floor parametrization $\mathcal{F}_{\alpha,\beta}(m)$. -/
noncomputable abbrev fibExplicit := GoldenRatioExpansion.fibExplicit
/-- Explicit bijection `ℤ ≃ fibModelSet (Set.Ioc (-1 + α + β) (α + β))`. -/
noncomputable abbrev fibExplicitEquiv := GoldenRatioExpansion.fibExplicitEquiv
/-- Quasiaddition $n \vdash m = \tau^2 n - \tau m$ on `DirichletInt`. -/
abbrev dirichletQuasiAdd := GoldenRatioExpansion.dirichletQuasiAdd
/-- Quasiaddition $x \vdash y = \varphi^2 x - \varphi y$ on `ℝ`. -/
noncomputable abbrev realQuasiAdd := GoldenRatioExpansion.realQuasiAdd

/-- Free $R$-module spanned by generators $\{L_x\}_{x \in \mathcal{F}(\Omega)}$. -/
@[ext] structure QuasicrystalLie (R : Type*) (Ω : Set ℝ) [Zero R] where
  /-- Underlying finitely supported coefficient function on `fibModelSet Ω`. -/
  toFinsupp : fibModelSet Ω →₀ R

namespace QuasicrystalLie
/-- Wrap `f : fibModelSet Ω →₀ R` into `QuasicrystalLie R Ω`. -/
abbrev ofFinsupp {R : Type*} {Ω : Set ℝ} [Zero R] (f : fibModelSet Ω →₀ R) :
    QuasicrystalLie R Ω := ⟨f⟩
instance instZero {R : Type*} {Ω : Set ℝ} [Zero R] : Zero (QuasicrystalLie R Ω) := ⟨⟨0⟩⟩
instance instInhabited {R : Type*} {Ω : Set ℝ} [Zero R] : Inhabited (QuasicrystalLie R Ω) := ⟨0⟩
noncomputable instance instAdd {R : Type*} {Ω : Set ℝ} [AddCommGroup R] :
    Add (QuasicrystalLie R Ω) := ⟨fun u v ↦ ⟨u.toFinsupp + v.toFinsupp⟩⟩
noncomputable instance instNeg {R : Type*} {Ω : Set ℝ} [AddCommGroup R] :
    Neg (QuasicrystalLie R Ω) := ⟨fun u ↦ ⟨-u.toFinsupp⟩⟩
noncomputable instance instSub {R : Type*} {Ω : Set ℝ} [AddCommGroup R] :
    Sub (QuasicrystalLie R Ω) := ⟨fun u v ↦ ⟨u.toFinsupp - v.toFinsupp⟩⟩
noncomputable instance instSMul {M R : Type*} {Ω : Set ℝ} [Zero R] [SMulZeroClass M R] :
    SMul M (QuasicrystalLie R Ω) := ⟨fun c u ↦ ⟨c • u.toFinsupp⟩⟩
noncomputable instance instAddCommGroup {R : Type*} {Ω : Set ℝ} [AddCommGroup R] :
    AddCommGroup (QuasicrystalLie R Ω) :=
  fast_instance% Function.Injective.addCommGroup toFinsupp (fun _ _ h ↦ QuasicrystalLie.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
noncomputable instance instModule {S R : Type*} {Ω : Set ℝ} [Semiring S] [AddCommGroup R]
    [Module S R] : Module S (QuasicrystalLie R Ω) :=
  fast_instance% Function.Injective.module S ⟨⟨toFinsupp, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ h ↦ QuasicrystalLie.ext h) (fun _ _ ↦ rfl)
/-- Canonical $R$-linear equivalence `(fibModelSet Ω →₀ R) ≃ₗ[R] QuasicrystalLie R Ω`. -/
@[expose] noncomputable def ofFinsuppLinearEquiv (R : Type*) (Ω : Set ℝ) [Ring R] :
    (fibModelSet Ω →₀ R) ≃ₗ[R] QuasicrystalLie R Ω where
  toFun := ofFinsupp; invFun := toFinsupp; left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl
/-- Forward application of `QuasicrystalLie.ofFinsuppLinearEquiv`. -/
@[simp, grind =] theorem ofFinsuppLinearEquiv_apply {R : Type*} {Ω : Set ℝ} [Ring R]
    (f : fibModelSet Ω →₀ R) : ofFinsuppLinearEquiv R Ω f = ofFinsupp f := rfl
/-- Inverse application of `QuasicrystalLie.ofFinsuppLinearEquiv`. -/
@[simp, grind =] theorem ofFinsuppLinearEquiv_symm_apply {R : Type*} {Ω : Set ℝ} [Ring R]
    (u : QuasicrystalLie R Ω) : (ofFinsuppLinearEquiv R Ω).symm u = u.toFinsupp := rfl
/-- Distinguished basis generator $L_x$ for $x \in \mathcal{F}(\Omega)$. -/
@[expose] noncomputable def gen {R : Type*} {Ω : Set ℝ} [Zero R] [One R]
    (x : fibModelSet Ω) : QuasicrystalLie R Ω := ofFinsupp (Finsupp.single x 1)
/-- Definitional unfolding of `QuasicrystalLie.gen`. -/
theorem gen_def {R : Type*} {Ω : Set ℝ} [Zero R] [One R] (x : fibModelSet Ω) :
    (gen x : QuasicrystalLie R Ω) = ofFinsupp (Finsupp.single x 1) := rfl
/-- Standard $R$-module basis $\{L_x\}_{x \in \mathcal{F}(\Omega)}$ of `QuasicrystalLie R Ω`. -/
@[expose] noncomputable def basis (R : Type*) (Ω : Set ℝ) [Ring R] :
    Module.Basis (fibModelSet Ω) R (QuasicrystalLie R Ω) :=
  Finsupp.basisSingleOne.map (ofFinsuppLinearEquiv R Ω)
/-- Definitional unfolding of `QuasicrystalLie.basis`. -/
theorem basis_def (R : Type*) (Ω : Set ℝ) [Ring R] :
    basis R Ω = Finsupp.basisSingleOne.map (ofFinsuppLinearEquiv R Ω) := rfl
end QuasicrystalLie

/-- Scoped `DirichletInt`-algebra structure on `ℝ` induced by `dirichletToReal`. -/
noncomputable scoped instance dirichletRealAlgebra : Algebra DirichletInt ℝ :=
  dirichletToReal.toAlgebra

/-- Structure-constant table for the quasicrystal Lie bracket. -/
@[expose] noncomputable def quasicrystalLieTable (R : Type*) (Ω : Set ℝ) [CommRing R]
    [Algebra DirichletInt R] (x y : fibModelSet Ω) : fibModelSet Ω →₀ R := by
  classical
  exact if h : dirichletToReal (dirichletStar (x.1 + y.1)) ∈ Ω then
    Finsupp.single ⟨x.1 + y.1, h⟩ (algebraMap DirichletInt R (y.1 - x.1))
  else 0

/-- Definitional unfolding of `quasicrystalLieTable`. -/
theorem quasicrystalLieTable_def (R : Type*) (Ω : Set ℝ) [CommRing R]
    [Algebra DirichletInt R] (x y : fibModelSet Ω) :
    quasicrystalLieTable R Ω x y = by
      classical
      exact if h : dirichletToReal (dirichletStar (x.1 + y.1)) ∈ Ω then
        Finsupp.single ⟨x.1 + y.1, h⟩ (algebraMap DirichletInt R (y.1 - x.1))
      else 0 := rfl

/-- Bundled $R$-bilinear Lie bracket on `QuasicrystalLie R Ω`. -/
@[expose] noncomputable def quasicrystalLieBracket (R : Type*) (Ω : Set ℝ) [CommRing R]
    [Algebra DirichletInt R] :
    QuasicrystalLie R Ω →ₗ[R] QuasicrystalLie R Ω →ₗ[R] QuasicrystalLie R Ω :=
  (((Finsupp.basisTableMul (quasicrystalLieTable R Ω)).compr₂
      (QuasicrystalLie.ofFinsuppLinearEquiv R Ω).toLinearMap).comp
      (QuasicrystalLie.ofFinsuppLinearEquiv R Ω).symm.toLinearMap).compl₂
    (QuasicrystalLie.ofFinsuppLinearEquiv R Ω).symm.toLinearMap

/-- Definitional unfolding of `quasicrystalLieBracket`. -/
theorem quasicrystalLieBracket_def (R : Type*) (Ω : Set ℝ) [CommRing R]
    [Algebra DirichletInt R] :
    quasicrystalLieBracket R Ω =
      (((Finsupp.basisTableMul (quasicrystalLieTable R Ω)).compr₂
          (QuasicrystalLie.ofFinsuppLinearEquiv R Ω).toLinearMap).comp
          (QuasicrystalLie.ofFinsuppLinearEquiv R Ω).symm.toLinearMap).compl₂
        (QuasicrystalLie.ofFinsuppLinearEquiv R Ω).symm.toLinearMap := rfl

noncomputable instance QuasicrystalLie.instBracket {R : Type*} {Ω : Set ℝ} [CommRing R]
    [Algebra DirichletInt R] : Bracket (QuasicrystalLie R Ω) (QuasicrystalLie R Ω) :=
  ⟨fun u v ↦ quasicrystalLieBracket R Ω u v⟩

/-- Definitional unfolding of `⁅u, v⁆` on `QuasicrystalLie R Ω`. -/
theorem QuasicrystalLie.bracket_def {R : Type*} {Ω : Set ℝ} [CommRing R]
    [Algebra DirichletInt R] (u v : QuasicrystalLie R Ω) :
    ⁅u, v⁆ = quasicrystalLieBracket R Ω u v := rfl

/-- Acceptance-window condition guaranteeing the Jacobi identity on `QuasicrystalLie R Ω`. -/
class IsLieAcceptanceWindow (Ω : Set ℝ) : Prop where
  /-- Whenever `u, v, w ∈ Ω` and `u + v + w ∈ Ω`, also `u + v ∈ Ω`. -/
  add_mem_left_of_add_three_mem : ∀ u ∈ Ω, ∀ v ∈ Ω, ∀ w ∈ Ω, u + v + w ∈ Ω → u + v ∈ Ω

/-- Carrier of the integer-indexed aperiodic Witt algebra. -/
@[ext] structure AperiodicWitt (R : Type*) (α : ℝ) (β : ℤ) [Zero R] where
  /-- Underlying finitely supported `ℤ →₀ R` coordinate vector. -/
  toFinsupp : ℤ →₀ R

namespace AperiodicWitt
/-- Wrap `x : ℤ →₀ R` into `AperiodicWitt R α β`. -/
abbrev ofFinsupp {R : Type*} {α : ℝ} {β : ℤ} [Zero R] (x : ℤ →₀ R) :
    AperiodicWitt R α β := ⟨x⟩
instance instZero {R : Type*} {α : ℝ} {β : ℤ} [Zero R] : Zero (AperiodicWitt R α β) := ⟨⟨0⟩⟩
instance instInhabited {R : Type*} {α : ℝ} {β : ℤ} [Zero R] :
    Inhabited (AperiodicWitt R α β) := ⟨0⟩
noncomputable instance instAdd {R : Type*} {α : ℝ} {β : ℤ} [AddCommGroup R] :
    Add (AperiodicWitt R α β) := ⟨fun u v ↦ ⟨u.toFinsupp + v.toFinsupp⟩⟩
noncomputable instance instNeg {R : Type*} {α : ℝ} {β : ℤ} [AddCommGroup R] :
    Neg (AperiodicWitt R α β) := ⟨fun u ↦ ⟨-u.toFinsupp⟩⟩
noncomputable instance instSub {R : Type*} {α : ℝ} {β : ℤ} [AddCommGroup R] :
    Sub (AperiodicWitt R α β) := ⟨fun u v ↦ ⟨u.toFinsupp - v.toFinsupp⟩⟩
noncomputable instance instSMul {M R : Type*} {α : ℝ} {β : ℤ} [Zero R] [SMulZeroClass M R] :
    SMul M (AperiodicWitt R α β) := ⟨fun c u ↦ ⟨c • u.toFinsupp⟩⟩
noncomputable instance instAddCommGroup {R : Type*} {α : ℝ} {β : ℤ} [AddCommGroup R] :
    AddCommGroup (AperiodicWitt R α β) :=
  fast_instance% Function.Injective.addCommGroup toFinsupp (fun _ _ h ↦ AperiodicWitt.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
noncomputable instance instModule {S R : Type*} {α : ℝ} {β : ℤ} [Semiring S] [AddCommGroup R]
    [Module S R] : Module S (AperiodicWitt R α β) :=
  fast_instance% Function.Injective.module S ⟨⟨toFinsupp, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ h ↦ AperiodicWitt.ext h) (fun _ _ ↦ rfl)
/-- $R$-linear equivalence `(ℤ →₀ R) ≃ₗ[R] AperiodicWitt R α β`. -/
@[expose] noncomputable def ofFinsuppLinearEquiv (R : Type*) (α : ℝ) (β : ℤ) [Ring R] :
    (ℤ →₀ R) ≃ₗ[R] AperiodicWitt R α β where
  toFun := ofFinsupp; invFun := toFinsupp; left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl
/-- Forward evaluation of `AperiodicWitt.ofFinsuppLinearEquiv`. -/
@[simp, grind =] theorem ofFinsuppLinearEquiv_apply {R : Type*} {α : ℝ} {β : ℤ} [Ring R]
    (x : ℤ →₀ R) : ofFinsuppLinearEquiv R α β x = ofFinsupp x := rfl
/-- Inverse evaluation of `AperiodicWitt.ofFinsuppLinearEquiv`. -/
@[simp, grind =] theorem ofFinsuppLinearEquiv_symm_apply {R : Type*} {α : ℝ} {β : ℤ} [Ring R]
    (u : AperiodicWitt R α β) : (ofFinsuppLinearEquiv R α β).symm u = u.toFinsupp := rfl
/-- The `n`-th generator $L_n$ of `AperiodicWitt R α β`. -/
@[expose] noncomputable def gen (R : Type*) (α : ℝ) (β : ℤ) [Zero R] [One R] (n : ℤ) :
    AperiodicWitt R α β := ofFinsupp (Finsupp.single n 1)
/-- Definitional unfolding of `AperiodicWitt.gen`. -/
theorem gen_def (R : Type*) (α : ℝ) (β : ℤ) [Zero R] [One R] (n : ℤ) :
    gen R α β n = ofFinsupp (Finsupp.single n 1) := rfl
/-- Standard `ℤ`-indexed basis of `AperiodicWitt R α β`. -/
@[expose] noncomputable def basis (R : Type*) (α : ℝ) (β : ℤ) [Ring R] :
    Module.Basis ℤ R (AperiodicWitt R α β) :=
  Finsupp.basisSingleOne.map (ofFinsuppLinearEquiv R α β)
/-- Definitional unfolding of `AperiodicWitt.basis`. -/
theorem basis_def (R : Type*) (α : ℝ) (β : ℤ) [Ring R] :
    basis R α β = Finsupp.basisSingleOne.map (ofFinsuppLinearEquiv R α β) := rfl
end AperiodicWitt

/-- Cutoff indicator for the aperiodic Witt bracket. -/
@[expose] noncomputable def wittCutoff (α : ℝ) (β n m : ℤ) : ℤ :=
  fibChi (Set.Ioc (-1 + α + β) (α + β))
    (dirichletToReal (dirichletStar (fibExplicit α β n)) +
      dirichletToReal (dirichletStar (fibExplicit α β m)))

/-- Definitional unfolding of `wittCutoff`. -/
theorem wittCutoff_def (α : ℝ) (β n m : ℤ) :
    wittCutoff α β n m = fibChi (Set.Ioc (-1 + α + β) (α + β))
      (dirichletToReal (dirichletStar (fibExplicit α β n)) +
        dirichletToReal (dirichletStar (fibExplicit α β m))) := rfl

/-- Structure-constant table for the integer-indexed aperiodic Witt bracket. -/
@[expose] noncomputable def wittTable (R : Type*) (α : ℝ) (β : ℤ) [CommRing R] (n m : ℤ) :
    ℤ →₀ R :=
  ((wittCutoff α β n m * (n - m) : ℤ) : R) • Finsupp.single (n + m) 1

/-- Definitional unfolding of `wittTable`. -/
theorem wittTable_def (R : Type*) (α : ℝ) (β : ℤ) [CommRing R] (n m : ℤ) :
    wittTable R α β n m =
      ((wittCutoff α β n m * (n - m) : ℤ) : R) • Finsupp.single (n + m) 1 := rfl

/-- Bilinear bracket on `AperiodicWitt R α β`. -/
@[expose] noncomputable def aperiodicWittBracket (R : Type*) (α : ℝ) (β : ℤ) [CommRing R] :
    AperiodicWitt R α β →ₗ[R] AperiodicWitt R α β →ₗ[R] AperiodicWitt R α β :=
  ((Finsupp.basisTableMul (wittTable R α β)).compl₁₂
      (AperiodicWitt.ofFinsuppLinearEquiv R α β).symm.toLinearMap
      (AperiodicWitt.ofFinsuppLinearEquiv R α β).symm.toLinearMap).compr₂
    (AperiodicWitt.ofFinsuppLinearEquiv R α β).toLinearMap

/-- Definitional unfolding of `aperiodicWittBracket`. -/
theorem aperiodicWittBracket_def (R : Type*) (α : ℝ) (β : ℤ) [CommRing R] :
    aperiodicWittBracket R α β =
      ((Finsupp.basisTableMul (wittTable R α β)).compl₁₂
          (AperiodicWitt.ofFinsuppLinearEquiv R α β).symm.toLinearMap
          (AperiodicWitt.ofFinsuppLinearEquiv R α β).symm.toLinearMap).compr₂
        (AperiodicWitt.ofFinsuppLinearEquiv R α β).toLinearMap := rfl

noncomputable instance AperiodicWitt.instBracket {R : Type*} {α : ℝ} {β : ℤ} [CommRing R] :
    Bracket (AperiodicWitt R α β) (AperiodicWitt R α β) :=
  ⟨fun u v ↦ aperiodicWittBracket R α β u v⟩

/-- Definitional unfolding of the bracket on `AperiodicWitt R α β`. -/
theorem AperiodicWitt.bracket_def {R : Type*} {α : ℝ} {β : ℤ} [CommRing R]
    (u v : AperiodicWitt R α β) : ⁅u, v⁆ = aperiodicWittBracket R α β u v := rfl

/-- Non-endpoint acceptance-window condition `(-1 + α + β) * (α + β) ≥ 0`. -/
class IsAperiodicWittWindow (α : ℝ) (β : ℤ) : Prop where
  /-- Nonnegativity of `(-1 + α + β) * (α + β)`. -/
  nonneg_mul : 0 ≤ (-1 + α + β) * (α + β)

/-- Scoped trivial `LieRing` structure on `TrivialLieModule R (AperiodicWitt R α β) R`. -/
scoped instance instLieRingTrivialLieModule (R : Type*) [CommRing R] (α : ℝ) (β : ℤ) :
    LieRing (TrivialLieModule R (AperiodicWitt R α β) R) where
  bracket _ _ := 0; add_lie _ _ _ := by simp
  lie_add _ _ _ := by simp
  lie_self _ := rfl; leibniz_lie _ _ _ := by simp
scoped instance instIsLieAbelianTrivialLieModule (R : Type*) [CommRing R] (α : ℝ) (β : ℤ) :
    IsLieAbelian (TrivialLieModule R (AperiodicWitt R α β) R) := ⟨fun _ _ ↦ rfl⟩
/-- Scoped trivial `LieAlgebra` structure on `TrivialLieModule R (AperiodicWitt R α β) R`. -/
scoped instance instLieAlgebraTrivialLieModule (R : Type*) [CommRing R] (α : ℝ) (β : ℤ) :
    LieAlgebra R (TrivialLieModule R (AperiodicWitt R α β) R) where
  lie_smul _ _ _ := by simp [trivial_lie_zero]

/-- Free $R$-module on `fibModelSet Ω` for convex `Ω`, carrying symmetrized quasiaddition. -/
@[ext] structure QuasicrystalJordan (R : Type*) {Ω : Set ℝ} (hΩ : Convex ℝ Ω) [Zero R] where
  /-- Coordinate representation of an element of $\mathfrak{J}(\mathcal{F}(\Omega))$. -/
  toFinsupp : fibModelSet Ω →₀ R

namespace QuasicrystalJordan
/-- Wrap `f : fibModelSet Ω →₀ R` into `QuasicrystalJordan R hΩ`. -/
abbrev ofFinsupp {R : Type*} {Ω : Set ℝ} {hΩ : Convex ℝ Ω} [Zero R]
    (f : fibModelSet Ω →₀ R) : QuasicrystalJordan R hΩ := ⟨f⟩
instance instZero {R : Type*} {Ω : Set ℝ} {hΩ : Convex ℝ Ω} [Zero R] :
    Zero (QuasicrystalJordan R hΩ) := ⟨⟨0⟩⟩
instance instInhabited {R : Type*} {Ω : Set ℝ} {hΩ : Convex ℝ Ω} [Zero R] :
    Inhabited (QuasicrystalJordan R hΩ) := ⟨0⟩
noncomputable instance instAdd {R : Type*} {Ω : Set ℝ} {hΩ : Convex ℝ Ω} [AddCommGroup R] :
    Add (QuasicrystalJordan R hΩ) := ⟨fun x y ↦ ⟨x.toFinsupp + y.toFinsupp⟩⟩
noncomputable instance instNeg {R : Type*} {Ω : Set ℝ} {hΩ : Convex ℝ Ω} [AddCommGroup R] :
    Neg (QuasicrystalJordan R hΩ) := ⟨fun x ↦ ⟨-x.toFinsupp⟩⟩
noncomputable instance instSub {R : Type*} {Ω : Set ℝ} {hΩ : Convex ℝ Ω} [AddCommGroup R] :
    Sub (QuasicrystalJordan R hΩ) := ⟨fun x y ↦ ⟨x.toFinsupp - y.toFinsupp⟩⟩
noncomputable instance instSMul {M R : Type*} {Ω : Set ℝ} {hΩ : Convex ℝ Ω} [Zero R]
    [SMulZeroClass M R] : SMul M (QuasicrystalJordan R hΩ) := ⟨fun c x ↦ ⟨c • x.toFinsupp⟩⟩
noncomputable instance instAddCommGroup {R : Type*} {Ω : Set ℝ} {hΩ : Convex ℝ Ω} [AddCommGroup R] :
    AddCommGroup (QuasicrystalJordan R hΩ) :=
  fast_instance% Function.Injective.addCommGroup toFinsupp (fun _ _ h ↦ QuasicrystalJordan.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
noncomputable instance instModule {S R : Type*} {Ω : Set ℝ} {hΩ : Convex ℝ Ω} [Semiring S]
    [AddCommGroup R] [Module S R] : Module S (QuasicrystalJordan R hΩ) :=
  fast_instance% Function.Injective.module S ⟨⟨toFinsupp, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ h ↦ QuasicrystalJordan.ext h) (fun _ _ ↦ rfl)
/-- $R$-linear equivalence `(fibModelSet Ω →₀ R) ≃ₗ[R] QuasicrystalJordan R hΩ`. -/
@[expose] noncomputable def ofFinsuppLinearEquiv (R : Type*) {Ω : Set ℝ} (hΩ : Convex ℝ Ω)
    [Ring R] : (fibModelSet Ω →₀ R) ≃ₗ[R] QuasicrystalJordan R hΩ where
  toFun := ofFinsupp; invFun := toFinsupp; left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl
/-- Forward evaluation of `QuasicrystalJordan.ofFinsuppLinearEquiv`. -/
@[simp, grind =] theorem ofFinsuppLinearEquiv_apply {R : Type*} {Ω : Set ℝ} {hΩ : Convex ℝ Ω}
    [Ring R] (f : fibModelSet Ω →₀ R) : ofFinsuppLinearEquiv R hΩ f = ofFinsupp f := rfl
/-- Inverse evaluation of `QuasicrystalJordan.ofFinsuppLinearEquiv`. -/
@[simp, grind =] theorem ofFinsuppLinearEquiv_symm_apply {R : Type*} {Ω : Set ℝ}
    {hΩ : Convex ℝ Ω} [Ring R] (x : QuasicrystalJordan R hΩ) :
    (ofFinsuppLinearEquiv R hΩ).symm x = x.toFinsupp := rfl
/-- Basis generator $L_x$ in `QuasicrystalJordan R hΩ`. -/
@[expose] noncomputable def gen {R : Type*} {Ω : Set ℝ} {hΩ : Convex ℝ Ω} [Zero R] [One R]
    (x : fibModelSet Ω) : QuasicrystalJordan R hΩ := ofFinsupp (Finsupp.single x 1)
/-- Definitional unfolding of `QuasicrystalJordan.gen`. -/
theorem gen_def {R : Type*} {Ω : Set ℝ} {hΩ : Convex ℝ Ω} [Zero R] [One R]
    (x : fibModelSet Ω) : (gen x : QuasicrystalJordan R hΩ) = ofFinsupp (Finsupp.single x 1) :=
  rfl
end QuasicrystalJordan

/-- Basis multiplication table for `QuasicrystalJordan R hΩ`. -/
@[expose] noncomputable def quasicrystalJordanTable (R : Type*) [CommRing R] [Invertible (2 : R)]
    {Ω : Set ℝ} (hΩ : Convex ℝ Ω) (x y : fibModelSet Ω) : fibModelSet Ω →₀ R :=
  (⅟(2 : R)) • (Finsupp.single ⟨dirichletQuasiAdd x.1 y.1,
      GoldenRatioExpansion.dirichletQuasiAdd_mem_fibModelSet hΩ x.2 y.2⟩ 1 +
    Finsupp.single ⟨dirichletQuasiAdd y.1 x.1,
      GoldenRatioExpansion.dirichletQuasiAdd_mem_fibModelSet hΩ y.2 x.2⟩ 1)

/-- Definitional unfolding of `quasicrystalJordanTable`. -/
theorem quasicrystalJordanTable_def (R : Type*) [CommRing R] [Invertible (2 : R)]
    {Ω : Set ℝ} (hΩ : Convex ℝ Ω) (x y : fibModelSet Ω) :
    quasicrystalJordanTable R hΩ x y =
      (⅟(2 : R)) • (Finsupp.single ⟨dirichletQuasiAdd x.1 y.1,
          GoldenRatioExpansion.dirichletQuasiAdd_mem_fibModelSet hΩ x.2 y.2⟩ 1 +
        Finsupp.single ⟨dirichletQuasiAdd y.1 x.1,
          GoldenRatioExpansion.dirichletQuasiAdd_mem_fibModelSet hΩ y.2 x.2⟩ 1) := rfl

noncomputable instance QuasicrystalJordan.instMul {R : Type*} [CommRing R] [Invertible (2 : R)]
    {Ω : Set ℝ} {hΩ : Convex ℝ Ω} : Mul (QuasicrystalJordan R hΩ) where
  mul x y :=
    ofFinsupp (Finsupp.basisTableMul (quasicrystalJordanTable R hΩ) x.toFinsupp y.toFinsupp)

/-- Definitional unfolding of multiplication on `QuasicrystalJordan R hΩ`. -/
theorem QuasicrystalJordan.mul_def {R : Type*} [CommRing R] [Invertible (2 : R)]
    {Ω : Set ℝ} {hΩ : Convex ℝ Ω} (x y : QuasicrystalJordan R hΩ) :
    x * y = ofFinsupp (Finsupp.basisTableMul (quasicrystalJordanTable R hΩ)
      x.toFinsupp y.toFinsupp) := rfl

/-- Left index `n' - m' + 2 * n - m` in the integer-indexed quasiaddition product. -/
@[expose] noncomputable def explicitJordanLeftIdx (α : ℝ) (β n m : ℤ) : ℤ :=
  (fibExplicit α β n).re - (fibExplicit α β m).re + 2 * n - m

/-- Definitional unfolding of `explicitJordanLeftIdx`. -/
theorem explicitJordanLeftIdx_def (α : ℝ) (β n m : ℤ) :
    explicitJordanLeftIdx α β n m =
      (fibExplicit α β n).re - (fibExplicit α β m).re + 2 * n - m := rfl

/-- Right index `m' - n' + 2 * m - n` in the integer-indexed quasiaddition product. -/
@[expose] noncomputable def explicitJordanRightIdx (α : ℝ) (β n m : ℤ) : ℤ :=
  explicitJordanLeftIdx α β m n

/-- Definitional unfolding of `explicitJordanRightIdx`. -/
theorem explicitJordanRightIdx_def (α : ℝ) (β n m : ℤ) :
    explicitJordanRightIdx α β n m = explicitJordanLeftIdx α β m n := rfl

/-- Free $R$-module on `ℤ` carrying the integer-indexed quasiaddition product. -/
@[ext] structure ExplicitQuasicrystalJordan (R : Type*) (α : ℝ) (β : ℤ) [Zero R] where
  /-- Coordinate representation of an element of $\mathfrak{J}(\mathcal{F}_{\alpha,\beta})$. -/
  toFinsupp : ℤ →₀ R

namespace ExplicitQuasicrystalJordan
/-- Wrap `f : ℤ →₀ R` into `ExplicitQuasicrystalJordan R α β`. -/
abbrev ofFinsupp {R : Type*} {α : ℝ} {β : ℤ} [Zero R] (f : ℤ →₀ R) :
    ExplicitQuasicrystalJordan R α β := ⟨f⟩
instance instZero {R : Type*} {α : ℝ} {β : ℤ} [Zero R] :
    Zero (ExplicitQuasicrystalJordan R α β) := ⟨⟨0⟩⟩
instance instInhabited {R : Type*} {α : ℝ} {β : ℤ} [Zero R] :
    Inhabited (ExplicitQuasicrystalJordan R α β) := ⟨0⟩
noncomputable instance instAdd {R : Type*} {α : ℝ} {β : ℤ} [AddCommGroup R] :
    Add (ExplicitQuasicrystalJordan R α β) := ⟨fun x y ↦ ⟨x.toFinsupp + y.toFinsupp⟩⟩
noncomputable instance instNeg {R : Type*} {α : ℝ} {β : ℤ} [AddCommGroup R] :
    Neg (ExplicitQuasicrystalJordan R α β) := ⟨fun x ↦ ⟨-x.toFinsupp⟩⟩
noncomputable instance instSub {R : Type*} {α : ℝ} {β : ℤ} [AddCommGroup R] :
    Sub (ExplicitQuasicrystalJordan R α β) := ⟨fun x y ↦ ⟨x.toFinsupp - y.toFinsupp⟩⟩
noncomputable instance instSMul {M R : Type*} {α : ℝ} {β : ℤ} [Zero R] [SMulZeroClass M R] :
    SMul M (ExplicitQuasicrystalJordan R α β) := ⟨fun c x ↦ ⟨c • x.toFinsupp⟩⟩
noncomputable instance instAddCommGroup {R : Type*} {α : ℝ} {β : ℤ} [AddCommGroup R] :
    AddCommGroup (ExplicitQuasicrystalJordan R α β) :=
  fast_instance% Function.Injective.addCommGroup toFinsupp
    (fun _ _ h ↦ ExplicitQuasicrystalJordan.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
noncomputable instance instModule {S R : Type*} {α : ℝ} {β : ℤ} [Semiring S] [AddCommGroup R]
    [Module S R] : Module S (ExplicitQuasicrystalJordan R α β) :=
  fast_instance% Function.Injective.module S ⟨⟨toFinsupp, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ h ↦ ExplicitQuasicrystalJordan.ext h) (fun _ _ ↦ rfl)
/-- $R$-linear equivalence `(ℤ →₀ R) ≃ₗ[R] ExplicitQuasicrystalJordan R α β`. -/
@[expose] noncomputable def ofFinsuppLinearEquiv (R : Type*) (α : ℝ) (β : ℤ) [Ring R] :
    (ℤ →₀ R) ≃ₗ[R] ExplicitQuasicrystalJordan R α β where
  toFun := ofFinsupp; invFun := toFinsupp; left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl
/-- Forward evaluation of `ExplicitQuasicrystalJordan.ofFinsuppLinearEquiv`. -/
@[simp, grind =] theorem ofFinsuppLinearEquiv_apply {R : Type*} {α : ℝ} {β : ℤ} [Ring R]
    (f : ℤ →₀ R) : ofFinsuppLinearEquiv R α β f = ofFinsupp f := rfl
/-- Inverse evaluation of `ExplicitQuasicrystalJordan.ofFinsuppLinearEquiv`. -/
@[simp, grind =] theorem ofFinsuppLinearEquiv_symm_apply {R : Type*} {α : ℝ} {β : ℤ} [Ring R]
    (x : ExplicitQuasicrystalJordan R α β) : (ofFinsuppLinearEquiv R α β).symm x = x.toFinsupp :=
  rfl
/-- Basis generator $L_n$ in `ExplicitQuasicrystalJordan R α β`. -/
@[expose] noncomputable def gen {R : Type*} {α : ℝ} {β : ℤ} [Zero R] [One R] (n : ℤ) :
    ExplicitQuasicrystalJordan R α β := ofFinsupp (Finsupp.single n 1)
/-- Definitional unfolding of `ExplicitQuasicrystalJordan.gen`. -/
theorem gen_def {R : Type*} {α : ℝ} {β : ℤ} [Zero R] [One R] (n : ℤ) :
    (gen n : ExplicitQuasicrystalJordan R α β) = ofFinsupp (Finsupp.single n 1) := rfl
end ExplicitQuasicrystalJordan

/-- Basis multiplication table for `ExplicitQuasicrystalJordan R α β`. -/
@[expose] noncomputable def explicitJordanTable (R : Type*) [CommRing R] [Invertible (2 : R)]
    (α : ℝ) (β n m : ℤ) : ℤ →₀ R :=
  (⅟(2 : R)) • (Finsupp.single (explicitJordanLeftIdx α β n m) 1 +
    Finsupp.single (explicitJordanRightIdx α β n m) 1)

/-- Definitional unfolding of `explicitJordanTable`. -/
theorem explicitJordanTable_def (R : Type*) [CommRing R] [Invertible (2 : R)]
    (α : ℝ) (β n m : ℤ) :
    explicitJordanTable R α β n m =
      (⅟(2 : R)) • (Finsupp.single (explicitJordanLeftIdx α β n m) 1 +
        Finsupp.single (explicitJordanRightIdx α β n m) 1) := rfl

noncomputable instance ExplicitQuasicrystalJordan.instMul {R : Type*} [CommRing R]
    [Invertible (2 : R)] {α : ℝ} {β : ℤ} : Mul (ExplicitQuasicrystalJordan R α β) where
  mul x y :=
    ofFinsupp (Finsupp.basisTableMul (explicitJordanTable R α β) x.toFinsupp y.toFinsupp)

/-- Definitional unfolding of multiplication on `ExplicitQuasicrystalJordan R α β`. -/
theorem ExplicitQuasicrystalJordan.mul_def {R : Type*} [CommRing R] [Invertible (2 : R)]
    {α : ℝ} {β : ℤ} (x y : ExplicitQuasicrystalJordan R α β) :
    x * y = ofFinsupp (Finsupp.basisTableMul (explicitJordanTable R α β)
      x.toFinsupp y.toFinsupp) := rfl

/-- Finite-dimensional consecutive truncation of $\mathfrak{J}(\mathcal{F}_{1,0})$. -/
@[ext] structure TruncatedQuasicrystalJordan (R : Type*) (lo hi : ℤ) [Zero R] where
  /-- Coordinate representation of an element of the truncated algebra. -/
  toFinsupp : Set.Icc lo hi →₀ R

namespace TruncatedQuasicrystalJordan
/-- Wrap `f : Set.Icc lo hi →₀ R` into `TruncatedQuasicrystalJordan R lo hi`. -/
abbrev ofFinsupp {R : Type*} {lo hi : ℤ} [Zero R] (f : Set.Icc lo hi →₀ R) :
    TruncatedQuasicrystalJordan R lo hi := ⟨f⟩
instance instZero {R : Type*} {lo hi : ℤ} [Zero R] :
    Zero (TruncatedQuasicrystalJordan R lo hi) := ⟨⟨0⟩⟩
instance instInhabited {R : Type*} {lo hi : ℤ} [Zero R] :
    Inhabited (TruncatedQuasicrystalJordan R lo hi) := ⟨0⟩
noncomputable instance instAdd {R : Type*} {lo hi : ℤ} [AddCommGroup R] :
    Add (TruncatedQuasicrystalJordan R lo hi) := ⟨fun x y ↦ ⟨x.toFinsupp + y.toFinsupp⟩⟩
noncomputable instance instNeg {R : Type*} {lo hi : ℤ} [AddCommGroup R] :
    Neg (TruncatedQuasicrystalJordan R lo hi) := ⟨fun x ↦ ⟨-x.toFinsupp⟩⟩
noncomputable instance instSub {R : Type*} {lo hi : ℤ} [AddCommGroup R] :
    Sub (TruncatedQuasicrystalJordan R lo hi) := ⟨fun x y ↦ ⟨x.toFinsupp - y.toFinsupp⟩⟩
noncomputable instance instSMul {M R : Type*} {lo hi : ℤ} [Zero R] [SMulZeroClass M R] :
    SMul M (TruncatedQuasicrystalJordan R lo hi) := ⟨fun c x ↦ ⟨c • x.toFinsupp⟩⟩
noncomputable instance instAddCommGroup {R : Type*} {lo hi : ℤ} [AddCommGroup R] :
    AddCommGroup (TruncatedQuasicrystalJordan R lo hi) :=
  fast_instance% Function.Injective.addCommGroup toFinsupp
    (fun _ _ h ↦ TruncatedQuasicrystalJordan.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
noncomputable instance instModule {S R : Type*} {lo hi : ℤ} [Semiring S] [AddCommGroup R]
    [Module S R] : Module S (TruncatedQuasicrystalJordan R lo hi) :=
  fast_instance% Function.Injective.module S ⟨⟨toFinsupp, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ h ↦ TruncatedQuasicrystalJordan.ext h) (fun _ _ ↦ rfl)
/-- $R$-linear equivalence `(Set.Icc lo hi →₀ R) ≃ₗ[R] TruncatedQuasicrystalJordan R lo hi`. -/
@[expose] noncomputable def ofFinsuppLinearEquiv (R : Type*) (lo hi : ℤ) [Ring R] :
    (Set.Icc lo hi →₀ R) ≃ₗ[R] TruncatedQuasicrystalJordan R lo hi where
  toFun := ofFinsupp; invFun := toFinsupp; left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl
/-- Forward evaluation of `TruncatedQuasicrystalJordan.ofFinsuppLinearEquiv`. -/
@[simp, grind =] theorem ofFinsuppLinearEquiv_apply {R : Type*} {lo hi : ℤ} [Ring R]
    (f : Set.Icc lo hi →₀ R) : ofFinsuppLinearEquiv R lo hi f = ofFinsupp f := rfl
/-- Inverse evaluation of `TruncatedQuasicrystalJordan.ofFinsuppLinearEquiv`. -/
@[simp, grind =] theorem ofFinsuppLinearEquiv_symm_apply {R : Type*} {lo hi : ℤ} [Ring R]
    (x : TruncatedQuasicrystalJordan R lo hi) :
    (ofFinsuppLinearEquiv R lo hi).symm x = x.toFinsupp := rfl
/-- Basis generator $L_x$ in `TruncatedQuasicrystalJordan R lo hi`. -/
@[expose] noncomputable def gen {R : Type*} {lo hi : ℤ} [Zero R] [One R] (x : Set.Icc lo hi) :
    TruncatedQuasicrystalJordan R lo hi := ofFinsupp (Finsupp.single x 1)
/-- Definitional unfolding of `TruncatedQuasicrystalJordan.gen`. -/
theorem gen_def {R : Type*} {lo hi : ℤ} [Zero R] [One R] (x : Set.Icc lo hi) :
    (gen x : TruncatedQuasicrystalJordan R lo hi) = ofFinsupp (Finsupp.single x 1) := rfl
end TruncatedQuasicrystalJordan

/-- Basis multiplication table for `TruncatedQuasicrystalJordan R lo hi`. -/
@[expose] noncomputable def truncatedJordanTable (R : Type*) [CommRing R] [Invertible (2 : R)]
    (lo hi : ℤ) (x y : Set.Icc lo hi) : Set.Icc lo hi →₀ R :=
  let p := explicitJordanLeftIdx 1 0 x.1 y.1
  let q := explicitJordanRightIdx 1 0 x.1 y.1
  (⅟(2 : R)) •
    ((if hp : p ∈ Set.Icc lo hi then Finsupp.single ⟨p, hp⟩ 1 else 0) +
      (if hq : q ∈ Set.Icc lo hi then Finsupp.single ⟨q, hq⟩ 1 else 0))

/-- Definitional unfolding of `truncatedJordanTable`. -/
theorem truncatedJordanTable_def (R : Type*) [CommRing R] [Invertible (2 : R)]
    (lo hi : ℤ) (x y : Set.Icc lo hi) :
    truncatedJordanTable R lo hi x y =
      (⅟(2 : R)) •
        ((if hp : explicitJordanLeftIdx 1 0 x.1 y.1 ∈ Set.Icc lo hi then
            Finsupp.single ⟨explicitJordanLeftIdx 1 0 x.1 y.1, hp⟩ 1 else 0) +
          (if hq : explicitJordanRightIdx 1 0 x.1 y.1 ∈ Set.Icc lo hi then
            Finsupp.single ⟨explicitJordanRightIdx 1 0 x.1 y.1, hq⟩ 1 else 0)) := rfl

noncomputable instance TruncatedQuasicrystalJordan.instMul {R : Type*} [CommRing R]
    [Invertible (2 : R)] {lo hi : ℤ} : Mul (TruncatedQuasicrystalJordan R lo hi) where
  mul x y :=
    ofFinsupp (Finsupp.basisTableMul (truncatedJordanTable R lo hi) x.toFinsupp y.toFinsupp)

/-- Definitional unfolding of multiplication on `TruncatedQuasicrystalJordan R lo hi`. -/
theorem TruncatedQuasicrystalJordan.mul_def {R : Type*} [CommRing R] [Invertible (2 : R)]
    {lo hi : ℤ} (x y : TruncatedQuasicrystalJordan R lo hi) :
    x * y = ofFinsupp (Finsupp.basisTableMul (truncatedJordanTable R lo hi)
      x.toFinsupp y.toFinsupp) := rfl

/-- All-or-nothing finite-dimensional consecutive truncation of $\mathfrak{J}(\mathcal{F}_{1,0})$,
setting $L_x \circ L_y = 0$ whenever either quasiaddition term $x \vdash y$ or $y \vdash x$ falls
outside `[lo, hi]`. -/
@[ext] structure StrictTruncatedQuasicrystalJordan (R : Type*) (lo hi : ℤ) [Zero R] where
  /-- Coordinate representation of an element of the strict truncated algebra. -/
  toFinsupp : Set.Icc lo hi →₀ R

namespace StrictTruncatedQuasicrystalJordan
/-- Wrap `f : Set.Icc lo hi →₀ R` into `StrictTruncatedQuasicrystalJordan R lo hi`. -/
abbrev ofFinsupp {R : Type*} {lo hi : ℤ} [Zero R] (f : Set.Icc lo hi →₀ R) :
    StrictTruncatedQuasicrystalJordan R lo hi := ⟨f⟩
instance instZero {R : Type*} {lo hi : ℤ} [Zero R] :
    Zero (StrictTruncatedQuasicrystalJordan R lo hi) := ⟨⟨0⟩⟩
instance instInhabited {R : Type*} {lo hi : ℤ} [Zero R] :
    Inhabited (StrictTruncatedQuasicrystalJordan R lo hi) := ⟨0⟩
noncomputable instance instAdd {R : Type*} {lo hi : ℤ} [AddCommGroup R] :
    Add (StrictTruncatedQuasicrystalJordan R lo hi) := ⟨fun x y ↦ ⟨x.toFinsupp + y.toFinsupp⟩⟩
noncomputable instance instNeg {R : Type*} {lo hi : ℤ} [AddCommGroup R] :
    Neg (StrictTruncatedQuasicrystalJordan R lo hi) := ⟨fun x ↦ ⟨-x.toFinsupp⟩⟩
noncomputable instance instSub {R : Type*} {lo hi : ℤ} [AddCommGroup R] :
    Sub (StrictTruncatedQuasicrystalJordan R lo hi) := ⟨fun x y ↦ ⟨x.toFinsupp - y.toFinsupp⟩⟩
noncomputable instance instSMul {M R : Type*} {lo hi : ℤ} [Zero R] [SMulZeroClass M R] :
    SMul M (StrictTruncatedQuasicrystalJordan R lo hi) := ⟨fun c x ↦ ⟨c • x.toFinsupp⟩⟩
noncomputable instance instAddCommGroup {R : Type*} {lo hi : ℤ} [AddCommGroup R] :
    AddCommGroup (StrictTruncatedQuasicrystalJordan R lo hi) :=
  fast_instance% Function.Injective.addCommGroup toFinsupp
    (fun _ _ h ↦ StrictTruncatedQuasicrystalJordan.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
noncomputable instance instModule {S R : Type*} {lo hi : ℤ} [Semiring S] [AddCommGroup R]
    [Module S R] : Module S (StrictTruncatedQuasicrystalJordan R lo hi) :=
  fast_instance% Function.Injective.module S ⟨⟨toFinsupp, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ h ↦ StrictTruncatedQuasicrystalJordan.ext h) (fun _ _ ↦ rfl)
/-- $R$-linear equivalence `(Set.Icc lo hi →₀ R) ≃ₗ[R] StrictTruncatedQuasicrystalJordan R lo hi`.
-/
@[expose] noncomputable def ofFinsuppLinearEquiv (R : Type*) (lo hi : ℤ) [Ring R] :
    (Set.Icc lo hi →₀ R) ≃ₗ[R] StrictTruncatedQuasicrystalJordan R lo hi where
  toFun := ofFinsupp; invFun := toFinsupp; left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl
/-- Forward evaluation of `StrictTruncatedQuasicrystalJordan.ofFinsuppLinearEquiv`. -/
@[simp, grind =] theorem ofFinsuppLinearEquiv_apply {R : Type*} {lo hi : ℤ} [Ring R]
    (f : Set.Icc lo hi →₀ R) : ofFinsuppLinearEquiv R lo hi f = ofFinsupp f := rfl
/-- Inverse evaluation of `StrictTruncatedQuasicrystalJordan.ofFinsuppLinearEquiv`. -/
@[simp, grind =] theorem ofFinsuppLinearEquiv_symm_apply {R : Type*} {lo hi : ℤ} [Ring R]
    (x : StrictTruncatedQuasicrystalJordan R lo hi) :
    (ofFinsuppLinearEquiv R lo hi).symm x = x.toFinsupp := rfl
/-- Basis generator $L_x$ in `StrictTruncatedQuasicrystalJordan R lo hi`. -/
@[expose] noncomputable def gen {R : Type*} {lo hi : ℤ} [Zero R] [One R] (x : Set.Icc lo hi) :
    StrictTruncatedQuasicrystalJordan R lo hi := ofFinsupp (Finsupp.single x 1)
/-- Definitional unfolding of `StrictTruncatedQuasicrystalJordan.gen`. -/
theorem gen_def {R : Type*} {lo hi : ℤ} [Zero R] [One R] (x : Set.Icc lo hi) :
    (gen x : StrictTruncatedQuasicrystalJordan R lo hi) = ofFinsupp (Finsupp.single x 1) := rfl
end StrictTruncatedQuasicrystalJordan

/-- Basis multiplication table for `StrictTruncatedQuasicrystalJordan R lo hi`. -/
@[expose] noncomputable def strictTruncatedJordanTable (R : Type*) [CommRing R] [Invertible (2 : R)]
    (lo hi : ℤ) (x y : Set.Icc lo hi) : Set.Icc lo hi →₀ R :=
  let p := explicitJordanLeftIdx 1 0 x.1 y.1
  let q := explicitJordanRightIdx 1 0 x.1 y.1
  if hp : p ∈ Set.Icc lo hi then
    if hq : q ∈ Set.Icc lo hi then
      (⅟(2 : R)) • (Finsupp.single ⟨p, hp⟩ 1 + Finsupp.single ⟨q, hq⟩ 1)
    else 0
  else 0

/-- Definitional unfolding of `strictTruncatedJordanTable`. -/
theorem strictTruncatedJordanTable_def (R : Type*) [CommRing R] [Invertible (2 : R)]
    (lo hi : ℤ) (x y : Set.Icc lo hi) :
    strictTruncatedJordanTable R lo hi x y =
      if hp : explicitJordanLeftIdx 1 0 x.1 y.1 ∈ Set.Icc lo hi then
        if hq : explicitJordanRightIdx 1 0 x.1 y.1 ∈ Set.Icc lo hi then
          (⅟(2 : R)) • (Finsupp.single ⟨explicitJordanLeftIdx 1 0 x.1 y.1, hp⟩ 1 +
            Finsupp.single ⟨explicitJordanRightIdx 1 0 x.1 y.1, hq⟩ 1)
        else 0
      else 0 := rfl

noncomputable instance StrictTruncatedQuasicrystalJordan.instMul {R : Type*} [CommRing R]
    [Invertible (2 : R)] {lo hi : ℤ} : Mul (StrictTruncatedQuasicrystalJordan R lo hi) where
  mul x y :=
    ofFinsupp (Finsupp.basisTableMul (strictTruncatedJordanTable R lo hi) x.toFinsupp y.toFinsupp)

/-- Definitional unfolding of multiplication on `StrictTruncatedQuasicrystalJordan R lo hi`. -/
theorem StrictTruncatedQuasicrystalJordan.mul_def {R : Type*} [CommRing R] [Invertible (2 : R)]
    {lo hi : ℤ} (x y : StrictTruncatedQuasicrystalJordan R lo hi) :
    x * y = ofFinsupp (Finsupp.basisTableMul (strictTruncatedJordanTable R lo hi)
      x.toFinsupp y.toFinsupp) := rfl

end

end Papers.arxiv_2302_04044
