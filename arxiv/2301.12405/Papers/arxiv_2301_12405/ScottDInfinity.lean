module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom de Jong, "Domain Theory in Constructive
   and Predicative Univalent Foundations", arXiv:2301.12405 (v8),
   https://arxiv.org/abs/2301.12405v8. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_12405.ExponentialSmallBases

/-!
# Scott's `D_∞` Model of the Untyped `λ`-Calculus

Chapter 5, Section 5.1 (`mainmatter/applications.tex`, lines 40–372) of Tom de Jong,
*Domain Theory in Constructive and Predicative Univalent Foundations* (`arXiv:2301.12405v8`),
formalized under standard Lean axioms.

## Main declarations

- `scottStageBundled`, `ScottStage`, `scottStepEp`, `scottEps`, `scottPi`, `scottDiagram`,
  `scottEpsLe`, `scottPiLe`: predicative `Type 1` stage pointed `0`-dcpos `D_0 = Lifting.{0, 0} 1`
  and `D_{n+1} = D_n^{D_n}`, together with their inductive embedding-projection pairs `(ε_n, π_n)`
  and finite composites `(ε_{n,m}, π_{n,m})`.
- `ScottDInfty`, `scottEpsInfty`, `scottPiInfty`, `scottEpPairInfty`, `isStrictMap_scottPi`,
  `isStrictMap_scottPiLe`, `instOrderBotScottDInfty`: Scott's `D_∞ : Type 1` constructed as the
  bilimit of `scottDiagram`, with strict projections and pointed `OrderBot` structure.
- `scottPhiStage`, `scottPhiStage_comp_scottEpsLe`, `scottPhi`, `scottPhi_eq_succ_dirSup`,
  `scottPsiStage`, `scottPiLe_comp_scottPsiStage`, `scottPsi`, `scottPsi_eq_succ_dirSup`,
  `scottDInftyIso`: colimit-induced `Φ : D_∞ → D_∞^{D_∞}`, limit-induced `Ψ : D_∞^{D_∞} → D_∞`,
  and the reflexive self-exponential isomorphism `D_∞ ≅ D_∞^{D_∞}` (`scottBeta`, `scottEta`,
  `scottSelfApp`).
- `scottElemTop`, `scottElemTop_ne_bot`, `instNontrivialScottDInfty`,
  `instIsVSupLatticeScottStage`, `scottStageSmallCompactBasis`, `scottDInftySmallCompactBasis`,
  `scottDInftyStructurallyAlgebraic`, `isAlgebraicVdcpo_scottDInfty`: nontriviality (`D_∞` has at
  least two distinct elements `⊥ ≠ ε_{0,∞}(η(⋆))`), small compact basis, and structural
  algebraicity of `D_∞`.

## Source correspondence

- §5.1 (Definitions `D_n`, `(ε_n, π_n)`, `(ε_{n,m}, π_{n,m})`, `D_∞`) →
  `ScottStage`, `scottStepEp`, `scottEps`, `scottPi`, `scottDiagram`, `scottEpsLe`, `scottPiLe`,
  `ScottDInfty`, `scottEpsInfty`, `scottPiInfty`, `scottEpPairInfty`
- §5.1 (`pi-is-strict`, Proposition "`D_∞` is pointed", `mainmatter/applications.tex`, lines
  169–185) → `isStrictMap_scottPi`, `isStrictMap_scottPiLe`, `instOrderBotScottDInfty`
- §5.1 (`Phi-commutes-with-epsilons`, `Phi-alt`) → `scottPhiStage`,
  `scottPhiStage_comp_scottEps`, `scottPhiStage_comp_scottEpsLe`, `scottPhi`,
  `scottPhi_unique_colimit`, `scottPhi_eq_succ_dirSup`
- §5.1 (`Psi-commutes-with-pis`, `Psi-alt`) → `scottPsiStage`,
  `scottPi_comp_scottPsiStage`, `scottPiLe_comp_scottPsiStage`, `scottPsi`,
  `scottPsi_unique_limit`, `scottPsi_eq_succ_dirSup`
- §5.1 (`isomorphic-to-self-exponential`, Remark at lines 342–350, and Theorem "Scott's `D_∞`
  has a small compact basis" at lines 352–371) → `scottPsi_scottPhi`, `scottPhi_scottPsi`,
  `scottDInftyIso`, `scottElemTop_ne_bot`, `instNontrivialScottDInfty`,
  `instIsVSupLatticeScottStage`, `scottStageSmallCompactBasis`, `scottDInftySmallCompactBasis`,
  `scottDInftyStructurallyAlgebraic`, `isAlgebraicVdcpo_scottDInfty`

## Formalization Notes

None.
-/

@[expose] public section
namespace Papers.arxiv_2301_12405

/-! ## Stage pointed `0`-dcpos `D_n : Type 1` and step embedding-projection pairs `(ε_n, π_n)` -/

/-- Inductively defined bundled pointed `Type 0`-dcpos `D_n` in `Type 1`:
`D_0 = Lifting.{0, 0} PUnit.{1}` and `D_{n+1} = VScottHom.{0} D_n D_n`. -/
@[reducible] def scottStageBundled : ℕ → BundledPointedVdcpo.{0, 1}
  | 0 => { carrier := Lifting.{0, 0} PUnit.{1} }
  | n + 1 =>
    let Dn := scottStageBundled n
    { carrier := VScottHom.{0} Dn.carrier Dn.carrier }

/-- Underlying `Type 1` carrier `D_n` of the `n`-th stage in Scott's `D_∞` construction. -/
abbrev ScottStage (n : ℕ) : Type 1 := (scottStageBundled n).carrier

/-- Pointwise partial order instance on `ScottStage n`. -/
instance instPartialOrderScottStage (n : ℕ) : PartialOrder (ScottStage n) :=
  (scottStageBundled n).instPartialOrder

/-- `Type 0`-directed completeness instance on `ScottStage n`. -/
instance instIsVdcpoScottStage (n : ℕ) : IsVdcpo.{0, 1} (ScottStage n) :=
  (scottStageBundled n).instIsVdcpo

/-- Least-element (`OrderBot`) instance on `ScottStage n`. -/
instance instOrderBotScottStage (n : ℕ) : OrderBot (ScottStage n) :=
  (scottStageBundled n).instOrderBot

theorem scottStage_zero : ScottStage 0 = Lifting.{0, 0} PUnit.{1} := rfl

theorem scottStage_succ (n : ℕ) :
    ScottStage (n + 1) = VScottHom.{0} (ScottStage n) (ScottStage n) := rfl

/-- Base-stage embedding-projection pair `(ε_0, π_0)` from `D_0` to `D_1 = D_0^{D_0}`, where
`ε_0(x) = const_x` and `π_0(f) = f(⊥)`. -/
def scottStepEpZero : EpPair.{0} (ScottStage 0) (ScottStage 1) where
  emb := curryScottHom VScottHom.fst
  proj := evalAtScottHom (⊥ : ScottStage 0)
  proj_emb _ := rfl
  emb_proj_le f _ := f.monotone bot_le

/-- Inductively defined embedding-projection pairs `(ε_n, π_n) : EpPair.{0} (ScottStage n)
(ScottStage (n + 1))` for all `n : ℕ`: `(ε_0, π_0) = scottStepEpZero`, and `(ε_{n+1}, π_{n+1})`
conjugates endomaps on `D_n` and `D_{n+1}` by `(ε_n, π_n)`. -/
def scottStepEp : ∀ n : ℕ, EpPair.{0} (ScottStage n) (ScottStage (n + 1))
  | 0 => scottStepEpZero
  | n + 1 => (scottStepEp n).vScottHom (scottStepEp n)

/-- Step embedding `ε_n : VScottHom.{0} (ScottStage n) (ScottStage (n + 1))`. -/
def scottEps (n : ℕ) : VScottHom.{0} (ScottStage n) (ScottStage (n + 1)) := (scottStepEp n).emb

/-- Step projection `π_n : VScottHom.{0} (ScottStage (n + 1)) (ScottStage n)`. -/
def scottPi (n : ℕ) : VScottHom.{0} (ScottStage (n + 1)) (ScottStage n) := (scottStepEp n).proj

@[simp] theorem scottStepEp_emb (n : ℕ) : (scottStepEp n).emb = scottEps n := rfl
@[simp] theorem scottStepEp_proj (n : ℕ) : (scottStepEp n).proj = scottPi n := rfl

@[simp] theorem scottEps_zero_apply (x y : ScottStage 0) : scottEps 0 x y = x := rfl
theorem scottPi_zero_apply (f : ScottStage 1) : scottPi 0 f = f ⊥ := rfl

@[simp] theorem scottEps_succ_apply (n : ℕ) (f : ScottStage (n + 1)) (x : ScottStage (n + 1)) :
    scottEps (n + 1) f x = scottEps n (f (scottPi n x)) := rfl

theorem scottPi_succ_apply (n : ℕ) (g : ScottStage (n + 2)) (x : ScottStage n) :
    scottPi (n + 1) g x = scottPi n (g (scottEps n x)) := rfl

theorem scottPi_scottEps (n : ℕ) (x : ScottStage n) : scottPi n (scottEps n x) = x :=
  (scottStepEp n).proj_emb x

theorem scottEps_scottPi_le (n : ℕ) (y : ScottStage (n + 1)) : scottEps n (scottPi n y) ≤ y :=
  (scottStepEp n).emb_proj_le y

/-! ## Diagram `(ε_{n,m}, π_{n,m})`, bilimit `ScottDInfty`, strictness, and pointedness -/

/-- Sequential `ℕ`-indexed diagram of `Type 0`-dcpos `(ScottStage n)_{n : ℕ}` generated by
`scottStepEp`. -/
def scottDiagram : EpDiagram.{0, 1} ℕ ScottStage := EpDiagram.ofNatChain scottStepEp

/-- Composite embedding `ε_{n,m} : VScottHom.{0} (ScottStage n) (ScottStage m)` for `n ≤ m`. -/
def scottEpsLe {n m : ℕ} (h : n ≤ m) : VScottHom.{0} (ScottStage n) (ScottStage m) :=
  (scottDiagram.ep h).emb

/-- Composite projection `π_{n,m} : VScottHom.{0} (ScottStage m) (ScottStage n)` for `n ≤ m`. -/
def scottPiLe {n m : ℕ} (h : n ≤ m) : VScottHom.{0} (ScottStage m) (ScottStage n) :=
  (scottDiagram.ep h).proj

@[simp] theorem scottEpsLe_refl (n : ℕ) (h : n ≤ n) : scottEpsLe h = VScottHom.id := by
  simp [scottEpsLe, scottDiagram]

@[simp] theorem scottPiLe_refl (n : ℕ) (h : n ≤ n) : scottPiLe h = VScottHom.id := by
  simp [scottPiLe, scottDiagram]

@[simp] theorem scottEpsLe_succ (n : ℕ) (h : n ≤ n + 1 := Nat.le_succ n) :
    scottEpsLe h = scottEps n := by
  simp [scottEpsLe, scottDiagram]

@[simp] theorem scottPiLe_succ (n : ℕ) (h : n ≤ n + 1 := Nat.le_succ n) :
    scottPiLe h = scottPi n := by
  simp [scottPiLe, scottDiagram]

/-- Scott's `D_∞ : Type 1`, constructed predicatively as the bilimit `DcpoBilimit scottDiagram`. -/
abbrev ScottDInfty : Type 1 := DcpoBilimit scottDiagram

/-- Canonical `0`-Scott continuous embedding `ε_{n,∞} : D_n → D_∞`. -/
noncomputable def scottEpsInfty (n : ℕ) : VScottHom.{0} (ScottStage n) ScottDInfty :=
  epsInfty scottDiagram isDirectedPreorder_nat n

/-- Canonical `0`-Scott continuous projection `π_{n,∞} : D_∞ → D_n`. -/
def scottPiInfty (n : ℕ) : VScottHom.{0} ScottDInfty (ScottStage n) :=
  piInfty scottDiagram n

/-- Bundled embedding-projection pair `(ε_{n,∞}, π_{n,∞})` from `D_n` to `D_∞`. -/
noncomputable def scottEpPairInfty (n : ℕ) : EpPair.{0} (ScottStage n) ScottDInfty :=
  epPairInfty scottDiagram isDirectedPreorder_nat n

@[simp] theorem scottPiInfty_apply (n : ℕ) (σ : ScottDInfty) : scottPiInfty n σ = σ n := rfl

@[simp] theorem scottEpsInfty_apply_self (n : ℕ) (x : ScottStage n) :
    scottEpsInfty n x n = x :=
  piInfty_epsInfty scottDiagram isDirectedPreorder_nat n x

theorem scottPiInfty_scottEpsInfty (n : ℕ) (x : ScottStage n) :
    scottPiInfty n (scottEpsInfty n x) = x :=
  scottEpsInfty_apply_self n x

theorem scottEpsInfty_scottPiInfty_le (n : ℕ) (σ : ScottDInfty) :
    scottEpsInfty n (scottPiInfty n σ) ≤ σ :=
  epsInfty_piInfty_le scottDiagram isDirectedPreorder_nat n σ

theorem scottEpsInfty_scottEps_apply (n : ℕ) (x : ScottStage n) :
    scottEpsInfty (n + 1) (scottEps n x) = scottEpsInfty n x := by
  rw [← scottEpsLe_succ n]
  exact epsInfty_emb_apply scottDiagram isDirectedPreorder_nat (Nat.le_succ n) x

theorem scottPi_scottPiInfty_apply (n : ℕ) (σ : ScottDInfty) :
    scottPi n (scottPiInfty (n + 1) σ) = scottPiInfty n σ := by
  rw [← scottPiLe_succ n]
  exact proj_piInfty_apply scottDiagram (Nat.le_succ n) σ

/-- Every single-step projection `π_n : D_{n+1} → D_n` is strict (`π_n(⊥) = ⊥`). -/
theorem isStrictMap_scottPi : ∀ n : ℕ, IsStrictMap (scottPi n)
  | 0 => rfl
  | n + 1 => VScottHom.ext fun _ ↦ isStrictMap_scottPi n

/-- Every composite projection `π_{n,m} : D_m → D_n` (`n ≤ m`) is strict. -/
theorem isStrictMap_scottPiLe {n m : ℕ} (h : n ≤ m) : IsStrictMap (scottPiLe h) :=
  EpDiagram.isStrictMap_ofNatChain_proj scottStepEp isStrictMap_scottPi h

/-- Pointed `OrderBot` structure on `ScottDInfty` with `(⊥ : ScottDInfty) n = ⊥` for all `n : ℕ`. -/
instance instOrderBotScottDInfty : OrderBot ScottDInfty :=
  DcpoBilimit.orderBotOfStrict scottDiagram fun ⦃_ _⦄ h ↦ isStrictMap_scottPiLe h

@[simp] theorem scottDInfty_bot_apply (n : ℕ) : (⊥ : ScottDInfty) n = ⊥ := rfl

/-! ## Helper lemmas for shifted and diagonal `ℕ`-indexed directed suprema -/

/-- Every monotone `ℕ`-indexed sequence in a poset `E` is a directed family. -/
theorem isDirectedFamily_of_monotone_nat {E : Type 1} [PartialOrder E]
    {c : ℕ → E} (hc : Monotone c) : IsDirectedFamily c :=
  isDirectedPreorder_nat.comp_monotone hc

private theorem dirSup_congr_eq {E : Type 1} [PartialOrder E] [IsVdcpo.{0} E] {I : Type 0}
    {α β : I → E} (hα : IsDirectedFamily α) (hβ : IsDirectedFamily β) (h : ∀ i, α i = β i) :
    dirSup α hα = dirSup β hβ :=
  le_antisymm (dirSup_mono hα hβ fun i ↦ (h i).le) (dirSup_mono hβ hα fun i ↦ (h i).ge)

private theorem dirSup_nat_shift_succ {E : Type 1} [PartialOrder E] [IsVdcpo.{0} E]
    {c : ℕ → E} (hc : Monotone c) :
    dirSup (fun n : ℕ ↦ c (n + 1))
        (isDirectedFamily_of_monotone_nat (fun _ _ h ↦ hc (Nat.add_le_add_right h 1))) =
      dirSup c (isDirectedFamily_of_monotone_nat hc) := by
  let hd1 := isDirectedFamily_of_monotone_nat (c := fun n ↦ c (n + 1))
    (fun _ _ h ↦ hc (Nat.add_le_add_right h 1))
  let hd0 := isDirectedFamily_of_monotone_nat hc
  refine le_antisymm (dirSup_le _ hd1 fun n ↦ le_dirSup c hd0 (n + 1)) (dirSup_le c hd0 fun n ↦ ?_)
  cases n with
  | zero => exact (hc (Nat.zero_le 1)).trans (le_dirSup (fun k ↦ c (k + 1)) hd1 0)
  | succ k => exact le_dirSup (fun m ↦ c (m + 1)) hd1 k

private theorem dirSup_nat_diag {E : Type 1} [PartialOrder E] [IsVdcpo.{0} E]
    {F : ℕ → ℕ → E} (hF : ∀ ⦃n₁ n₂ m₁ m₂ : ℕ⦄, n₁ ≤ n₂ → m₁ ≤ m₂ → F n₁ m₁ ≤ F n₂ m₂) :
    let hRow := fun n ↦ isDirectedFamily_of_monotone_nat (c := F n) (fun _ _ hm ↦ hF le_rfl hm)
    let hOuter := isDirectedFamily_of_monotone_nat
      (c := fun n ↦ dirSup (F n) (hRow n)) (fun _ _ hn ↦ dirSup_mono _ _ fun _ ↦ hF hn le_rfl)
    let hDiag := isDirectedFamily_of_monotone_nat (c := fun n ↦ F n n) (fun _ _ h ↦ hF h h)
    dirSup (fun n ↦ dirSup (F n) (hRow n)) hOuter = dirSup (fun n ↦ F n n) hDiag := by
  intro hRow hOuter hDiag
  refine le_antisymm
    (dirSup_le _ hOuter fun n ↦ dirSup_le _ (hRow n) fun m ↦
      (hF (Nat.le_max_left n m) (Nat.le_max_right n m)).trans
        (le_dirSup (fun k ↦ F k k) hDiag (max n m)))
    (dirSup_le _ hDiag fun n ↦
      (le_dirSup (F n) (hRow n) n).trans (le_dirSup (fun k ↦ dirSup (F k) (hRow k)) hOuter n))

/-! ## Colimit map `Φ : D_∞ → D_∞^{D_∞}` and limit map `Ψ : D_∞^{D_∞} → D_∞` -/

/-- Stage cocone maps `Φ_n : D_n → D_∞^{D_∞}` defined by `Φ_{n+1}(f) = ε_{n,∞} ∘ f ∘ π_{n,∞}`
and `Φ_0 = Φ_1 ∘ ε_0`. -/
noncomputable def scottPhiStage :
    ∀ n : ℕ, VScottHom.{0} (ScottStage n) (VScottHom.{0} ScottDInfty ScottDInfty)
  | 0 => (conjScottHom (scottPiInfty 0) (scottEpsInfty 0)).comp (scottEps 0)
  | n + 1 => conjScottHom (scottPiInfty n) (scottEpsInfty n)

theorem scottPhiStage_succ_apply (n : ℕ) (f : ScottStage (n + 1)) (σ : ScottDInfty) :
    scottPhiStage (n + 1) f σ = scottEpsInfty n (f (scottPiInfty n σ)) := rfl

theorem scottPhiStage_zero_eq : scottPhiStage 0 = (scottPhiStage 1).comp (scottEps 0) := rfl

/-- Single-step cocone commutativity `Φ_{n+1} ∘ ε_n = Φ_n` for every `n : ℕ`. -/
theorem scottPhiStage_comp_scottEps :
    ∀ n : ℕ, (scottPhiStage (n + 1)).comp (scottEps n) = scottPhiStage n
  | 0 => rfl
  | n + 1 => VScottHom.ext fun f ↦ VScottHom.ext fun σ ↦ by
      change scottEpsInfty (n + 1) (scottEps n (f (scottPi n (scottPiInfty (n + 1) σ)))) =
        scottEpsInfty n (f (scottPiInfty n σ))
      rw [scottPi_scottPiInfty_apply, scottEpsInfty_scottEps_apply]

/-- General cocone commutativity `Φ_m ∘ ε_{n,m} = Φ_n` whenever `n ≤ m`. -/
theorem scottPhiStage_comp_scottEpsLe {n m : ℕ} (h : n ≤ m) :
    (scottPhiStage m).comp (scottEpsLe h) = scottPhiStage n :=
  EpDiagram.ofNatChain_cocone_of_succ scottStepEp scottPhiStage scottPhiStage_comp_scottEps h

/-- Canonical Scott continuous map `Φ : D_∞ → D_∞^{D_∞}` induced by the cocone `scottPhiStage`
via the colimit universal property of `ScottDInfty`. -/
noncomputable def scottPhi : VScottHom.{0} ScottDInfty (VScottHom.{0} ScottDInfty ScottDInfty) :=
  bilimitColimitDesc scottDiagram isDirectedPreorder_nat scottPhiStage
    fun ⦃_ _⦄ h ↦ scottPhiStage_comp_scottEpsLe h

@[simp] theorem scottPhi_comp_scottEpsInfty (n : ℕ) :
    scottPhi.comp (scottEpsInfty n) = scottPhiStage n :=
  bilimitColimitDesc_comp_epsInfty scottDiagram isDirectedPreorder_nat scottPhiStage
    (fun ⦃_ _⦄ h ↦ scottPhiStage_comp_scottEpsLe h) n

/-- Uniqueness of `scottPhi` as the colimit mediating morphism for `scottPhiStage`. -/
theorem scottPhi_unique_colimit :
    (∀ n : ℕ, scottPhi.comp (scottEpsInfty n) = scottPhiStage n) ∧
      ∀ k : VScottHom.{0} ScottDInfty (VScottHom.{0} ScottDInfty ScottDInfty),
        (∀ n : ℕ, k.comp (scottEpsInfty n) = scottPhiStage n) → k = scottPhi := by
  obtain ⟨w, _, hw⟩ := bilimit_is_colimit scottDiagram isDirectedPreorder_nat scottPhiStage
    (fun ⦃_ _⦄ h ↦ scottPhiStage_comp_scottEpsLe h)
  exact ⟨scottPhi_comp_scottEpsInfty,
    fun k hk ↦ (hw k hk).trans (hw scottPhi scottPhi_comp_scottEpsInfty).symm⟩

theorem monotone_scottPhiStage_succ_eval (σ : ScottDInfty) :
    Monotone (fun n : ℕ ↦ scottPhiStage (n + 1) (σ (n + 1))) :=
  fun _ _ h ↦ coconeEval_mono scottDiagram scottPhiStage
    (fun ⦃_ _⦄ hij ↦ scottPhiStage_comp_scottEpsLe hij) σ (Nat.add_le_add_right h 1)

/-- Shifted supremum formula `Φ(σ) = ⨆_{n : ℕ} Φ_{n+1}(σ_{n+1})` for the colimit map `scottPhi`. -/
theorem scottPhi_eq_succ_dirSup (σ : ScottDInfty) :
    scottPhi σ = dirSup (fun n : ℕ ↦ scottPhiStage (n + 1) (σ (n + 1)))
      (isDirectedFamily_of_monotone_nat (monotone_scottPhiStage_succ_eval σ)) :=
  (dirSup_nat_shift_succ (coconeEval_mono scottDiagram scottPhiStage
    (fun ⦃_ _⦄ h ↦ scottPhiStage_comp_scottEpsLe h) σ)).symm

/-- Stage cone maps `Ψ_n : D_∞^{D_∞} → D_n` defined by `Ψ_{n+1}(f) = π_{n,∞} ∘ f ∘ ε_{n,∞}`
and `Ψ_0 = π_0 ∘ Ψ_1`. -/
noncomputable def scottPsiStage :
    ∀ n : ℕ, VScottHom.{0} (VScottHom.{0} ScottDInfty ScottDInfty) (ScottStage n)
  | 0 => (scottPi 0).comp (conjScottHom (scottEpsInfty 0) (scottPiInfty 0))
  | n + 1 => conjScottHom (scottEpsInfty n) (scottPiInfty n)

theorem scottPsiStage_succ_apply (n : ℕ) (f : VScottHom.{0} ScottDInfty ScottDInfty)
    (x : ScottStage n) :
    scottPsiStage (n + 1) f x = scottPiInfty n (f (scottEpsInfty n x)) := rfl

theorem scottPsiStage_zero_eq : scottPsiStage 0 = (scottPi 0).comp (scottPsiStage 1) := rfl

/-- Single-step cone commutativity `π_n ∘ Ψ_{n+1} = Ψ_n` for every `n : ℕ`. -/
theorem scottPi_comp_scottPsiStage :
    ∀ n : ℕ, (scottPi n).comp (scottPsiStage (n + 1)) = scottPsiStage n
  | 0 => rfl
  | n + 1 => VScottHom.ext fun f ↦ VScottHom.ext fun x ↦ by
      change scottPi n (scottPiInfty (n + 1) (f (scottEpsInfty (n + 1) (scottEps n x)))) =
        scottPiInfty n (f (scottEpsInfty n x))
      rw [scottEpsInfty_scottEps_apply, scottPi_scottPiInfty_apply]

/-- General cone commutativity `π_{n,m} ∘ Ψ_m = Ψ_n` whenever `n ≤ m`. -/
theorem scottPiLe_comp_scottPsiStage {n m : ℕ} (h : n ≤ m) :
    (scottPiLe h).comp (scottPsiStage m) = scottPsiStage n :=
  EpDiagram.ofNatChain_cone_of_succ scottStepEp scottPsiStage scottPi_comp_scottPsiStage h

/-- Canonical Scott continuous map `Ψ : D_∞^{D_∞} → D_∞` induced by the cone `scottPsiStage`
via the limit universal property of `ScottDInfty`. -/
noncomputable def scottPsi : VScottHom.{0} (VScottHom.{0} ScottDInfty ScottDInfty) ScottDInfty :=
  bilimitLimitDesc scottDiagram scottPsiStage fun ⦃_ _⦄ h ↦ scottPiLe_comp_scottPsiStage h

@[simp] theorem scottPsi_apply (f : VScottHom.{0} ScottDInfty ScottDInfty) (n : ℕ) :
    scottPsi f n = scottPsiStage n f := rfl

@[simp] theorem scottPiInfty_comp_scottPsi (n : ℕ) :
    (scottPiInfty n).comp scottPsi = scottPsiStage n :=
  piInfty_comp_bilimitLimitDesc scottDiagram scottPsiStage
    (fun ⦃_ _⦄ h ↦ scottPiLe_comp_scottPsiStage h) n

/-- Uniqueness of `scottPsi` as the limit mediating morphism for `scottPsiStage`. -/
theorem scottPsi_unique_limit :
    (∀ n : ℕ, (scottPiInfty n).comp scottPsi = scottPsiStage n) ∧
      ∀ k : VScottHom.{0} (VScottHom.{0} ScottDInfty ScottDInfty) ScottDInfty,
        (∀ n : ℕ, (scottPiInfty n).comp k = scottPsiStage n) → k = scottPsi := by
  obtain ⟨w, _, hw⟩ := bilimit_is_limit scottDiagram scottPsiStage
    (fun ⦃_ _⦄ h ↦ scottPiLe_comp_scottPsiStage h)
  exact ⟨scottPiInfty_comp_scottPsi,
    fun k hk ↦ (hw k hk).trans (hw scottPsi scottPiInfty_comp_scottPsi).symm⟩

theorem monotone_scottEpsInfty_succ_eval (σ : ScottDInfty) :
    Monotone (fun n : ℕ ↦ scottEpsInfty (n + 1) (σ (n + 1))) :=
  fun _ _ h ↦ epsInfty_eval_mono scottDiagram isDirectedPreorder_nat σ (Nat.add_le_add_right h 1)

private theorem dirSup_scottEpsInfty_succ_eval (σ : ScottDInfty) :
    dirSup (fun n : ℕ ↦ scottEpsInfty (n + 1) (σ (n + 1)))
      (isDirectedFamily_of_monotone_nat (monotone_scottEpsInfty_succ_eval σ)) = σ :=
  (dirSup_nat_shift_succ (monotone_epsInfty_eval scottDiagram isDirectedPreorder_nat σ)).trans
    (dirSup_epsInfty_eval scottDiagram isDirectedPreorder_nat σ)

/-- Shifted supremum formula `Ψ(f) = ⨆_{n : ℕ} ε_{n+1,∞}(Ψ_{n+1}(f))` for `scottPsi`. -/
theorem scottPsi_eq_succ_dirSup (f : VScottHom.{0} ScottDInfty ScottDInfty) :
    scottPsi f = dirSup (fun n : ℕ ↦ scottEpsInfty (n + 1) (scottPsiStage (n + 1) f))
      (isDirectedFamily_of_monotone_nat (monotone_scottEpsInfty_succ_eval (scottPsi f))) :=
  (dirSup_scottEpsInfty_succ_eval (scottPsi f)).symm

/-! ## Self-exponential isomorphism `D_∞ ≅ D_∞^{D_∞}` -/

private theorem scottPsiStage_scottPhiStage_succ (n : ℕ) (g : ScottStage (n + 1)) :
    scottPsiStage (n + 1) (scottPhiStage (n + 1) g) = g :=
  VScottHom.ext fun x ↦ by
    change scottPiInfty n (scottEpsInfty n (g (scottPiInfty n (scottEpsInfty n x)))) = g x
    rw [scottPiInfty_scottEpsInfty, scottPiInfty_scottEpsInfty]

/-- Left-inverse law `Ψ(Φ(σ)) = σ` for every `σ : ScottDInfty`, proved from the shifted supremum
formulas for `Φ` and `Ψ`, Scott continuity of `Ψ`, diagonal cofinality on `ℕ × ℕ`, and
`π_{n,∞} ∘ ε_{n,∞} = id`. -/
theorem scottPsi_scottPhi (σ : ScottDInfty) : scottPsi (scottPhi σ) = σ := by
  have hF : ∀ ⦃n₁ n₂ m₁ m₂ : ℕ⦄, n₁ ≤ n₂ → m₁ ≤ m₂ →
      scottEpsInfty (m₁ + 1) (scottPsiStage (m₁ + 1) (scottPhiStage (n₁ + 1) (σ (n₁ + 1)))) ≤
        scottEpsInfty (m₂ + 1) (scottPsiStage (m₂ + 1) (scottPhiStage (n₂ + 1) (σ (n₂ + 1)))) :=
    fun _ _ _ _ hn hm ↦
      ((scottEpsInfty _).monotone ((scottPsiStage _).monotone
        (monotone_scottPhiStage_succ_eval σ hn))).trans
        (monotone_scottEpsInfty_succ_eval (scottPsi (scottPhiStage _ (σ _))) hm)
  rw [scottPhi_eq_succ_dirSup σ, scottPsi.map_dirSup]
  refine (dirSup_congr_eq _ _ fun n ↦ scottPsi_eq_succ_dirSup _).trans
    ((dirSup_nat_diag hF).trans ?_)
  exact (dirSup_congr_eq _ (isDirectedFamily_of_monotone_nat (monotone_scottEpsInfty_succ_eval σ))
    fun n ↦ congrArg (scottEpsInfty (n + 1))
      (scottPsiStage_scottPhiStage_succ n (σ (n + 1)))).trans
    (dirSup_scottEpsInfty_succ_eval σ)

/-- Right-inverse law `Φ(Ψ(f)) = f` for every `f : VScottHom.{0} ScottDInfty ScottDInfty`, proved
from the shifted supremum formulas for `Ψ` and `Φ`, Scott continuity, diagonal cofinality, and
`⨆_{n : ℕ} ε_{n,∞}(π_{n,∞}(σ)) = σ`. -/
theorem scottPhi_scottPsi (f : VScottHom.{0} ScottDInfty ScottDInfty) :
    scottPhi (scottPsi f) = f := by
  have hle_stage : ∀ n : ℕ,
      scottPhiStage (n + 1) ((scottPsi f) (n + 1)) ≤ f := fun n σ ↦ by
    change scottEpsInfty n (scottPiInfty n (f (scottEpsInfty n (scottPiInfty n σ)))) ≤ f σ
    exact (scottEpsInfty_scottPiInfty_le n _).trans
      (f.monotone (scottEpsInfty_scottPiInfty_le n σ))
  have h_le : scottPhi (scottPsi f) ≤ f := by
    rw [scottPhi_eq_succ_dirSup (scottPsi f)]
    exact dirSup_le _ _ hle_stage
  refine le_antisymm h_le fun σ ↦ ?_
  have hle_rhs : ∀ n : ℕ,
      scottPhiStage (n + 1) ((scottPsi f) (n + 1)) σ ≤ scottPhi (scottPsi f) σ := fun n ↦ by
    have hsup : scottPhiStage (n + 1) ((scottPsi f) (n + 1)) ≤ scottPhi (scottPsi f) := by
      rw [scottPhi_eq_succ_dirSup (scottPsi f)]
      exact le_dirSup (fun k : ℕ ↦ scottPhiStage (k + 1) ((scottPsi f) (k + 1)))
        (isDirectedFamily_of_monotone_nat (monotone_scottPhiStage_succ_eval (scottPsi f))) n
    exact hsup σ
  conv_lhs => rw [← dirSup_epsInfty_eval scottDiagram isDirectedPreorder_nat σ]
  rw [f.map_dirSup]
  refine dirSup_le _ _ fun m ↦ ?_
  let z : ScottDInfty := f (epsInfty scottDiagram isDirectedPreorder_nat m (σ m))
  change z ≤ scottPhi (scottPsi f) σ
  rw [← dirSup_epsInfty_eval scottDiagram isDirectedPreorder_nat z]
  refine dirSup_le _ _ fun k ↦ ?_
  let n : ℕ := max m k
  have hmn : m ≤ n := Nat.le_max_left m k
  have hkn : k ≤ n := Nat.le_max_right m k
  have hz_le : z ≤ f (scottEpsInfty n (scottPiInfty n σ)) :=
    f.monotone (epsInfty_eval_mono scottDiagram isDirectedPreorder_nat σ hmn)
  calc epsInfty scottDiagram isDirectedPreorder_nat k (z k)
      ≤ epsInfty scottDiagram isDirectedPreorder_nat n (z n) :=
          epsInfty_eval_mono scottDiagram isDirectedPreorder_nat z hkn
    _ ≤ scottEpsInfty n (scottPiInfty n (f (scottEpsInfty n (scottPiInfty n σ)))) :=
          (scottEpsInfty n).monotone (hz_le n)
    _ = scottPhiStage (n + 1) ((scottPsi f) (n + 1)) σ := rfl
    _ ≤ scottPhi (scottPsi f) σ := hle_rhs n

/-- Scott's reflexive `0`-dcpo isomorphism `D_∞ ≅ D_∞^{D_∞}` in `Type 1`. -/
noncomputable def scottDInftyIso :
    VdcpoIso.{0} ScottDInfty (VScottHom.{0} ScottDInfty ScottDInfty) where
  toHom := scottPhi
  invHom := scottPsi
  left_inv := scottPsi_scottPhi
  right_inv := scottPhi_scottPsi

@[simp] theorem scottDInftyIso_apply (σ : ScottDInfty) : scottDInftyIso σ = scottPhi σ := rfl
@[simp] theorem scottDInftyIso_symm_apply (f : VScottHom.{0} ScottDInfty ScottDInfty) :
    scottDInftyIso.symm f = scottPsi f := rfl

/-! ## Untyped `λ`-calculus operations, nontriviality, and small compact basis -/

/-- Untyped application `(x, y) ↦ Φ(x)(y)` on `ScottDInfty`. -/
noncomputable def scottApp (x y : ScottDInfty) : ScottDInfty := scottPhi x y

/-- Untyped `λ`-abstraction `Ψ(f)` of a Scott continuous endofunction `f` on `ScottDInfty`. -/
noncomputable def scottLam (f : VScottHom.{0} ScottDInfty ScottDInfty) : ScottDInfty := scottPsi f

/-- `β`-conversion `scottApp (scottLam f) x = f x` in `ScottDInfty`. -/
@[simp] theorem scottBeta (f : VScottHom.{0} ScottDInfty ScottDInfty) (x : ScottDInfty) :
    scottApp (scottLam f) x = f x :=
  congrArg (· x) (scottPhi_scottPsi f)

/-- `η`-conversion `scottLam (scottPhi u) = u` in `ScottDInfty`. -/
@[simp] theorem scottEta (u : ScottDInfty) : scottLam (scottPhi u) = u :=
  scottPsi_scottPhi u

/-- Bundled Scott continuous self-application map `x ↦ scottApp x x` on `ScottDInfty`. -/
noncomputable def scottSelfApp : VScottHom.{0} ScottDInfty ScottDInfty :=
  evalScottHom.comp (VScottHom.prodMk scottPhi VScottHom.id)

@[simp] theorem scottSelfApp_apply (x : ScottDInfty) : scottSelfApp x = scottApp x x := rfl

/-- Total defined element `η(⋆) : D_0` at the base stage `ScottStage 0`. -/
def scottTop0 : ScottStage 0 := Lifting.eta.{0, 0} PUnit.unit

/-- Non-bottom element `ε_{0,∞}(η(⋆))` witnessing nontriviality of `ScottDInfty`. -/
noncomputable def scottElemTop : ScottDInfty := scottEpsInfty 0 scottTop0

theorem scottTop0_ne_bot : scottTop0 ≠ ⊥ := Lifting.eta_ne_bot PUnit.unit

/-- `ScottDInfty` is not the trivial one-element dcpo: `ε_{0,∞}(η(⋆)) ≠ ⊥`. -/
theorem scottElemTop_ne_bot : scottElemTop ≠ ⊥ := fun h ↦
  scottTop0_ne_bot <| by
    have h0 : scottPiInfty 0 scottElemTop = scottPiInfty 0 ⊥ := congrArg (scottPiInfty 0) h
    rw [scottElemTop, scottPiInfty_scottEpsInfty] at h0
    exact h0

/-- Nontriviality instance on `ScottDInfty`. -/
instance instNontrivialScottDInfty : Nontrivial ScottDInfty :=
  ⟨⟨⊥, scottElemTop, scottElemTop_ne_bot.symm⟩⟩

/-- Every stage `ScottStage n` is a `Type 0`-sup-lattice (`D_0 ≅ Ω_0` and `D_{n+1} = D_n^{D_n}`). -/
instance instIsVSupLatticeScottStage : ∀ n : ℕ, IsVSupLattice.{0, 1} (ScottStage n)
  | 0 => inferInstanceAs (IsVSupLattice.{0, 1} (Lifting.{0, 0} PUnit.{1}))
  | n + 1 =>
    let _ : IsVSupLattice.{0, 1} (ScottStage n) := instIsVSupLatticeScottStage n
    inferInstanceAs (IsVSupLattice.{0, 1} (VScottHom.{0} (ScottStage n) (ScottStage n)))

/-- Inductively constructed small compact basis for every stage `ScottStage n`. -/
noncomputable def scottStageSmallCompactBasis : ∀ n : ℕ, SmallCompactBasis.{0, 1} (ScottStage n)
  | 0 => liftingSmallCompactBasis.{0} PUnit.{1}
  | n + 1 =>
    let _ : IsVSupLattice.{0, 1} (ScottStage n) := instIsVSupLatticeScottStage n
    expSmallCompactBasis (scottStageSmallCompactBasis n) (scottStageSmallCompactBasis n)

/-- Specified small compact basis on Scott's `D_∞`, assembled as the bilimit compact basis across
all finite stages `ScottStage n`. -/
noncomputable def scottDInftySmallCompactBasis : SmallCompactBasis.{0, 1} ScottDInfty :=
  bilimitSmallCompactBasis scottDiagram isDirectedPreorder_nat scottStageSmallCompactBasis

/-- Structural algebraicity of Scott's `D_∞`. -/
noncomputable def scottDInftyStructurallyAlgebraic : StructurallyAlgebraic.{0, 1} ScottDInfty :=
  scottDInftySmallCompactBasis.toStructurallyAlgebraic

/-- Scott's `D_∞` has an unspecified small compact basis. -/
theorem hasUnspecifiedSmallCompactBasis_scottDInfty :
    HasUnspecifiedSmallCompactBasis.{0, 1} ScottDInfty :=
  scottDInftySmallCompactBasis.hasUnspecifiedSmallCompactBasis

/-- Scott's `D_∞` is an algebraic `Type 0`-dcpo. -/
theorem isAlgebraicVdcpo_scottDInfty : IsAlgebraicVdcpo.{0, 1} ScottDInfty :=
  scottDInftyStructurallyAlgebraic.isAlgebraicVdcpo

end Papers.arxiv_2301_12405
