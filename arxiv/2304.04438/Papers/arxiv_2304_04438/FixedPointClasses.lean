module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charlotte Deconinck, Karel Dekimpe,
   "Nielsen numbers of affine n-valued maps on nilmanifolds", arXiv:2304.04438,
   https://arxiv.org/abs/2304.04438. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.FixedPoints.MultivaluedNielsen
public import PaperLib.GroupTheory.Nilpotent.TwistedConjugacy

/-!
# Sections 2 and 6.0: Fixed-Point Classes, Reidemeister Decomposition, and Irreducible Components

Formalizes Section 2 (`main.tex`, lines 83–205) and Section 6.0 (`main.tex`, lines 1203–1225,
Proposition 6.1) of Charlotte Deconinck and Karel Dekimpe, *Nielsen numbers of affine $n$-valued
maps on nilmanifolds* (`arXiv:2304.04438v1`), in standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

public section
namespace Papers.arxiv_2304_04438

open ContinuousMap Set Topology PaperLib.Topology
open CoveringOrbitConfigurationSpace
universe u v

/-! ### 1. Configuration Spaces and $n$-Valued Maps (Section 2, lines 83–100) -/

/-- Ordered configuration space $F_n(X)$ of `n` pairwise distinct points in `X`. -/
abbrev orderedConfigSpace (X : Type u) (n : ℕ) : Type u := OrderedConfigurationSpace X (Fin n)
/-- Unordered configuration space $D_n(X)$ as the $\Sigma_n$-orbit quotient of $F_n(X)$. -/
abbrev unorderedConfigSpace (X : Type u) (n : ℕ) : Type u := UnorderedConfigurationSpace X (Fin n)
/-- Continuous $n$-valued map $f : X \to D_n(X)$ (`arXiv:2304.04438v1`, Section 2). -/
abbrev nValuedMap (X : Type u) [TopologicalSpace X] (n : ℕ) : Type u :=
  C(X, unorderedConfigSpace X n)

section ConfigAndNValued
variable {X : Type u} [TopologicalSpace X]
theorem isQuotientCoveringMap_unorderedProj [T2Space X] (n : ℕ) :
    IsQuotientCoveringMap (UnorderedConfigurationSpace.mk : orderedConfigSpace X n →
      unorderedConfigSpace X n) (Equiv.Perm (Fin n)) :=
  UnorderedConfigurationSpace.isQuotientCoveringMap_mk
theorem ncard_nValuedMap_support {n : ℕ} (f : nValuedMap X n) (x : X) :
    (f x).support.ncard = n := by rw [UnorderedConfigurationSpace.ncard_support, Nat.card_fin]
theorem nonempty_nValuedMap_support {n : ℕ} [NeZero n] (f : nValuedMap X n) (x : X) :
    (f x).support.Nonempty := by
  obtain ⟨q, hq⟩ := UnorderedConfigurationSpace.mk_surjective (f x)
  rw [← hq, UnorderedConfigurationSpace.support_mk]; exact ⟨q 0, 0, rfl⟩
/-- Fixed-point set $\mathrm{Fix}(f) = \{x \in X \mid x \in f(x)\}$ of `f`. -/
def fixSet {n : ℕ} (f : nValuedMap X n) : Set X := UnorderedConfigurationSpace.fixedPoints f
@[simp] theorem mem_fixSet_iff {n : ℕ} {f : nValuedMap X n} {x : X} :
    x ∈ fixSet f ↔ x ∈ (f x).support := Iff.rfl
theorem isClosed_fixSet [T2Space X] {n : ℕ} (f : nValuedMap X n) : IsClosed (fixSet f) :=
  UnorderedConfigurationSpace.isClosed_fixedPoints f
end ConfigAndNValued

/-! ### 2. Orbit Configuration Space, Xicoténcatl Covering, and Lift-Factors (lines 101–152) -/

/-- Orbit configuration space $F_n(\tilde{X}, \pi)$ of `n`-tuples in distinct `p`-fibers. -/
abbrev orbitConfigSpace {E : Type u} {X : Type v} (p : E → X) (n : ℕ) : Type u :=
  CoveringOrbitConfigurationSpace p (Fin n)

theorem mem_orbitConfigSpace_iff_orbit_ne {E : Type u} {X : Type v} [TopologicalSpace E]
    [TopologicalSpace X] {p : E → X} {π : Type*} [Group π] [MulAction π E]
    (hp : IsQuotientCoveringMap p π) {n : ℕ} (q : Fin n → E) :
    Function.Injective (p ∘ q) ↔
      ∀ i j : Fin n, i ≠ j → MulAction.orbit π (q i) ≠ MulAction.orbit π (q j) := by
  refine ⟨fun hinj i j hij hEq ↦ hij (hinj ?_), fun horb i j hij ↦ by_contra fun hne ↦ ?_⟩
  · exact hp.apply_eq_iff_mem_orbit.mpr (hEq ▸ MulAction.mem_orbit_self (q i))
  · obtain ⟨γ, hγ⟩ := hp.apply_eq_iff_mem_orbit.mp hij
    exact horb i j hne (hγ ▸ MulAction.orbit_smul γ (q j))

/-- Multiplication law in $\pi^n \rtimes \Sigma_n$ (`main.tex`, lines 112–113). -/
theorem wreathProduct_mul_def {π : Type*} [Group π] {n : ℕ} (α β : Fin n → π)
    (σ ρ : Equiv.Perm (Fin n)) :
    (⟨α, σ⟩ : TauCeti.WreathProduct π (Fin n)) * ⟨β, ρ⟩ = ⟨fun i ↦ α i * β (σ⁻¹ i), σ * ρ⟩ := by
  apply SemidirectProduct.ext; · funext i; rw [TauCeti.PermutationWreathProduct.mul_left]; rfl
  · rfl

/-- **Xicoténcatl's covering theorem**: $p^n : F_n(E, \pi) \to D_n(X)$ is a regular covering. -/
theorem xicotencatl_covering {E : Type u} {X : Type v} [TopologicalSpace E] [TopologicalSpace X]
    [T2Space X] {p : E → X} {π : Type*} [Group π] [MulAction π E]
    (hp : IsQuotientCoveringMap p π) (n : ℕ) :
    @IsQuotientCoveringMap _ _ _ _ (proj (p := p) (I := Fin n)) (TauCeti.WreathProduct π (Fin n))
      _ (wreathMulAction (I := Fin n) (fun g _ ↦ hp.map_smul g)) := isQuotientCoveringMap_proj hp

/-- Existence of a basic lifting $\bar{f} : E \to F_n(E, \pi)$ of $f \circ p$. -/
theorem exists_basic_lifting {E : Type u} {X : Type v} [TopologicalSpace E] [SimplyConnectedSpace E]
    [LocallyPathConnectedSpace E] [TopologicalSpace X] [T2Space X] {p : E → X} {π : Type*}
    [Group π] [MulAction π E] (hp : IsQuotientCoveringMap p π) {n : ℕ} (f : nValuedMap X n) :
    ∃ F : C(E, orbitConfigSpace p n), proj ∘ F = f ∘ p :=
  exists_lift_of_continuousMap hp (f.comp ⟨p, hp.continuous⟩)

/-- Lift-factor map $e \mapsto \alpha \cdot F(e)_i$ on `E`. -/
abbrev liftFactorMap {E : Type u} [TopologicalSpace E] {X : Type v} {p : E → X} {I : Type*}
    {π : Type*} [Group π] [MulAction π E] (F : C(E, CoveringOrbitConfigurationSpace p I))
    (α : π) (i : I) : E → E := Dynamics.liftFactorMap F α i
theorem liftFactorMap_apply {E : Type u} [TopologicalSpace E] {X : Type v} {p : E → X}
    {I : Type*} {π : Type*} [Group π] [MulAction π E]
    (F : C(E, CoveringOrbitConfigurationSpace p I)) (α : π) (i : I) (e : E) :
    liftFactorMap F α i e = α • F e i := rfl
/-- Lift-factor equivalence $g_1 \sim_{lf} g_2 \iff \exists \gamma \in \pi :
g_1 = \gamma g_2 \gamma^{-1}$. -/
def liftFactorEquiv {E : Type u} {π : Type*} [Group π] [MulAction π E] (g₁ g₂ : E → E) : Prop :=
  Dynamics.liftFactorConjRel (π := π) g₁ g₂
theorem liftFactorEquiv_iff {E : Type u} {π : Type*} [Group π] [MulAction π E] {g₁ g₂ : E → E} :
    liftFactorEquiv (π := π) g₁ g₂ ↔ ∃ γ : π, ∀ e : E, g₁ e = γ • g₂ (γ⁻¹ • e) := Iff.rfl
theorem liftFactorEquiv_equivalence {E : Type u} {π : Type*} [Group π] [MulAction π E] :
    Equivalence (liftFactorEquiv (π := π) (E := E)) := Dynamics.liftFactorConjRel_equivalence

/-- **Theorem 2.1(a)** (`arXiv:2304.04438v1`, p. 4): lift-factor equivalence implies equal
projected fixed-point sets $p\mathrm{Fix}(g_1) = p\mathrm{Fix}(g_2)$. -/
theorem projectedFixSet_eq_of_liftFactorEquiv {E : Type u} {X : Type v} {p : E → X}
    {π : Type*} [Group π] [MulAction π E] (hp_smul : ∀ (γ : π) (e : E), p (γ • e) = p e)
    {g₁ g₂ : E → E} (h : liftFactorEquiv (π := π) g₁ g₂) :
    p '' {e : E | g₁ e = e} = p '' {e : E | g₂ e = e} := by
  have hsub {u v : E → E} (huv : liftFactorEquiv (π := π) u v) :
      p '' {e : E | u e = e} ⊆ p '' {e : E | v e = e} := by
    rintro _ ⟨e, he, rfl⟩; obtain ⟨γ, hγ⟩ := huv
    exact ⟨γ⁻¹ • e, MulAction.injective γ (by dsimp only; rw [← hγ e, smul_inv_smul]; exact he),
      hp_smul γ⁻¹ e⟩
  exact Subset.antisymm (hsub h) (hsub (liftFactorEquiv_equivalence.symm h))

/-! ### 3. Fixed-Point Classes, Theorem 2.1, Deck Homomorphism $\psi_f$ & $\sigma$-Classes -/

section LiftFactorsAndDeckHom
variable {E : Type u} {X : Type v} [TopologicalSpace E] [PreconnectedSpace E] [Nonempty E]
  [TopologicalSpace X] [T2Space X] {p : E → X} {π : Type*} [Group π] [MulAction π E]

/-- **Theorem 2.1(b)** (`arXiv:2304.04438v1`, p. 4): intersecting projected fixed-point sets
imply lift-factor equivalence. -/
theorem liftFactorEquiv_of_nonempty_inter_projectedFixSet (hp : IsQuotientCoveringMap p π)
    {n : ℕ} (f : nValuedMap X n) (F₁ F₂ : C(E, orbitConfigSpace p n))
    (hF₁ : proj ∘ F₁ = f ∘ p) (hF₂ : proj ∘ F₂ = f ∘ p) (i j : Fin n)
    (hne : (p '' {e : E | F₁ e i = e} ∩ p '' {e : E | F₂ e j = e}).Nonempty) :
    liftFactorEquiv (π := π) (fun e ↦ F₁ e i) (fun e ↦ F₂ e j) := by
  obtain ⟨⟨β, k⟩, hβk, _⟩ := Dynamics.existsUnique_liftFactorMap_eq hp f F₁ F₂ hF₁ hF₂ (1 : π) j
  have h₁ : (fun e : E ↦ F₁ e i) = liftFactorMap F₁ (1 : π) i := funext fun _ ↦ (one_smul π _).symm
  have h₂ : (fun e : E ↦ F₂ e j) = liftFactorMap F₁ β k :=
    (funext fun _ ↦ (one_smul π _).symm).trans hβk
  rw [h₁, h₂, liftFactorEquiv,
    Dynamics.liftFactorConjRel_liftFactorMap_iff_liftFactorSetoid hp f F₁ hF₁ ((1 : π), i) (β, k)]
  refine Dynamics.liftFactorSetoid_of_nonempty_inter_projectedFixedPoints hp f F₁ hF₁ ?_
  simpa only [Dynamics.projectedFixedPoints_def, ← h₁, ← h₂] using hne

/-- **Theorem 2.1** (`arXiv:2304.04438v1`, Theorem 2.1, p. 4). -/
theorem thm_liftFactor_fixedPointClasses (hp : IsQuotientCoveringMap p π) {n : ℕ}
    (f : nValuedMap X n) (F₁ F₂ : C(E, orbitConfigSpace p n))
    (hF₁ : proj ∘ F₁ = f ∘ p) (hF₂ : proj ∘ F₂ = f ∘ p) (i j : Fin n) :
    (liftFactorEquiv (π := π) (fun e ↦ F₁ e i) (fun e ↦ F₂ e j) →
      p '' {e : E | F₁ e i = e} = p '' {e : E | F₂ e j = e}) ∧
    ((p '' {e : E | F₁ e i = e} ∩ p '' {e : E | F₂ e j = e}).Nonempty →
      liftFactorEquiv (π := π) (fun e ↦ F₁ e i) (fun e ↦ F₂ e j)) :=
  ⟨projectedFixSet_eq_of_liftFactorEquiv (fun γ _ ↦ hp.map_smul γ),
    liftFactorEquiv_of_nonempty_inter_projectedFixSet hp f F₁ F₂ hF₁ hF₂ i j⟩

section BasicLift
variable (hp : IsQuotientCoveringMap p π) {n : ℕ} (f : nValuedMap X n)
  (F : C(E, orbitConfigSpace p n)) (hF : proj ∘ F = f ∘ p)

/-- Fixed-point class $p\mathrm{Fix}(\alpha \bar{f}^*_i)$ of a lift-factor class. -/
@[expose] noncomputable def fixedPointClass (c : Quotient (liftFactorSetoid hp f F hF)) : Set X :=
  Dynamics.fixedPointClass hp f F hF c
theorem fixedPointClass_def (c : Quotient (liftFactorSetoid hp f F hF)) :
    fixedPointClass hp f F hF c = Dynamics.fixedPointClass hp f F hF c := rfl
@[simp] theorem fixedPointClass_mk (α : π) (i : Fin n) :
    fixedPointClass hp f F hF (Quotient.mk (liftFactorSetoid hp f F hF) (α, i)) =
      p '' {e : E | liftFactorMap F α i e = e} := rfl
theorem fixSet_eq_iUnion_fixedPointClass :
    fixSet f = ⋃ c : Quotient (liftFactorSetoid hp f F hF), fixedPointClass hp f F hF c :=
  (Dynamics.iUnion_fixedPointClass hp f F hF).symm
theorem pairwise_disjoint_fixedPointClass {c₁ c₂ : Quotient (liftFactorSetoid hp f F hF)}
    (hne : c₁ ≠ c₂) : Disjoint (fixedPointClass hp f F hF c₁) (fixedPointClass hp f F hF c₂) :=
  Dynamics.pairwise_disjoint_fixedPointClass hp f F hF hne
include hp hF in
/-- Every lift-factor of any lifting `F'` equals `liftFactorMap F α i` for a unique `(α, i)`. -/
theorem existsUnique_liftFactor_eq_basic (F' : C(E, orbitConfigSpace p n))
    (hF' : proj ∘ F' = f ∘ p) (j : Fin n) :
    ∃! ai : π × Fin n, (fun e : E ↦ F' e j) = liftFactorMap F ai.1 ai.2 := by
  have hEq : (fun e : E ↦ F' e j) = Dynamics.liftFactorMap F' (1 : π) j :=
    funext fun _ ↦ (one_smul π _).symm
  rw [hEq]; exact Dynamics.existsUnique_liftFactorMap_eq hp f F F' hF hF' (1 : π) j

/-- Deck-lifting homomorphism $\psi_f : \pi \to \pi^n \rtimes \Sigma_n$ (`main.tex`, line 155). -/
@[expose] noncomputable def deckLiftHom : π →* TauCeti.WreathProduct π (Fin n) :=
  liftDeckHom hp f F hF
/-- Induced permutation homomorphism $\sigma : \pi \to \Sigma_n$ (`main.tex`, line 159). -/
@[expose] noncomputable def deckPermHom : π →* Equiv.Perm (Fin n) := liftPermHom hp f F hF
/-- Component maps $\phi_i : \pi \to \pi$ of $\psi_f(\gamma)$ (`main.tex`, line 158). -/
@[expose] noncomputable def deckFactorMap (i : Fin n) (γ : π) : π :=
  (deckLiftHom hp f F hF γ).left i
theorem deckLiftHom_apply (γ : π) :
    deckLiftHom hp f F hF γ = ⟨fun i ↦ deckFactorMap hp f F hF i γ, deckPermHom hp f F hF γ⟩ :=
  SemidirectProduct.ext rfl rfl

/-- **Equation (1)** (`arXiv:2304.04438v1`, p. 4):
$\bar{f}^*_i \circ \gamma = \phi_i(\gamma) \circ \bar{f}^*_{\sigma_\gamma^{-1}(i)}$. -/
theorem liftFactor_comp_deck (i : Fin n) (γ : π) (e : E) :
    liftFactorMap F (1 : π) i (γ • e) = deckFactorMap hp f F hF i γ •
      liftFactorMap F (1 : π) ((deckPermHom hp f F hF γ)⁻¹ i) e := by
  simpa only [liftFactorMap, Dynamics.liftFactorMap_apply, one_smul, deckFactorMap,
    deckLiftHom, deckPermHom] using liftPermHom_apply_eval hp f F hF γ e i

/-- Algebraic translation of $\sim_{lf}$ onto $\pi \times \{1, \dots, n\}$ (`lines 166–177`). -/
theorem liftFactorActionRel_iff (α β : π) (i j : Fin n) :
    liftFactorEquiv (π := π) (liftFactorMap F α i) (liftFactorMap F β j) ↔
      ∃ γ : π, deckPermHom hp f F hF γ j = i ∧ α = γ * β * deckFactorMap hp f F hF j γ⁻¹ := by
  rw [liftFactorEquiv,
    Dynamics.liftFactorConjRel_liftFactorMap_iff_liftFactorSetoid hp f F hF (α, i) (β, j),
    liftFactorSetoid_iff]; rfl

/-- Stabilizer subgroup $S_i = \{\gamma \in \pi \mid \sigma_\gamma(i) = i\}$ (`line 195`). -/
@[expose] noncomputable def sigmaStabilizer (i : Fin n) : Subgroup π :=
  liftPermStabilizer hp f F hF i
@[simp] theorem mem_sigmaStabilizer_iff (i : Fin n) (γ : π) :
    γ ∈ sigmaStabilizer hp f F hF i ↔ deckPermHom hp f F hF γ i = i := Iff.rfl
theorem finiteIndex_sigmaStabilizer (i : Fin n) : (sigmaStabilizer hp f F hF i).FiniteIndex :=
  finiteIndex_liftPermStabilizer hp f F hF i
theorem index_sigmaStabilizer_eq_card_orbit (i : Fin n) :
    (sigmaStabilizer hp f F hF i).index =
      Nat.card {j : Fin n // (permOrbitSetoid hp f F hF).r j i} := by
  let _ := liftPermAction hp f F hF
  refine (index_liftPermStabilizer hp f F hF i).trans (Nat.card_congr <|
    Equiv.subtypeEquivRight fun j ↦ ?_)
  rw [MulAction.mem_orbit_iff, permOrbitSetoid_iff]
  rfl
/-- Restriction $\phi_i|_{S_i} : S_i \to \pi$ as a group homomorphism (`lines 196–198`). -/
@[expose] noncomputable def deckFactorHom (i : Fin n) : sigmaStabilizer hp f F hF i →* π :=
  liftFactorHom hp f F hF i
@[simp] theorem deckFactorHom_apply (i : Fin n) (γ : sigmaStabilizer hp f F hF i) :
    deckFactorHom hp f F hF i γ = deckFactorMap hp f F hF i γ.1 := by rfl

/-- Equivalence between twisted-conjugacy classes of $\phi_i|_{S_i}$ and lift-factor classes. -/
noncomputable def sigmaOrbitLiftFactorEquiv {O : Quotient (permOrbitSetoid hp f F hF)}
    {i : Fin n} (hi : Quotient.mk (permOrbitSetoid hp f F hF) i = O) :
    Group.TwistedConj.Quotient (deckFactorHom hp f F hF i) ≃
      {c : Quotient (liftFactorSetoid hp f F hF) // ∃ a : π × Fin n,
        Quotient.mk (liftFactorSetoid hp f F hF) a = c ∧
          Quotient.mk (permOrbitSetoid hp f F hF) a.2 = O} := by
  have hrel (α β : π) : (Group.TwistedConj.setoid (deckFactorHom hp f F hF i)).r α β ↔
      (liftFactorSetoid hp f F hF).r (α, i) (β, i) := by
    rw [liftFactorSetoid_iff]
    exact ⟨fun ⟨γ, hγ⟩ ↦ ⟨γ.1, (mem_sigmaStabilizer_iff hp f F hF i γ.1).mp γ.2, hγ⟩,
      fun ⟨γ, hγi, hγ⟩ ↦ ⟨⟨γ, hγi⟩, hγ⟩⟩
  refine Equiv.ofBijective (Quotient.lift (fun α ↦ ⟨Quotient.mk _ (α, i), ⟨(α, i), rfl, hi⟩⟩)
      fun α β h ↦ Subtype.ext (Quotient.sound ((hrel α β).mp h)))
    ⟨fun q₁ q₂ hEq ↦ ?_, fun ⟨c, ⟨α, j⟩, hc, hj⟩ ↦ ?_⟩
  · induction q₁ using Quotient.inductionOn with | h α₁ => ?_
    induction q₂ using Quotient.inductionOn with | h α₂ => ?_
    exact Quotient.sound ((hrel α₁ α₂).mpr (Quotient.exact (congrArg Subtype.val hEq)))
  · obtain ⟨δ, hδ⟩ := (permOrbitSetoid_iff hp f F hF i j).mp (Quotient.exact (hi.trans hj.symm))
    exact ⟨Quotient.mk _ (δ * α * (deckLiftHom hp f F hF δ⁻¹).left j),
      Subtype.ext (hc ▸ Quotient.sound ((liftFactorSetoid_iff hp f F hF _ _).mpr ⟨δ, hδ, rfl⟩))⟩

/-- Equal $\sigma$-orbit indices yield equal $R(\phi_i|_{S_i})$. -/
theorem reidemeisterNumber_sigmaStabilizer_congr {i j : Fin n}
    (hij : (permOrbitSetoid hp f F hF).r i j) :
    Group.reidemeisterNumber (deckFactorHom hp f F hF i) =
      Group.reidemeisterNumber (deckFactorHom hp f F hF j) := by
  rw [Group.reidemeisterNumber_def, Group.reidemeisterNumber_def]
  have hj := Quotient.sound (s := permOrbitSetoid hp f F hF) ((permOrbitSetoid hp f F hF).symm hij)
  exact (ENat.card_congr (sigmaOrbitLiftFactorEquiv hp f F hF rfl)).trans
    (ENat.card_congr (sigmaOrbitLiftFactorEquiv hp f F hF hj)).symm

/-- Fixed-point class $p\mathrm{Fix}(\gamma \bar{f}^*_i)$ indexed by $[\gamma]_i$. -/
@[expose] noncomputable def sigmaClassFixedPointClass (i : Fin n)
    (c : Group.TwistedConj.Quotient (deckFactorHom hp f F hF i)) : Set X :=
  fixedPointClass hp f F hF (Quotient.liftOn c
    (fun γ ↦ Quotient.mk (liftFactorSetoid hp f F hF) (γ, i))
    fun _ _ ⟨δ, hδ⟩ ↦ Quotient.sound ((liftFactorSetoid_iff hp f F hF _ _).mpr
      ⟨δ.1, (mem_sigmaStabilizer_iff hp f F hF i δ.1).mp δ.2, hδ⟩))
@[simp] theorem sigmaClassFixedPointClass_mk (i : Fin n) (γ : π) :
    sigmaClassFixedPointClass hp f F hF i (Quotient.mk _ γ) = p '' {e : E | γ • F e i = e} := by
  rfl

/-- Disjoint $\sigma$-class fixed-point decomposition (`main.tex`, lines 200–204). -/
theorem fixSet_eq_biUnion_sigmaClasses {r : ℕ} (t : Fin r → Fin n)
    (ht : Function.Bijective (fun k : Fin r ↦ Quotient.mk (permOrbitSetoid hp f F hF) (t k))) :
    fixSet f = ⋃ k : Fin r, ⋃ c : Group.TwistedConj.Quotient (deckFactorHom hp f F hF (t k)),
      sigmaClassFixedPointClass hp f F hF (t k) c := by
  rw [fixSet_eq_iUnion_fixedPointClass hp f F hF]
  refine Subset.antisymm (iUnion_subset fun c ↦ ?_) (iUnion₂_subset fun k c ↦ ?_)
  · induction c using Quotient.inductionOn with | h aj => ?_
    obtain ⟨k, hk⟩ := ht.surjective (Quotient.mk (permOrbitSetoid hp f F hF) aj.2)
    obtain ⟨δ, hδ⟩ := (permOrbitSetoid_iff hp f F hF (t k) aj.2).mp (Quotient.exact hk)
    let γ : π := δ * aj.1 * (deckLiftHom hp f F hF δ⁻¹).left aj.2
    have hq : fixedPointClass hp f F hF (Quotient.mk (liftFactorSetoid hp f F hF) aj) =
        sigmaClassFixedPointClass hp f F hF (t k) (Quotient.mk _ γ) :=
      congrArg (fixedPointClass hp f F hF)
        (Quotient.sound (s := liftFactorSetoid hp f F hF)
          ((liftFactorSetoid_iff hp f F hF _ _).mpr ⟨δ, hδ, rfl⟩)).symm
    rw [hq]; exact subset_iUnion_of_subset k (subset_iUnion _ (Quotient.mk _ γ))
  · induction c using Quotient.inductionOn with | h γ => ?_
    exact subset_iUnion (fixedPointClass hp f F hF) (Quotient.mk _ (γ, t k))

/-- Pairwise disjointness across the $\sigma$-class decomposition of $\mathrm{Fix}(f)$. -/
theorem pairwise_disjoint_sigmaClassFixedPointClass {r : ℕ} (t : Fin r → Fin n)
    (ht : Function.Bijective (fun k : Fin r ↦ Quotient.mk (permOrbitSetoid hp f F hF) (t k)))
    {a b : Σ k : Fin r, Group.TwistedConj.Quotient (deckFactorHom hp f F hF (t k))} (hne : a ≠ b) :
    Disjoint (sigmaClassFixedPointClass hp f F hF (t a.1) a.2)
      (sigmaClassFixedPointClass hp f F hF (t b.1) b.2) := by
  rcases a with ⟨k₁, c₁⟩; rcases b with ⟨k₂, c₂⟩
  induction c₁ using Quotient.inductionOn with | h γ₁ => ?_
  induction c₂ using Quotient.inductionOn with | h γ₂ => ?_
  refine pairwise_disjoint_fixedPointClass hp f F hF fun hEq ↦ hne ?_
  obtain ⟨δ, hδ, hγ⟩ := (liftFactorSetoid_iff hp f F hF _ _).mp (Quotient.exact hEq)
  have hk : k₁ = k₂ := ht.injective <| Quotient.sound
    ((permOrbitSetoid_iff hp f F hF (t k₁) (t k₂)).mpr ⟨δ, hδ⟩)
  subst hk; exact congrArg (Sigma.mk k₁)
    (Quotient.sound (s := Group.TwistedConj.setoid (deckFactorHom hp f F hF (t k₁))) ⟨⟨δ, hδ⟩, hγ⟩)

end BasicLift
end LiftFactorsAndDeckHom

/-! ### 4. Reidemeister Numbers, Nielsen Numbers, and Equation (2) -/

section ReidemeisterAndNielsen
variable {E : Type u} {X : Type v} [TopologicalSpace E] [PreconnectedSpace E] [Nonempty E]
  [MetricSpace X] {p : E → X} {π : Type*} [Group π] [MulAction π E]

omit [PreconnectedSpace E] [Nonempty E] in
private lemma lift_comp_of_homotopic (hp : IsQuotientCoveringMap p π) {n : ℕ}
    {f₀ f₁ : nValuedMap X n} (h : f₀.Homotopic f₁)
    (F₀ : C(E, orbitConfigSpace p n)) (hF₀ : proj ∘ F₀ = f₀ ∘ p) :
    ∃ F₁ : C(E, orbitConfigSpace p n), proj ∘ F₁ = f₁ ∘ p := by
  obtain ⟨H⟩ := h; let pC : C(E, X) := ⟨p, hp.continuous⟩
  let H_E : ContinuousMap.Homotopy (f₀.comp pC) (f₁.comp pC) :=
    { toContinuousMap := H.toContinuousMap.comp (ContinuousMap.prodMap (ContinuousMap.id _) pC)
      map_zero_left := fun e ↦ H.apply_zero (p e), map_one_left := fun e ↦ H.apply_one (p e) }
  obtain ⟨F₁, _, hF₁⟩ := liftHomotopy_of_homotopy hp ⟨H_E⟩ F₀ hF₀; exact ⟨F₁, hF₁⟩

/-- Multivalued Reidemeister number $R(f) \in \mathbb{N}\cup\{\infty\}$. -/
noncomputable def reidemeisterNumber (hp : IsQuotientCoveringMap p π) {n : ℕ}
    (f : nValuedMap X n) : ℕ∞ := Dynamics.reidemeisterNumberOfCover hp f
theorem reidemeisterNumber_eq_card_liftFactorClasses (hp : IsQuotientCoveringMap p π) {n : ℕ}
    (f : nValuedMap X n) (F : C(E, orbitConfigSpace p n)) (hF : proj ∘ F = f ∘ p) :
    reidemeisterNumber hp f = ENat.card (Quotient (liftFactorSetoid hp f F hF)) :=
  Dynamics.reidemeisterNumberOfCover_eq hp f F hF
theorem one_le_reidemeisterNumber [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
    (hp : IsQuotientCoveringMap p π) {n : ℕ} [NeZero n] (f : nValuedMap X n) :
    1 ≤ reidemeisterNumber hp f := by
  obtain ⟨F, hF⟩ := exists_basic_lifting hp f
  rw [reidemeisterNumber_eq_card_liftFactorClasses hp f F hF, ENat.one_le_card_iff_nonempty]
  exact ⟨Quotient.mk _ (1, 0)⟩
/-- **Homotopy invariance of $R(f)$** (`main.tex`, line 126). -/
theorem reidemeisterNumber_eq_of_homotopy (hp : IsQuotientCoveringMap p π) {n : ℕ}
    {f₀ f₁ : nValuedMap X n} (h : f₀.Homotopic f₁) :
    reidemeisterNumber hp f₀ = reidemeisterNumber hp f₁ := by
  classical
  by_cases h0 : ∃ F₀ : C(E, orbitConfigSpace p n), proj ∘ F₀ = f₀ ∘ p
  · obtain ⟨F₀, hF₀⟩ := h0; obtain ⟨F₁, hF₁⟩ := lift_comp_of_homotopic hp h F₀ hF₀
    rw [reidemeisterNumber_eq_card_liftFactorClasses hp f₀ F₀ hF₀,
      reidemeisterNumber_eq_card_liftFactorClasses hp f₁ F₁ hF₁]
    exact Dynamics.multivaluedReidemeisterNumber_homotopic hp h F₀ F₁ hF₀ hF₁
  · have h1 : ¬ ∃ F₁ : C(E, orbitConfigSpace p n), proj ∘ F₁ = f₁ ∘ p := fun ⟨F₁, hF₁⟩ ↦
      h0 (lift_comp_of_homotopic hp h.symm F₁ hF₁)
    rw [reidemeisterNumber, reidemeisterNumber, Dynamics.reidemeisterNumberOfCover_def,
      Dynamics.reidemeisterNumberOfCover_def, dite_eq_right h0, dite_eq_right h1]

private lemma enatCard_stabilizerTwistedSetoid_eq (hp : IsQuotientCoveringMap p π) {n : ℕ}
    (f : nValuedMap X n) (F : C(E, orbitConfigSpace p n)) (hF : proj ∘ F = f ∘ p) (i : Fin n) :
    ENat.card (Quotient (stabilizerTwistedSetoid hp f F hF i)) =
      Group.reidemeisterNumber (deckFactorHom hp f F hF i) := by
  rw [Group.reidemeisterNumber_def]
  exact ENat.card_congr <| Quotient.congrRight fun α β ↦
    stabilizerTwistedSetoid_iff hp f F hF i α β

/-- **Equation (2)** (`arXiv:2304.04438v1`, p. 5):
representative-choice form $R(f) = \sum_{[i_k]} R_{i_k}(f)$. -/
theorem reidemeisterNumber_eq_sum_sigmaClasses_of_rep (hp : IsQuotientCoveringMap p π) {n : ℕ}
    (f : nValuedMap X n) (F : C(E, orbitConfigSpace p n)) (hF : proj ∘ F = f ∘ p)
    (rep : Quotient (permOrbitSetoid hp f F hF) → Fin n)
    (hrep : ∀ O, Quotient.mk (permOrbitSetoid hp f F hF) (rep O) = O) :
    reidemeisterNumber hp f = ∑ᶠ O : Quotient (permOrbitSetoid hp f F hF),
      Group.reidemeisterNumber (deckFactorHom hp f F hF (rep O)) := by
  rw [reidemeisterNumber_eq_card_liftFactorClasses hp f F hF,
    enatCard_liftFactorQuotient_eq_finsum hp f F hF]
  congr 1; ext O
  rw [enatCard_stabilizerTwistedSetoid_eq]
  exact reidemeisterNumber_sigmaStabilizer_congr hp f F hF
    (Quotient.exact ((Quotient.out_eq O).trans (hrep O).symm))
/-- **Equation (2)** (`arXiv:2304.04438v1`, p. 5). -/
theorem reidemeisterNumber_eq_sum_sigmaClasses (hp : IsQuotientCoveringMap p π) {n : ℕ}
    (f : nValuedMap X n) (F : C(E, orbitConfigSpace p n)) (hF : proj ∘ F = f ∘ p) :
    reidemeisterNumber hp f = ∑ᶠ O : Quotient (permOrbitSetoid hp f F hF),
      Group.reidemeisterNumber (deckFactorHom hp f F hF O.out) :=
  reidemeisterNumber_eq_sum_sigmaClasses_of_rep hp f F hF Quotient.out Quotient.out_eq
/-- **Equation (2)** over a finite transversal $t : \mathrm{Fin}\,r \to \mathrm{Fin}\,n$. -/
theorem reidemeisterNumber_eq_sum_transversal (hp : IsQuotientCoveringMap p π) {n : ℕ}
    (f : nValuedMap X n) (F : C(E, orbitConfigSpace p n)) (hF : proj ∘ F = f ∘ p) {r : ℕ}
    (t : Fin r → Fin n)
    (ht : Function.Bijective (fun k : Fin r ↦ Quotient.mk (permOrbitSetoid hp f F hF) (t k))) :
    reidemeisterNumber hp f =
      ∑ k : Fin r, Group.reidemeisterNumber (deckFactorHom hp f F hF (t k)) := by
  rw [reidemeisterNumber_eq_card_liftFactorClasses hp f F hF,
    enatCard_liftFactorQuotient_eq_sum_transversal hp f F hF t ht]
  exact Finset.sum_congr rfl fun k _ ↦ enatCard_stabilizerTwistedSetoid_eq hp f F hF (t k)

variable [CompactSpace X]
/-- Multivalued Nielsen number $N(f) \in \mathbb{N}$ of essential fixed-point classes. -/
@[expose] noncomputable def nielsenNumber (hp : IsQuotientCoveringMap p π) {n : ℕ}
    (f : nValuedMap X n) : ℕ := Dynamics.nielsenNumberOfCover hp f
theorem nielsenNumber_def (hp : IsQuotientCoveringMap p π) {n : ℕ} (f : nValuedMap X n) :
    nielsenNumber hp f = Dynamics.nielsenNumberOfCover hp f := rfl
theorem nielsenNumber_eq_card_essentialFixedPointClass (hp : IsQuotientCoveringMap p π) {n : ℕ}
    (f : nValuedMap X n) (F : C(E, orbitConfigSpace p n)) (hF : proj ∘ F = f ∘ p) :
    nielsenNumber hp f = Nat.card {c : Quotient (liftFactorSetoid hp f F hF) //
      Dynamics.multivaluedFixedPointIndex f (fixedPointClass hp f F hF c) ≠ 0} :=
  Dynamics.nielsenNumberOfCover_eq hp f F hF
/-- Fundamental inequality $N(f) \le R(f)$ (`main.tex`, line 151). -/
theorem nielsenNumber_le_reidemeisterNumber (hp : IsQuotientCoveringMap p π) {n : ℕ}
    (f : nValuedMap X n) : (nielsenNumber hp f : ℕ∞) ≤ reidemeisterNumber hp f := by
  classical
  by_cases h0 : ∃ F : C(E, orbitConfigSpace p n), proj ∘ F = f ∘ p
  · obtain ⟨F, hF⟩ := h0
    rw [nielsenNumber, reidemeisterNumber, Dynamics.nielsenNumberOfCover_eq hp f F hF,
      Dynamics.reidemeisterNumberOfCover_eq hp f F hF]
    exact Dynamics.coe_multivaluedNielsenNumber_le_multivaluedReidemeisterNumber hp f F hF
  · rw [nielsenNumber, reidemeisterNumber, Dynamics.nielsenNumberOfCover_def,
      Dynamics.reidemeisterNumberOfCover_def, dite_eq_right h0, dite_eq_right h0]
    exact Nat.cast_zero.le
theorem nielsenNumber_le_card_fixSet (hp : IsQuotientCoveringMap p π) {n : ℕ}
    (f : nValuedMap X n) : (nielsenNumber hp f : ℕ∞) ≤ ENat.card (fixSet f) := by
  classical
  by_cases h0 : ∃ F : C(E, orbitConfigSpace p n), proj ∘ F = f ∘ p
  · obtain ⟨F, hF⟩ := h0; rw [nielsenNumber, Dynamics.nielsenNumberOfCover_eq hp f F hF]
    exact Dynamics.coe_multivaluedNielsenNumber_le_enatCard_fixedPoints hp f F hF
  · rw [nielsenNumber, Dynamics.nielsenNumberOfCover_def, dite_eq_right h0]; exact bot_le
/-- Homotopy invariance of the multivalued Nielsen number $N(f)$. -/
theorem nielsenNumber_eq_of_homotopy (hp : IsQuotientCoveringMap p π) {n : ℕ}
    {f₀ f₁ : nValuedMap X n} (h : f₀.Homotopic f₁) :
    nielsenNumber hp f₀ = nielsenNumber hp f₁ := by
  classical
  by_cases h0 : ∃ F₀ : C(E, orbitConfigSpace p n), proj ∘ F₀ = f₀ ∘ p
  · obtain ⟨F₀, hF₀⟩ := h0; obtain ⟨F₁, hF₁⟩ := lift_comp_of_homotopic hp h F₀ hF₀
    rw [nielsenNumber, Dynamics.nielsenNumberOfCover_eq hp f₀ F₀ hF₀,
      nielsenNumber, Dynamics.nielsenNumberOfCover_eq hp f₁ F₁ hF₁]
    exact Dynamics.multivaluedNielsenNumber_homotopic hp h F₀ F₁ hF₀ hF₁
  · have h1 : ¬ ∃ F₁ : C(E, orbitConfigSpace p n), proj ∘ F₁ = f₁ ∘ p := fun ⟨F₁, hF₁⟩ ↦
      h0 (lift_comp_of_homotopic hp h.symm F₁ hF₁)
    rw [nielsenNumber, nielsenNumber, Dynamics.nielsenNumberOfCover_def,
      Dynamics.nielsenNumberOfCover_def, dite_eq_right h0, dite_eq_right h1]
end ReidemeisterAndNielsen

/-! ### 5. Section 6.0: Staecker Submaps, Irreducibility, and Proposition 6.1 (lines 1203–1225) -/

section SubmapsAndIrreducibility
/-- `g` is a submap of `f` if $g(x) \subseteq f(x)$ for all $x \in X$ (`main.tex`, line 1204). -/
@[expose] def IsSubmap {X : Type u} [TopologicalSpace X] {m n : ℕ} (g : nValuedMap X m)
    (f : nValuedMap X n) : Prop := UnorderedConfigurationSpace.IsSubmap g f
theorem isSubmap_iff {X : Type u} [TopologicalSpace X] {m n : ℕ} {g : nValuedMap X m}
    {f : nValuedMap X n} : IsSubmap g f ↔ ∀ x : X, (g x).support ⊆ (f x).support := Iff.rfl
theorem IsSubmap.card_le {X : Type u} [TopologicalSpace X] [Nonempty X] {m n : ℕ}
    {g : nValuedMap X m} {f : nValuedMap X n} (h : IsSubmap g f) : m ≤ n := by
  obtain ⟨x⟩ := ‹Nonempty X›; rw [← ncard_nValuedMap_support g x, ← ncard_nValuedMap_support f x]
  exact Set.ncard_le_ncard (h x) (UnorderedConfigurationSpace.finite_support (f x))
/-- An $n$-valued map `f` is irreducible when `n > 0` and admits no $m$-valued submap ($m < n$). -/
@[expose] def IsIrreducible {X : Type u} [TopologicalSpace X] {n : ℕ} (f : nValuedMap X n) : Prop :=
  UnorderedConfigurationSpace.IsIrreducibleMap f
theorem IsIrreducible.pos {X : Type u} [TopologicalSpace X] {n : ℕ} {f : nValuedMap X n}
    (hf : IsIrreducible f) : 0 < n := Fintype.card_fin n ▸ Fintype.card_pos_iff.mpr hf.1
theorem isIrreducible_iff {X : Type u} [TopologicalSpace X] {n : ℕ} [NeZero n]
    (f : nValuedMap X n) :
    IsIrreducible f ↔ ∀ m : ℕ, 0 < m → m < n → ∀ g : nValuedMap X m, ¬ IsSubmap g f := by
  refine ⟨fun hf m hm hlt g hg ↦ ?_, fun h ↦ ⟨⟨⟨0, NeZero.pos n⟩⟩, fun K _ _ hcard g hg ↦ ?_⟩⟩
  · have _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    exact hf.not_isSubmap (by simpa only [Nat.card_fin] using hlt) g hg
  · let e : Fin (Nat.card K) ≃ K := (Finite.equivFin K).symm
    let re : C(UnorderedConfigurationSpace X K, unorderedConfigSpace X (Nat.card K)) :=
      ⟨UnorderedConfigurationSpace.reindexHomeomorph e,
        (UnorderedConfigurationSpace.reindexHomeomorph e).continuous⟩
    exact h (Nat.card K) Nat.card_pos (by simpa only [Nat.card_fin] using hcard) (re.comp g) fun x ↦
      by simpa only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, re,
        UnorderedConfigurationSpace.support_reindexHomeomorph] using hg x
end SubmapsAndIrreducibility

private lemma support_comp_eq_range {E : Type u} {X : Type v} [TopologicalSpace E]
    [TopologicalSpace X] {p : E → X} {I : Type*} {g : C(X, UnorderedConfigurationSpace X I)}
    {G : C(E, CoveringOrbitConfigurationSpace p I)} (hG : proj ∘ G = g ∘ p) (e : E) :
    (g (p e)).support = Set.range (p ∘ G e) :=
  (congrArg UnorderedConfigurationSpace.support (congrFun hG e).symm).trans (support_proj _)

section IrreducibleComponentsTop
open Dynamics (orbitIndex orbitSubmap orbitLift orbitLift_proj)
variable {E : Type u} {X : Type v} [TopologicalSpace E] [PreconnectedSpace E] [Nonempty E]
  [TopologicalSpace X] [T2Space X] {p : E → X} {π : Type*} [Group π] [MulAction π E]
  (hp : IsQuotientCoveringMap p π) {n : ℕ} (f : nValuedMap X n)
  (F : C(E, orbitConfigSpace p n)) (hF : proj ∘ F = f ∘ p)

/-- Size $n_O$ of a $\sigma$-orbit `O : Quotient (permOrbitSetoid hp f F hF)`. -/
@[expose] noncomputable def orbitSize (O : Quotient (permOrbitSetoid hp f F hF)) : ℕ :=
  Nat.card (orbitIndex hp f F hF O)
theorem orbitSize_eq_card_subtype (O : Quotient (permOrbitSetoid hp f F hF)) :
    orbitSize hp f F hF O =
      Nat.card {i : Fin n // Quotient.mk (permOrbitSetoid hp f F hF) i = O} := rfl
theorem pos_orbitSize (O : Quotient (permOrbitSetoid hp f F hF)) :
    0 < orbitSize hp f F hF O := Nat.card_pos
instance instNeZeroOrbitSize (O : Quotient (permOrbitSetoid hp f F hF)) :
    NeZero (orbitSize hp f F hF O) := ⟨(pos_orbitSize hp f F hF O).ne'⟩
theorem sum_orbitSize_eq :
    ∑ᶠ O : Quotient (permOrbitSetoid hp f F hF), orbitSize hp f F hF O = n := by
  classical
  have _ : Finite (Quotient (permOrbitSetoid hp f F hF)) := Quotient.finite _
  cases nonempty_fintype (Quotient (permOrbitSetoid hp f F hF))
  have _ : ∀ O, Fintype (orbitIndex hp f F hF O) := fun _ ↦ Fintype.ofFinite _
  let e : (Σ O : Quotient (permOrbitSetoid hp f F hF), orbitIndex hp f F hF O) ≃ Fin n :=
    ⟨fun s ↦ s.2.1, fun i ↦ ⟨Quotient.mk _ i, ⟨i, rfl⟩⟩,
      fun ⟨_, ⟨_, hi⟩⟩ ↦ by subst hi; rfl, fun _ ↦ rfl⟩
  rw [finsum_eq_sum_of_fintype]
  exact (Finset.sum_congr rfl fun _ _ ↦ Nat.card_eq_fintype_card).trans <|
    Fintype.card_sigma.symm.trans ((Fintype.card_congr e).trans (Fintype.card_fin n))

/-- Staecker irreducible $n_O$-valued component $f_O : X \to D_{n_O}(X)$ (`lines 1210–1213`). -/
noncomputable def irreducibleSubmap (O : Quotient (permOrbitSetoid hp f F hF)) :
    nValuedMap X (orbitSize hp f F hF O) :=
  let e := (Finite.equivFin (orbitIndex hp f F hF O)).symm
  (⟨UnorderedConfigurationSpace.reindexHomeomorph e,
    (UnorderedConfigurationSpace.reindexHomeomorph e).continuous⟩ :
      C(UnorderedConfigurationSpace X (orbitIndex hp f F hF O),
        unorderedConfigSpace X (orbitSize hp f F hF O))).comp (orbitSubmap hp f F hF O)
theorem support_irreducibleSubmap (O : Quotient (permOrbitSetoid hp f F hF)) (x : X) :
    (irreducibleSubmap hp f F hF O x).support = (orbitSubmap hp f F hF O x).support :=
  UnorderedConfigurationSpace.support_reindexHomeomorph _ _
theorem isSubmap_irreducibleSubmap (O : Quotient (permOrbitSetoid hp f F hF)) :
    IsSubmap (irreducibleSubmap hp f F hF O) f := fun x ↦ by
  rw [support_irreducibleSubmap]; exact Dynamics.isSubmap_orbitSubmap hp f F hF O x
theorem iUnion_support_irreducible (x : X) :
    (⋃ O : Quotient (permOrbitSetoid hp f F hF), (irreducibleSubmap hp f F hF O x).support) =
      (f x).support := by
  simp only [support_irreducibleSubmap]; exact Dynamics.iUnion_support_orbitSubmap hp f F hF x
theorem pairwise_disjoint_support_irreducible {O₁ O₂ : Quotient (permOrbitSetoid hp f F hF)}
    (hne : O₁ ≠ O₂) (x : X) :
    Disjoint (irreducibleSubmap hp f F hF O₁ x).support
      (irreducibleSubmap hp f F hF O₂ x).support := by
  simp only [support_irreducibleSubmap]
  exact Dynamics.pairwise_disjoint_support_orbitSubmap hp f F hF hne x

private noncomputable def irreducibleLift (O : Quotient (permOrbitSetoid hp f F hF)) :
    C(E, orbitConfigSpace p (orbitSize hp f F hF O)) :=
  let e := (Finite.equivFin (orbitIndex hp f F hF O)).symm
  ⟨fun x ↦ ⟨fun j ↦ orbitLift hp f F hF O x (e j),
      (orbitLift hp f F hF O x).injective_comp.comp e.injective⟩,
    continuous_iff.mpr fun j ↦ (continuous_eval (e j)).comp (orbitLift hp f F hF O).2⟩

private lemma irreducibleLift_proj (O : Quotient (permOrbitSetoid hp f F hF)) :
    proj ∘ irreducibleLift hp f F hF O = irreducibleSubmap hp f F hF O ∘ p := by
  let e := (Finite.equivFin (orbitIndex hp f F hF O)).symm
  funext x; apply UnorderedConfigurationSpace.support_ext
  have h1 := support_irreducibleSubmap hp f F hF O (p x)
  have h2 := support_comp_eq_range (orbitLift_proj hp f F hF O) x
  rw [Function.comp_apply, Function.comp_apply, h1, h2, support_proj]
  exact e.surjective.range_comp (fun i ↦ p (orbitLift hp f F hF O x i))

private noncomputable def irreducibleLiftFactorEquiv (O : Quotient (permOrbitSetoid hp f F hF)) :
    Quotient (liftFactorSetoid hp (irreducibleSubmap hp f F hF O)
        (irreducibleLift hp f F hF O) (irreducibleLift_proj hp f F hF O)) ≃
      Quotient (liftFactorSetoid hp (orbitSubmap hp f F hF O)
        (orbitLift hp f F hF O) (orbitLift_proj hp f F hF O)) := by
  refine Quotient.congr
    (Equiv.prodCongr (Equiv.refl π) (Finite.equivFin (orbitIndex hp f F hF O)).symm) fun _ _ ↦ ?_
  rw [← Dynamics.liftFactorConjRel_liftFactorMap_iff_liftFactorSetoid,
    ← Dynamics.liftFactorConjRel_liftFactorMap_iff_liftFactorSetoid]; rfl

/-- Every `irreducibleSubmap` is irreducible (`main.tex`, lines 1210–1213). -/
theorem isIrreducible_irreducibleSubmap [LocallyPathConnectedSpace E] [SimplyConnectedSpace E]
    (O : Quotient (permOrbitSetoid hp f F hF)) :
    IsIrreducible (irreducibleSubmap hp f F hF O) := by
  refine ⟨⟨⟨0, pos_orbitSize hp f F hF O⟩⟩, fun K _ _ hcard g hg ↦ ?_⟩
  rw [Nat.card_fin] at hcard
  exact (Dynamics.isIrreducibleMap_orbitSubmap hp f F hF O).not_isSubmap hcard g fun x ↦
    (hg x).trans (support_irreducibleSubmap hp f F hF O x).le

/-- Uniqueness of Staecker's irreducible components (`main.tex`, line 1213). -/
theorem eq_irreducibleSubmap_of_isIrreducible_of_isSubmap [LocallyPathConnectedSpace E]
    [SimplyConnectedSpace E] {m : ℕ} (g : nValuedMap X m) (hg_irr : IsIrreducible g)
    (hg_sub : IsSubmap g f) :
    ∃! O : Quotient (permOrbitSetoid hp f F hF), m = orbitSize hp f F hF O ∧
      ∀ x : X, (g x).support = (irreducibleSubmap hp f F hF O x).support := by
  obtain ⟨G, hG⟩ := exists_basic_lifting hp g
  have hex : ∀ (e : E) (k : Fin m), ∃ i : Fin n, p (G e k) = p (F e i) := fun e k ↦ by
    have hm : p (G e k) ∈ (g (p e)).support := (support_comp_eq_range hG e).symm ▸ ⟨k, rfl⟩
    obtain ⟨i, hi⟩ := (support_comp_eq_range hF e) ▸ hg_sub (p e) hm; exact ⟨i, hi.symm⟩
  choose idx hidx using hex
  have hidx_loc (k : Fin m) : IsLocallyConstant (fun e : E ↦ idx e k) := by
    rw [IsLocallyConstant.iff_eventually_eq]; intro e₀
    let S : Set E := ⋂ i : {i : Fin n // i ≠ idx e₀ k}, {e : E | p (G e k) ≠ p (F e i.1)}
    have hS_o : IsOpen S := isOpen_iInter_of_finite fun i ↦ isOpen_ne_fun
      (hp.continuous.comp ((continuous_eval k).comp G.2))
      (hp.continuous.comp ((continuous_eval i.1).comp F.2))
    have he₀S : e₀ ∈ S := mem_iInter.mpr fun i hEq ↦
      i.2 ((F e₀).injective_comp (hEq.symm.trans (hidx e₀ k)))
    exact Filter.eventually_of_mem (hS_o.mem_nhds he₀S) fun e heS ↦ by_contra fun hne ↦
      mem_iInter.mp heS ⟨idx e k, hne⟩ (hidx e k)
  let e₀ : E := Classical.arbitrary E; let τ : Fin m → Fin n := fun k ↦ idx e₀ k
  have hτ_eq (e : E) (k : Fin m) : p (G e k) = p (F e (τ k)) := by
    change p (G e k) = p (F e (idx e₀ k))
    rw [← (hidx_loc k).apply_eq_of_preconnectedSpace e e₀]; exact hidx e k
  let k₀ : Fin m := ⟨0, hg_irr.pos⟩
  let O : Quotient (permOrbitSetoid hp f F hF) := Quotient.mk _ (τ k₀)
  have hsub_O : IsSubmap (irreducibleSubmap hp f F hF O) g := fun x ↦ by
    obtain ⟨e, rfl⟩ := hp.surjective x
    rw [support_irreducibleSubmap, Dynamics.support_orbitSubmap_comp, support_comp_eq_range hG]
    rintro _ ⟨i, rfl⟩
    obtain ⟨γ, hγ⟩ := (permOrbitSetoid_iff hp f F hF i.1 (τ k₀)).mp (Quotient.exact i.2)
    let k' : Fin m := liftPermHom hp g G hG γ k₀
    have hτk' : τ k' = i.1 := (F (γ • e₀)).injective_comp <| calc
      p (F (γ • e₀) (τ k')) = p (G (γ • e₀) k') := (hτ_eq _ _).symm
      _ = p (G e₀ k₀) := by rw [liftPermHom_apply_eval hp g G hG γ e₀ k', hp.map_smul]; simp [k']
      _ = p (F e₀ (τ k₀)) := hτ_eq _ _
      _ = p (F (γ • e₀) i.1) := by
        rw [liftPermHom_apply_eval hp f F hF γ e₀ i.1, hp.map_smul]; simp [← hγ]
    exact ⟨k', by change p (G e k') = p (F e i.1); rw [hτ_eq, hτk']⟩
  have hle₁ : orbitSize hp f F hF O ≤ m := by
    have _ : Nonempty X := ⟨p e₀⟩; exact hsub_O.card_le
  have _ : NeZero m := ⟨hg_irr.pos.ne'⟩
  have hle₂ : m ≤ orbitSize hp f F hF O := by_contra fun hlt ↦
    ((isIrreducible_iff g).mp hg_irr (orbitSize hp f F hF O) (pos_orbitSize hp f F hF O)
      (lt_of_not_ge hlt) (irreducibleSubmap hp f F hF O)) hsub_O
  have hm_eq : m = orbitSize hp f F hF O := le_antisymm hle₂ hle₁
  have hsupp_eq (x : X) : (g x).support = (irreducibleSubmap hp f F hF O x).support := by
    refine (Set.eq_of_subset_of_ncard_le (hsub_O x) ?_
      (UnorderedConfigurationSpace.finite_support (g x))).symm
    rw [ncard_nValuedMap_support, ncard_nValuedMap_support, hm_eq]
  refine ⟨O, ⟨hm_eq, hsupp_eq⟩, fun O' ⟨_, hO'⟩ ↦ by_contra fun hne ↦ ?_⟩
  obtain ⟨y, hy⟩ := nonempty_nValuedMap_support g (p e₀)
  have hdisj := pairwise_disjoint_support_irreducible hp f F hF hne (p e₀)
  rw [← hsupp_eq (p e₀), ← hO' (p e₀)] at hdisj; exact Set.disjoint_left.mp hdisj hy hy
end IrreducibleComponentsTop

section IrreducibleComponentsMetric
open Dynamics (orbitIndex orbitSubmap orbitLift orbitLift_proj)
variable {E : Type u} {X : Type v} [TopologicalSpace E] [PreconnectedSpace E] [Nonempty E]
  [MetricSpace X] {p : E → X} {π : Type*} [Group π] [MulAction π E]

private lemma reidemeisterNumber_irreducibleSubmap_eq_orbitSubmap
    (hp : IsQuotientCoveringMap p π) {n : ℕ} (f : nValuedMap X n)
    (F : C(E, orbitConfigSpace p n)) (hF : proj ∘ F = f ∘ p)
    (O : Quotient (permOrbitSetoid hp f F hF)) :
    reidemeisterNumber hp (irreducibleSubmap hp f F hF O) =
      Dynamics.multivaluedReidemeisterNumber hp (orbitSubmap hp f F hF O)
        (orbitLift hp f F hF O) (orbitLift_proj hp f F hF O) := by
  rw [reidemeisterNumber_eq_card_liftFactorClasses hp _ _ (irreducibleLift_proj hp f F hF O),
    Dynamics.multivaluedReidemeisterNumber_def]
  exact ENat.card_congr (irreducibleLiftFactorEquiv hp f F hF O)

theorem reidemeisterNumber_irreducibleSubmap_eq_deckFactorHom
    (hp : IsQuotientCoveringMap p π) {n : ℕ} (f : nValuedMap X n)
    (F : C(E, orbitConfigSpace p n)) (hF : proj ∘ F = f ∘ p)
    {O : Quotient (permOrbitSetoid hp f F hF)} {i : Fin n}
    (hi : Quotient.mk (permOrbitSetoid hp f F hF) i = O) :
    reidemeisterNumber hp (irreducibleSubmap hp f F hF O) =
      Group.reidemeisterNumber (deckFactorHom hp f F hF i) := by
  rw [reidemeisterNumber_irreducibleSubmap_eq_orbitSubmap hp f F hF O,
    Dynamics.multivaluedReidemeisterNumber_def, Group.reidemeisterNumber_def]
  have hrel (a b : π × orbitIndex hp f F hF O) :
      (liftFactorSetoid hp (orbitSubmap hp f F hF O) (orbitLift hp f F hF O)
        (orbitLift_proj hp f F hF O)).r a b ↔ (liftFactorSetoid hp f F hF).r (a.1, a.2.1)
          (b.1, b.2.1) := by
    rw [← Dynamics.liftFactorConjRel_liftFactorMap_iff_liftFactorSetoid,
      ← Dynamics.liftFactorConjRel_liftFactorMap_iff_liftFactorSetoid]; rfl
  let eqO : Quotient (liftFactorSetoid hp (orbitSubmap hp f F hF O) (orbitLift hp f F hF O)
        (orbitLift_proj hp f F hF O)) ≃ {c : Quotient (liftFactorSetoid hp f F hF) //
          ∃ a : π × Fin n, Quotient.mk _ a = c ∧ Quotient.mk (permOrbitSetoid hp f F hF) a.2 = O} :=
    Equiv.ofBijective (Quotient.lift (fun a ↦ ⟨Quotient.mk _ (a.1, a.2.1),
        ⟨(a.1, a.2.1), rfl, a.2.2⟩⟩) fun a b hab ↦ Subtype.ext (Quotient.sound ((hrel a b).mp hab)))
      ⟨fun c₁ c₂ h ↦ by
        induction c₁ using Quotient.inductionOn with | h a₁ => ?_
        induction c₂ using Quotient.inductionOn with | h a₂ => ?_
        exact Quotient.sound ((hrel a₁ a₂).mpr (Quotient.exact (congrArg Subtype.val h))),
      fun ⟨c, a, ha, haO⟩ ↦ ⟨Quotient.mk _ (a.1, ⟨a.2, haO⟩), Subtype.ext ha⟩⟩
  exact (ENat.card_congr ((sigmaOrbitLiftFactorEquiv hp f F hF hi).trans eqO.symm)).symm

/-- **Orbit additivity of $R(f)$** (`main.tex`, line 1216): $R(f) = \sum_O R(f_O)$. -/
theorem reidemeisterNumber_eq_sum_irreducible (hp : IsQuotientCoveringMap p π) {n : ℕ}
    (f : nValuedMap X n) (F : C(E, orbitConfigSpace p n)) (hF : proj ∘ F = f ∘ p) :
    reidemeisterNumber hp f = ∑ᶠ O : Quotient (permOrbitSetoid hp f F hF),
      reidemeisterNumber hp (irreducibleSubmap hp f F hF O) := by
  rw [reidemeisterNumber, Dynamics.reidemeisterNumberOfCover_eq hp f F hF,
    Dynamics.multivaluedReidemeisterNumber_eq_finsum_orbitSubmap hp f F hF]
  congr 1; ext O; exact (reidemeisterNumber_irreducibleSubmap_eq_orbitSubmap hp f F hF O).symm

/-- **Proposition 6.1** (`arXiv:2304.04438v1`, Corollary 4.7 from Staecker, p. 22):
$N(f) = \sum_O N(f_O)$ for the irreducible components $f_O$ of $f$. -/
theorem nielsenNumber_eq_sum_irreducible [CompactSpace X] (hp : IsQuotientCoveringMap p π)
    {n : ℕ} (f : nValuedMap X n) (F : C(E, orbitConfigSpace p n)) (hF : proj ∘ F = f ∘ p) :
    nielsenNumber hp f = ∑ᶠ O : Quotient (permOrbitSetoid hp f F hF),
      nielsenNumber hp (irreducibleSubmap hp f F hF O) := by
  rw [nielsenNumber, Dynamics.nielsenNumberOfCover_eq hp f F hF,
    Dynamics.multivaluedNielsenNumber_eq_finsum_orbitSubmap hp f F hF]
  congr 1; ext O
  rw [nielsenNumber, Dynamics.nielsenNumberOfCover_eq hp _ _ (irreducibleLift_proj hp f F hF O),
    Dynamics.multivaluedNielsenNumber_def, Dynamics.multivaluedNielsenNumber_def]
  refine (Nat.card_congr
    (Equiv.subtypeEquiv (irreducibleLiftFactorEquiv hp f F hF O) fun c ↦ ?_)).symm
  induction c using Quotient.inductionOn with | h a => ?_
  have hiso := Dynamics.isIsolatedFixedPointSubset_fixedPointClass hp
    (irreducibleSubmap hp f F hF O) (irreducibleLift hp f F hF O)
    (irreducibleLift_proj hp f F hF O) (Quotient.mk _ a)
  have hsub : UnorderedConfigurationSpace.IsSubmap (irreducibleSubmap hp f F hF O)
      (orbitSubmap hp f F hF O) := fun x ↦ (support_irreducibleSubmap hp f F hF O x).le
  have heq_set : Dynamics.fixedPointClass hp (irreducibleSubmap hp f F hF O)
        (irreducibleLift hp f F hF O) (irreducibleLift_proj hp f F hF O) (Quotient.mk _ a) =
      Dynamics.fixedPointClass hp (orbitSubmap hp f F hF O) (orbitLift hp f F hF O)
        (orbitLift_proj hp f F hF O)
        (irreducibleLiftFactorEquiv hp f F hF O (Quotient.mk _ a)) := rfl
  rw [← heq_set, (Dynamics.multivaluedFixedPointIndex_eq_of_isSubmap hsub hiso).2]

/-- **Staecker irreducible decomposition and Proposition 6.1** (`main.tex`, lines 1206–1223). -/
theorem irreducibleDecomposition [LocallyPathConnectedSpace E] [SimplyConnectedSpace E]
    [CompactSpace X] (hp : IsQuotientCoveringMap p π) {n : ℕ} [NeZero n]
    (f : nValuedMap X n) :
    ∃ (r : ℕ) (m : Fin r → ℕ) (g : ∀ k : Fin r, nValuedMap X (m k)),
      1 ≤ r ∧ r ≤ n ∧ (∀ k, 0 < m k) ∧ (∑ k : Fin r, m k = n) ∧
        (∀ k, IsIrreducible (g k)) ∧ (∀ k, IsSubmap (g k) f) ∧
        (∀ x : X, (f x).support = ⋃ k : Fin r, (g k x).support) ∧
        (∀ k₁ k₂ : Fin r, k₁ ≠ k₂ → ∀ x : X, Disjoint (g k₁ x).support (g k₂ x).support) ∧
        reidemeisterNumber hp f = ∑ k : Fin r, reidemeisterNumber hp (g k) ∧
        nielsenNumber hp f = ∑ k : Fin r, nielsenNumber hp (g k) := by
  classical
  obtain ⟨F, hF⟩ := exists_basic_lifting hp f
  let Q := Quotient (permOrbitSetoid hp f F hF)
  have _ : Finite Q := Quotient.finite _; have _ : Nonempty Q := ⟨Quotient.mk _ 0⟩
  cases nonempty_fintype Q
  let e : Fin (Nat.card Q) ≃ Q := (Finite.equivFin Q).symm
  have hr_le : Nat.card Q ≤ n := by
    have hinj :=
      Function.injective_surjInv (Quotient.mk_surjective (s := permOrbitSetoid hp f F hF))
    simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using
      Fintype.card_le_of_injective _ hinj
  refine ⟨Nat.card Q, fun k ↦ orbitSize hp f F hF (e k),
    fun k ↦ irreducibleSubmap hp f F hF (e k), Nat.card_pos, hr_le,
    fun k ↦ pos_orbitSize hp f F hF (e k), ?_,
    fun k ↦ isIrreducible_irreducibleSubmap hp f F hF (e k),
    fun k ↦ isSubmap_irreducibleSubmap hp f F hF (e k), fun x ↦ ?_,
    fun k₁ k₂ hne x ↦ pairwise_disjoint_support_irreducible hp f F hF (e.injective.ne hne) x,
    ?_, ?_⟩
  · calc ∑ k, orbitSize hp f F hF (e k) = ∑ᶠ O, orbitSize hp f F hF O := by
          rw [← finsum_comp_equiv e, finsum_eq_sum_of_fintype]
      _ = n := sum_orbitSize_eq hp f F hF
  · rw [← iUnion_support_irreducible hp f F hF x]
    exact (e.surjective.iUnion_comp (fun O ↦ (irreducibleSubmap hp f F hF O x).support)).symm
  · rw [reidemeisterNumber_eq_sum_irreducible hp f F hF,
      ← finsum_comp_equiv e (f := fun O ↦ reidemeisterNumber hp (irreducibleSubmap hp f F hF O)),
      finsum_eq_sum_of_fintype]
  · rw [nielsenNumber_eq_sum_irreducible hp f F hF,
      ← finsum_comp_equiv e (f := fun O ↦ nielsenNumber hp (irreducibleSubmap hp f F hF O)),
      finsum_eq_sum_of_fintype]

end IrreducibleComponentsMetric
end Papers.arxiv_2304_04438
