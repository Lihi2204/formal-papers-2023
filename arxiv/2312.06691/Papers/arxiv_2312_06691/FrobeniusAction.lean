module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arpan Kanrar, Wolfgang Rump, "Involutive
   Yang-Baxter groups never act as Frobenius groups", arXiv:2312.06691,
   https://arxiv.org/abs/2312.06691. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.RepresentationTheory.FrobeniusGroup.Basic

/-!
# Frobenius Permutation Actions, Kernels, and Complement Uniqueness

This module formalizes in Lean with standard Lean axioms the Frobenius permutation group theory
used in Section 3 of Arpan Kanrar and Wolfgang Rump, *Involutive Yang-Baxter groups never act as
Frobenius groups* (`arXiv:2312.06691v1`), bridging between transitive permutation actions in which
nonidentity elements fix at most one point (`IsFrobeniusAction`) and TauCeti's subgroup-level
`TauCeti.IsFrobeniusComplement` and `TauCeti.frobeniusKernelSubgroup`.

## Main declarations

- `Papers.«arxiv-2312.06691».IsFrobeniusAction`, `Papers.«arxiv-2312.06691».IsFrobeniusGroup`:
  transitive permutation actions in which nonidentity elements fix at most one point and at least
  one nonidentity element fixes a point, together with abstract finite Frobenius groups.
- `Papers.«arxiv-2312.06691».IsFrobeniusAction.kernel`,
  `Papers.«arxiv-2312.06691».IsFrobeniusAction.kernel_normal`,
  `Papers.«arxiv-2312.06691».IsFrobeniusAction.kernel_isComplement'_stabilizer`: the Frobenius
  kernel $\{g \in G \mid g = 1 \lor \forall x \in X,\, g \cdot x \neq x\}$ as a normal complement
  to every point stabilizer ($G = K \rtimes G_x$).
- `Papers.«arxiv-2312.06691».IsFrobeniusAction.natCard_stabilizer_dvd_natCard_kernel_sub_one`,
  `Papers.«arxiv-2312.06691».IsFrobeniusAction.coprime_natCard_stabilizer_kernel`: divisibility
  $|G_x| \mid |K| - 1$ and coprimality $\gcd(|G_x|, |K|) = 1$ (Huppert V.8.3).
- `Papers.«arxiv-2312.06691».IsFrobeniusAction.existsUnique_fixedPoint_of_isComplement'`,
  `Papers.«arxiv-2312.06691».isFrobeniusGroup_iff_exists_isFrobeniusAction`: Huppert V.8.17
  uniqueness of Frobenius complements as point stabilizers and coset-action characterization.

## Source correspondence

- Section 3 (`main.tex` lines 462–476, Frobenius actions, Frobenius's theorem, Huppert V.8.3 and
  V.8.17): `IsFrobeniusAction`, `IsFrobeniusAction.kernel`, `IsFrobeniusAction.kernel_normal`,
  `IsFrobeniusAction.kernel_isComplement'_stabilizer`,
  `IsFrobeniusAction.natCard_stabilizer_dvd_natCard_kernel_sub_one`,
  `IsFrobeniusAction.coprime_natCard_stabilizer_kernel`,
  `IsFrobeniusAction.existsUnique_fixedPoint_of_isComplement'`, `IsFrobeniusGroup`,
  `isFrobeniusGroup_iff_exists_isFrobeniusAction`.
-/

@[expose] public section

namespace Papers.arxiv_2312_06691

/-! ### 1. Frobenius Actions, Frobenius Kernel, and Uniqueness of Complements -/

section FrobeniusActionBasic

/-- A group $G$ acts as a Frobenius group on $X$ if the action is pretransitive, every nonidentity
element of $G$ fixes at most one point of $X$, and some nonidentity element fixes a point. -/
def IsFrobeniusAction (G X : Type*) [Group G] [MulAction G X] : Prop :=
  MulAction.IsPretransitive G X ∧
    (∀ g : G, g ≠ 1 → ∀ x y : X, g • x = x → g • y = y → x = y) ∧
    (∃ g : G, g ≠ 1 ∧ ∃ x : X, g • x = x)

/-- Definitional equality for `IsFrobeniusAction`. -/
lemma isFrobeniusAction_def (G X : Type*) [Group G] [MulAction G X] :
    IsFrobeniusAction G X = (MulAction.IsPretransitive G X ∧
      (∀ g : G, g ≠ 1 → ∀ x y : X, g • x = x → g • y = y → x = y) ∧
      (∃ g : G, g ≠ 1 ∧ ∃ x : X, g • x = x)) := rfl

/-- Characterization of `IsFrobeniusAction`. -/
@[simp, grind =] lemma isFrobeniusAction_iff (G X : Type*) [Group G] [MulAction G X] :
    IsFrobeniusAction G X ↔
      MulAction.IsPretransitive G X ∧
        (∀ g : G, g ≠ 1 → ∀ x y : X, g • x = x → g • y = y → x = y) ∧
        (∃ g : G, g ≠ 1 ∧ ∃ x : X, g • x = x) := Iff.rfl

namespace IsFrobeniusAction

section General

variable {G X : Type*} [Group G] [MulAction G X]

/-- A Frobenius action is pretransitive. -/
theorem isPretransitive (hF : IsFrobeniusAction G X) : MulAction.IsPretransitive G X := hF.1

/-- In a Frobenius action, any nonidentity group element fixes at most one point. -/
theorem eq_of_smul_eq_self (hF : IsFrobeniusAction G X) {g : G} (hg : g ≠ 1) {x y : X}
    (hx : g • x = x) (hy : g • y = y) : x = y := hF.2.1 g hg x y hx hy

/-- In a Frobenius action, there exists a nonidentity group element with a fixed point. -/
theorem exists_ne_one_fixed (hF : IsFrobeniusAction G X) :
    ∃ g : G, g ≠ 1 ∧ ∃ x : X, g • x = x := hF.2.2

/-- The carrier of a Frobenius action is nonempty. -/
theorem nonempty (hF : IsFrobeniusAction G X) : Nonempty X :=
  let ⟨_, _, x, _⟩ := hF.exists_ne_one_fixed; ⟨x⟩

/-- A group admitting a Frobenius action is nontrivial. -/
theorem nontrivial_group (hF : IsFrobeniusAction G X) : Nontrivial G :=
  let ⟨g, hg, _⟩ := hF.exists_ne_one_fixed; ⟨⟨g, 1, hg⟩⟩

/-- The carrier of a faithful Frobenius action has at least two distinct elements. -/
theorem nontrivial_carrier [FaithfulSMul G X] (hF : IsFrobeniusAction G X) : Nontrivial X := by
  obtain ⟨g, hg, x, hx⟩ := hF.exists_ne_one_fixed
  have hnotall : ¬ ∀ y : X, g • y = y := fun hall ↦
    hg (eq_of_smul_eq_smul fun y ↦ by rw [hall y, one_smul])
  push Not at hnotall
  obtain ⟨y, hy⟩ := hnotall
  exact ⟨⟨x, y, fun hxy ↦ hy (hxy ▸ hx)⟩⟩

/-- Every point stabilizer of a Frobenius action is nontrivial. -/
theorem stabilizer_ne_bot (hF : IsFrobeniusAction G X) (x : X) :
    MulAction.stabilizer G x ≠ ⊥ := by
  have := hF.isPretransitive
  obtain ⟨g₀, hg₀, x₀, hx₀⟩ := hF.exists_ne_one_fixed
  obtain ⟨a, rfl⟩ := MulAction.exists_smul_eq G x₀ x
  exact Subgroup.ne_bot_iff_exists_ne_one.mpr
    ⟨⟨a * g₀ * a⁻¹, by rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, inv_smul_smul, hx₀]⟩,
      fun h1 ↦ hg₀ (conj_eq_one_iff.mp (congrArg Subtype.val h1))⟩

/-- For any point $x \in X$ of a Frobenius action, the Frobenius kernel set of the stabilizer $G_x$
coincides with $\{g \in G \mid g = 1 \lor \forall y \in X,\, g \cdot y \neq y\}$. -/
theorem frobeniusKernel_stabilizer_eq (hF : IsFrobeniusAction G X) (x : X) :
    TauCeti.frobeniusKernel (MulAction.stabilizer G x) =
      {g : G | g = 1 ∨ ∀ y : X, g • y ≠ y} := by
  have := hF.isPretransitive
  ext g; rw [TauCeti.mem_frobeniusKernel, Set.mem_ofPred_eq]
  refine or_congr Iff.rfl ⟨fun hall y hgy ↦ ?_, fun hall a hga ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := MulAction.exists_smul_eq G x y
    exact hall a (MulAction.mem_stabilizer_iff.mpr (by rw [mul_smul, mul_smul, hgy, inv_smul_smul]))
  · rw [MulAction.mem_stabilizer_iff] at hga
    exact hall (a • x)
      (calc g • (a • x) = a • ((a⁻¹ * g * a) • x) := by rw [mul_smul, mul_smul, smul_inv_smul]
        _ = a • x := by rw [hga])

/-- Every point stabilizer of a Frobenius action is a trivial-intersection subgroup. -/
theorem isTISubgroup_stabilizer (hF : IsFrobeniusAction G X) (x : X) :
    TauCeti.IsTISubgroup (MulAction.stabilizer G x) := by
  rw [TauCeti.isTISubgroup_iff]; intro g k hg hk hgk; by_contra hk1
  rw [MulAction.mem_stabilizer_iff] at hg hk hgk
  have hfix : k • (g⁻¹ • x) = g⁻¹ • x :=
    calc k • (g⁻¹ • x) = g⁻¹ • ((g * k * g⁻¹) • x) := by rw [mul_smul, mul_smul, inv_smul_smul]
      _ = g⁻¹ • x := by rw [hgk]
  exact hg (by simpa [smul_smul] using congrArg (g • ·) (hF.eq_of_smul_eq_self hk1 hk hfix))

end General

/-- Transport a Frobenius action along a group isomorphism and an equivariant bijection. -/
theorem map {G₁ X₁ G₂ X₂ : Type*} [Group G₁] [MulAction G₁ X₁] [Group G₂] [MulAction G₂ X₂]
    (hF : IsFrobeniusAction G₁ X₁) (e : G₁ ≃* G₂) (f : X₁ ≃ X₂)
    (heq : ∀ (g : G₁) (x : X₁), f (g • x) = e g • f x) : IsFrobeniusAction G₂ X₂ := by
  have hsymm : ∀ (g : G₂) (x : X₂), f.symm (g • x) = e.symm g • f.symm x := fun g x ↦
    f.injective (by rw [f.apply_symm_apply, heq, e.apply_symm_apply, f.apply_symm_apply])
  refine ⟨⟨fun x y ↦ ?_⟩, fun g hg x y hx hy ↦ ?_, ?_⟩
  · have := hF.isPretransitive
    obtain ⟨g₁, hg₁⟩ := MulAction.exists_smul_eq G₁ (f.symm x) (f.symm y)
    exact ⟨e g₁, by simpa [heq] using congrArg f hg₁⟩
  · have hg₁ : e.symm g ≠ 1 := fun h ↦ hg (e.symm.injective (by rw [h, map_one]))
    exact f.symm.injective
      (hF.eq_of_smul_eq_self hg₁ (by rw [← hsymm, hx]) (by rw [← hsymm, hy]))
  · obtain ⟨g₁, hg₁, x₁, hx₁⟩ := hF.exists_ne_one_fixed
    exact ⟨e g₁, fun h ↦ hg₁ (e.injective (by rw [h, map_one])), f x₁, by rw [← heq, hx₁]⟩

end IsFrobeniusAction

/-- Frobenius actions are invariant under group isomorphisms and equivariant bijections. -/
theorem isFrobeniusAction_congr {G₁ X₁ G₂ X₂ : Type*} [Group G₁] [MulAction G₁ X₁]
    [Group G₂] [MulAction G₂ X₂] (e : G₁ ≃* G₂) (f : X₁ ≃ X₂)
    (heq : ∀ (g : G₁) (x : X₁), f (g • x) = e g • f x) :
    IsFrobeniusAction G₁ X₁ ↔ IsFrobeniusAction G₂ X₂ :=
  ⟨fun h ↦ h.map e f heq, fun h ↦ h.map e.symm f.symm fun g x ↦
    f.injective (by rw [f.apply_symm_apply, heq, e.apply_symm_apply, f.apply_symm_apply])⟩

end FrobeniusActionBasic

namespace IsFrobeniusAction

section FaithfulStabilizers

variable {G X : Type*} [Group G] [MulAction G X] [FaithfulSMul G X]

/-- Every point stabilizer of a faithful Frobenius action is a proper subgroup. -/
theorem stabilizer_ne_top (hF : IsFrobeniusAction G X) (x : X) :
    MulAction.stabilizer G x ≠ ⊤ := by
  have := hF.isPretransitive; have := hF.nontrivial_carrier
  obtain ⟨y, hy⟩ := exists_ne x
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G x y
  exact fun htop ↦ hy (MulAction.mem_stabilizer_iff.mp (htop ▸ Subgroup.mem_top g))

/-- Every point stabilizer of a faithful Frobenius action is a Frobenius complement. -/
theorem isFrobeniusComplement_stabilizer (hF : IsFrobeniusAction G X) (x : X) :
    TauCeti.IsFrobeniusComplement (MulAction.stabilizer G x) where
  ne_bot := by exact hF.stabilizer_ne_bot x
  ne_top := by exact hF.stabilizer_ne_top x
  isTISubgroup := by exact hF.isTISubgroup_stabilizer x

end FaithfulStabilizers

section FiniteFrobeniusKernel

variable {G X : Type*} [Group G] [MulAction G X] [FaithfulSMul G X] [Finite X]

/-- A group acting faithfully on a finite carrier is finite. -/
theorem finite_group (_hF : IsFrobeniusAction G X) : Finite G :=
  Finite.of_injective (MulAction.toPermHom G X) fun _ _ h ↦
    eq_of_smul_eq_smul fun x ↦ Equiv.congr_fun h x

private lemma kernel_carrier_eq (hF : IsFrobeniusAction G X) :
    let _ : Finite G := hF.finite_group
    (TauCeti.frobeniusKernelSubgroup (hF.isTISubgroup_stabilizer hF.nonempty.some) : Set G) =
      {g : G | g = 1 ∨ ∀ y : X, g • y ≠ y} :=
  let _ : Finite G := hF.finite_group
  (TauCeti.coe_frobeniusKernelSubgroup _).trans (hF.frobeniusKernel_stabilizer_eq _)

/-- The Frobenius kernel of a finite faithful Frobenius action, consisting of $1$ together with all
fixed-point-free elements of $G$ on $X$. -/
def kernel (hF : IsFrobeniusAction G X) : Subgroup G where
  carrier := {g : G | g = 1 ∨ ∀ y : X, g • y ≠ y}
  mul_mem' {a b} ha hb := by
    let _ : Finite G := hF.finite_group; rw [← hF.kernel_carrier_eq] at ha hb ⊢
    exact (TauCeti.frobeniusKernelSubgroup _).mul_mem ha hb
  one_mem' := by exact Or.inl rfl
  inv_mem' {a} ha := by
    let _ : Finite G := hF.finite_group; rw [← hF.kernel_carrier_eq] at ha ⊢
    exact (TauCeti.frobeniusKernelSubgroup _).inv_mem ha

/-- Carrier set of `IsFrobeniusAction.kernel`. -/
theorem coe_kernel (hF : IsFrobeniusAction G X) :
    (hF.kernel : Set G) = {g : G | g = 1 ∨ ∀ y : X, g • y ≠ y} := rfl

/-- Membership characterization for `IsFrobeniusAction.kernel`. -/
@[simp, grind =] lemma mem_kernel_iff (hF : IsFrobeniusAction G X) {g : G} :
    g ∈ hF.kernel ↔ g = 1 ∨ ∀ y : X, g • y ≠ y := Iff.rfl

/-- Uniqueness of the Frobenius kernel across all point stabilizers: `hF.kernel` agrees with
`TauCeti.frobeniusKernelSubgroup` for every $x \in X$. -/
theorem kernel_eq_frobeniusKernelSubgroup (hF : IsFrobeniusAction G X) (x : X) :
    hF.kernel =
      @TauCeti.frobeniusKernelSubgroup G _ hF.finite_group _ (hF.isTISubgroup_stabilizer x) := by
  let _ : Finite G := hF.finite_group
  exact SetLike.coe_injective
    ((hF.coe_kernel.trans (hF.frobeniusKernel_stabilizer_eq x).symm).trans
      (TauCeti.coe_frobeniusKernelSubgroup (hF.isTISubgroup_stabilizer x)).symm)

/-- Frobenius's theorem for a finite faithful Frobenius action: the Frobenius kernel is a normal
subgroup of $G$. -/
theorem kernel_normal (hF : IsFrobeniusAction G X) : hF.kernel.Normal := by
  let _ : Finite G := hF.finite_group
  rw [hF.kernel_eq_frobeniusKernelSubgroup hF.nonempty.some]
  exact TauCeti.frobeniusKernelSubgroup_normal _

/-- For every $x \in X$, the Frobenius kernel complements the stabilizer $G_x$
($G = K \rtimes G_x$). -/
theorem kernel_isComplement'_stabilizer (hF : IsFrobeniusAction G X) (x : X) :
    hF.kernel.IsComplement' (MulAction.stabilizer G x) := by
  let _ : Finite G := hF.finite_group
  rw [hF.kernel_eq_frobeniusKernelSubgroup x]
  exact TauCeti.frobeniusKernel_isComplement' (hF.isTISubgroup_stabilizer x)

/-- The order of the Frobenius kernel equals the cardinality of the carrier $X$. -/
theorem natCard_kernel (hF : IsFrobeniusAction G X) : Nat.card hF.kernel = Nat.card X := by
  let _ : Finite G := hF.finite_group
  have := hF.isPretransitive
  let x₀ : X := hF.nonempty.some
  rw [hF.kernel_eq_frobeniusKernelSubgroup x₀,
    TauCeti.card_frobeniusKernelSubgroup (hF.isTISubgroup_stabilizer x₀), Subgroup.index_eq_card]
  have horb : MulAction.orbit G x₀ = Set.univ :=
    Set.eq_univ_of_forall fun y ↦ MulAction.exists_smul_eq G x₀ y
  exact (Nat.card_congr (MulAction.orbitEquivQuotientStabilizer G x₀).symm).trans
    ((Nat.card_congr (Set.equivOfEq horb)).trans (Nat.card_congr (Equiv.Set.univ X)))

/-- For every $x \in X$, the order of the point stabilizer $G_x$ divides $|K| - 1$. -/
theorem natCard_stabilizer_dvd_natCard_kernel_sub_one (hF : IsFrobeniusAction G X) (x : X) :
    Nat.card (MulAction.stabilizer G x) ∣ Nat.card hF.kernel - 1 := by
  let _ : Finite G := hF.finite_group; rw [hF.kernel_eq_frobeniusKernelSubgroup x]
  exact TauCeti.card_dvd_card_frobeniusKernelSubgroup_sub_one (hF.isTISubgroup_stabilizer x)

/-- For every $x \in X$, the order of the point stabilizer $G_x$ is coprime to the order of the
Frobenius kernel $K$. -/
theorem coprime_natCard_stabilizer_kernel (hF : IsFrobeniusAction G X) (x : X) :
    Nat.Coprime (Nat.card (MulAction.stabilizer G x)) (Nat.card hF.kernel) := by
  let _ : Finite G := hF.finite_group; rw [hF.kernel_eq_frobeniusKernelSubgroup x]
  exact TauCeti.coprime_card_card_frobeniusKernelSubgroup (hF.isTISubgroup_stabilizer x)

/-- The Frobenius kernel of a finite faithful Frobenius action is nontrivial. -/
theorem kernel_ne_bot (hF : IsFrobeniusAction G X) : hF.kernel ≠ ⊥ := by
  let _ : Finite G := hF.finite_group
  rw [hF.kernel_eq_frobeniusKernelSubgroup hF.nonempty.some]
  exact TauCeti.frobeniusKernelSubgroup_ne_bot _ (hF.stabilizer_ne_top _)

/-- The Frobenius kernel of a finite faithful Frobenius action is a proper subgroup. -/
theorem kernel_ne_top (hF : IsFrobeniusAction G X) : hF.kernel ≠ ⊤ := by
  let _ : Finite G := hF.finite_group
  rw [hF.kernel_eq_frobeniusKernelSubgroup hF.nonempty.some]
  exact TauCeti.frobeniusKernelSubgroup_ne_top _ (hF.stabilizer_ne_bot _)

/-- Any complement $H$ to the Frobenius kernel coincides with the stabilizer $G_x$ if and only if
every element of $H$ fixes $x$. -/
theorem eq_stabilizer_iff_forall_smul_eq (hF : IsFrobeniusAction G X) {H : Subgroup G}
    (hKH : hF.kernel.IsComplement' H) (x : X) :
    H = MulAction.stabilizer G x ↔ ∀ h ∈ H, h • x = x := by
  let _ : Finite G := hF.finite_group
  refine ⟨fun hEq h hh ↦ MulAction.mem_stabilizer_iff.mp (hEq ▸ hh), fun hall ↦ ?_⟩
  have hle : H ≤ MulAction.stabilizer G x := fun h hh ↦ MulAction.mem_stabilizer_iff.mpr (hall h hh)
  have hmul := hKH.card_mul_card.trans (hF.kernel_isComplement'_stabilizer x).card_mul_card.symm
  exact Subgroup.eq_of_le_of_card_ge hle
    ((Nat.mul_right_inj (Nat.card_pos (α := hF.kernel)).ne').mp hmul.symm).le

/-- Uniqueness of Frobenius complements: every subgroup $H$ complementing the Frobenius kernel is
the stabilizer $G_x$ of a unique point $x \in X$. -/
theorem existsUnique_fixedPoint_of_isComplement' (hF : IsFrobeniusAction G X) {H : Subgroup G}
    (hKH : hF.kernel.IsComplement' H) : ∃! x : X, H = MulAction.stabilizer G x := by
  classical
  let _ : Finite G := hF.finite_group; let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype X := Fintype.ofFinite X; let _ : Fintype H := Fintype.ofFinite H
  have hHne : H ≠ ⊥ := fun hbot ↦
    hF.kernel_ne_top (Subgroup.isComplement'_bot_right.mp (hbot ▸ hKH))
  have hm_gt : 1 < Fintype.card H := by
    obtain ⟨⟨h, hh⟩, hh1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hHne
    have : Nontrivial H := ⟨⟨⟨h, hh⟩, 1, hh1⟩⟩; exact Fintype.one_lt_card
  have hfix_card : ∀ h : H, h ≠ 1 → Fintype.card (MulAction.fixedBy X h) = 1 := fun h hh1 ↦ by
    have hg1 : (h : G) ≠ 1 := fun hc ↦ hh1 (Subtype.ext hc)
    have hnotK : (h : G) ∉ hF.kernel := fun hk ↦
      hg1 (Subgroup.disjoint_def.mp hKH.disjoint hk h.2)
    have hex : ∃ y : X, (h : G) • y = y := by
      by_contra hno; push Not at hno; exact hnotK (Or.inr hno)
    obtain ⟨y, hy⟩ := hex
    have hsub : MulAction.fixedBy X h = {y} := Set.ext fun z ↦
      ⟨fun hz ↦ hF.eq_of_smul_eq_self hg1 hz hy, fun hz ↦ hz.symm ▸ hy⟩
    rw [Fintype.card_congr (Set.equivOfEq hsub), Fintype.card_unique]
  have hfix_one : Fintype.card (MulAction.fixedBy X (1 : H)) = Fintype.card X :=
    (Fintype.card_congr (Set.equivOfEq (Set.eq_univ_of_forall fun z ↦ one_smul H z))).trans
      (Fintype.card_congr (Equiv.Set.univ X))
  let Ω := Quotient (MulAction.orbitRel H X)
  have hburnside : Fintype.card Ω * Fintype.card H = Fintype.card X + (Fintype.card H - 1) := by
    rw [← MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group H X,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : H)), hfix_one,
      Finset.sum_congr rfl fun h hh ↦ hfix_card h (Finset.ne_of_mem_erase hh), Finset.sum_const,
      smul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  let orbCard : Ω → ℕ := fun ω ↦ Fintype.card (MulAction.orbit H ω.out)
  have horb_sum : ∑ ω : Ω, orbCard ω = Fintype.card X := by
    simpa only [Fintype.card_sigma] using
      (Fintype.card_congr (MulAction.selfEquivSigmaOrbits H X)).symm
  have horb_dvd : ∀ ω : Ω,
      orbCard ω * Fintype.card (MulAction.stabilizer H ω.out) = Fintype.card H :=
    fun ω ↦ MulAction.card_orbit_mul_card_stabilizer_eq_card_group H ω.out
  have horb_le : ∀ ω : Ω, orbCard ω ≤ Fintype.card H := fun ω ↦ by
    have : 0 < Fintype.card (MulAction.stabilizer H ω.out) := Fintype.card_pos
    nlinarith [horb_dvd ω]
  have hdef_sum : ∑ ω : Ω, (Fintype.card H - orbCard ω) = Fintype.card H - 1 := by
    have hadd : (∑ ω : Ω, (Fintype.card H - orbCard ω)) + ∑ ω : Ω, orbCard ω =
        Fintype.card Ω * Fintype.card H := by
      rw [← Finset.sum_add_distrib,
        Finset.sum_congr rfl fun ω _ ↦ Nat.sub_add_cancel (horb_le ω), Finset.sum_const,
        Finset.card_univ, smul_eq_mul]
    omega
  have htwo_mul : ∀ ω : Ω, orbCard ω < Fintype.card H →
      Fintype.card H ≤ 2 * (Fintype.card H - orbCard ω) := fun ω hlt ↦ by
    have hst_ne0 : Fintype.card (MulAction.stabilizer H ω.out) ≠ 0 := Fintype.card_pos.ne'
    have hst_ne1 : Fintype.card (MulAction.stabilizer H ω.out) ≠ 1 := fun h1 ↦ by
      have hd := horb_dvd ω; rw [h1, mul_one] at hd; exact hlt.ne hd
    have hst2 : 2 ≤ Fintype.card (MulAction.stabilizer H ω.out) := by omega
    have h2orb : 2 * orbCard ω ≤ Fintype.card H := by nlinarith [horb_dvd ω]
    omega
  have hex_lt : ∃ ω₀ : Ω, 0 < Fintype.card H - orbCard ω₀ := by
    by_contra hall0; push Not at hall0
    have hzero := Finset.sum_eq_zero (s := Finset.univ) fun ω _ ↦ Nat.le_zero.mp (hall0 ω)
    omega
  obtain ⟨ω₀, hω₀⟩ := hex_lt
  have huniq_orb : ∀ ω : Ω, ω ≠ ω₀ → Fintype.card H - orbCard ω = 0 := fun ω hne ↦ by
    by_contra hpos
    have hb₀ := htwo_mul ω₀ (by omega); have hb₁ := htwo_mul ω (by omega)
    have hpair : (Fintype.card H - orbCard ω₀) + (Fintype.card H - orbCard ω) ≤
        ∑ u : Ω, (Fintype.card H - orbCard u) := by
      simpa only [Finset.sum_pair hne.symm] using
        Finset.sum_le_sum_of_subset (Finset.subset_univ ({ω₀, ω} : Finset Ω))
          (f := fun u ↦ Fintype.card H - orbCard u)
    omega
  have horb₀_one : orbCard ω₀ = 1 := by
    have hsingle : ∑ ω : Ω, (Fintype.card H - orbCard ω) = Fintype.card H - orbCard ω₀ :=
      Finset.sum_eq_single ω₀ (fun ω _ hne ↦ huniq_orb ω hne)
        fun hmem ↦ absurd (Finset.mem_univ ω₀) hmem
    have := horb_le ω₀; omega
  have hsub_orb : Subsingleton (MulAction.orbit H ω₀.out) :=
    Fintype.card_le_one_iff_subsingleton.mp horb₀_one.le
  have hall_fix : ∀ h ∈ H, h • ω₀.out = ω₀.out := fun h hh ↦
    congrArg Subtype.val
      (Subsingleton.elim (⟨h • ω₀.out, ⟨⟨h, hh⟩, rfl⟩⟩ : MulAction.orbit H ω₀.out)
        ⟨ω₀.out, MulAction.mem_orbit_self ω₀.out⟩)
  refine ⟨ω₀.out, (hF.eq_stabilizer_iff_forall_smul_eq hKH ω₀.out).mpr hall_fix, fun y hy ↦ ?_⟩
  obtain ⟨⟨h, hh⟩, hh1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hHne
  exact hF.eq_of_smul_eq_self (fun hc ↦ hh1 (Subtype.ext hc))
    ((hF.eq_stabilizer_iff_forall_smul_eq hKH y).mp hy h hh) (hall_fix h hh)

/-- Every subgroup $H$ complementing the Frobenius kernel fixes a unique point of $X$. -/
theorem existsUnique_forall_smul_eq_of_isComplement' (hF : IsFrobeniusAction G X) {H : Subgroup G}
    (hKH : hF.kernel.IsComplement' H) : ∃! x : X, ∀ h ∈ H, h • x = x := by
  simp_rw [← hF.eq_stabilizer_iff_forall_smul_eq hKH]
  exact hF.existsUnique_fixedPoint_of_isComplement' hKH

end FiniteFrobeniusKernel

end IsFrobeniusAction

section AbstractFrobeniusGroup

universe u

/-- A finite group $G$ is a Frobenius group if it contains a Frobenius complement subgroup $H$. -/
def IsFrobeniusGroup (G : Type*) [Group G] : Prop :=
  Finite G ∧ ∃ H : Subgroup G, TauCeti.IsFrobeniusComplement H

/-- Definitional equality for `IsFrobeniusGroup`. -/
lemma isFrobeniusGroup_def (G : Type*) [Group G] :
    IsFrobeniusGroup G = (Finite G ∧ ∃ H : Subgroup G, TauCeti.IsFrobeniusComplement H) := rfl

/-- Characterization of `IsFrobeniusGroup`. -/
@[simp, grind =] lemma isFrobeniusGroup_iff (G : Type*) [Group G] :
    IsFrobeniusGroup G ↔ Finite G ∧ ∃ H : Subgroup G, TauCeti.IsFrobeniusComplement H := Iff.rfl

/-- Left coset multiplication on $G / H$ is faithful whenever $H$ is a Frobenius complement. -/
theorem faithfulSMul_quotient_of_isFrobeniusComplement {G : Type*} [Group G] {H : Subgroup G}
    (hH : TauCeti.IsFrobeniusComplement H) : FaithfulSMul G (G ⧸ H) := by
  have hcore : H.normalCore = ⊥ := (Subgroup.eq_bot_iff_forall _).mpr fun k hk ↦ by
    obtain ⟨g, hg⟩ : ∃ g : G, g ∉ H := by
      by_contra hall; push Not at hall; exact hH.ne_top ((Subgroup.eq_top_iff' H).mpr hall)
    exact hH.isTISubgroup.eq_one hg (H.normalCore_le hk)
      (H.normalCore_le ((Subgroup.normalCore_normal H).conj_mem k hk g))
  exact ⟨fun h ↦ ((MonoidHom.ker_eq_bot_iff (MulAction.toPermHom G (G ⧸ H))).mp
    (Subgroup.normalCore_eq_ker H ▸ hcore)) (Equiv.ext h)⟩

/-- Left multiplication on $G / H$ is a Frobenius action whenever $H$ is a Frobenius complement. -/
theorem isFrobeniusAction_quotient_of_isFrobeniusComplement {G : Type*} [Group G] {H : Subgroup G}
    (hH : TauCeti.IsFrobeniusComplement H) : IsFrobeniusAction G (G ⧸ H) := by
  have hmem_iff : ∀ (g x : G), g • (x : G ⧸ H) = (x : G ⧸ H) ↔ x⁻¹ * g * x ∈ H := fun g x ↦ by
    change (QuotientGroup.mk (g * x) : G ⧸ H) = QuotientGroup.mk x ↔ _
    rw [QuotientGroup.eq, (by group : (g * x)⁻¹ * x = (x⁻¹ * g * x)⁻¹), H.inv_mem_iff]
  refine ⟨inferInstance, fun g hg q₁ q₂ hq₁ hq₂ ↦ ?_, ?_⟩
  · refine Quotient.inductionOn₂' q₁ q₂ (fun x y hx hy ↦ ?_) hq₁ hq₂
    change g • (x : G ⧸ H) = (x : G ⧸ H) at hx; change g • (y : G ⧸ H) = (y : G ⧸ H) at hy
    rw [hmem_iff] at hx hy
    have hx1 : x⁻¹ * g * x ≠ 1 := fun h1 ↦ hg (by
      rw [(by group : g = x * (x⁻¹ * g * x) * x⁻¹), h1, mul_one, mul_inv_cancel])
    have hyx : y⁻¹ * x ∈ H := by
      by_contra hnot
      exact hx1 (hH.isTISubgroup.eq_one hnot hx
        ((by group : (y⁻¹ * x) * (x⁻¹ * g * x) * (y⁻¹ * x)⁻¹ = y⁻¹ * g * y) ▸ hy))
    change (QuotientGroup.mk x : G ⧸ H) = QuotientGroup.mk y
    rw [QuotientGroup.eq, (by group : x⁻¹ * y = (y⁻¹ * x)⁻¹)]; exact H.inv_mem hyx
  · obtain ⟨⟨h, hh⟩, hh1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hH.ne_bot
    exact ⟨h, fun hc ↦ hh1 (Subtype.ext hc), (1 : G), (hmem_iff h 1).mpr (by simpa using hh)⟩

/-- Any group acting faithfully as a Frobenius group on a finite carrier is a Frobenius group. -/
theorem IsFrobeniusAction.isFrobeniusGroup {G X : Type*} [Group G] [MulAction G X]
    [FaithfulSMul G X] [Finite X] (hF : IsFrobeniusAction G X) : IsFrobeniusGroup G :=
  ⟨hF.finite_group, MulAction.stabilizer G hF.nonempty.some,
    hF.isFrobeniusComplement_stabilizer hF.nonempty.some⟩

/-- A group $G$ is a finite Frobenius group if and only if it admits a faithful Frobenius action on
a finite carrier. -/
theorem isFrobeniusGroup_iff_exists_isFrobeniusAction {G : Type u} [Group G] :
    IsFrobeniusGroup G ↔
      ∃ (X : Type u) (_ : MulAction G X) (_ : FaithfulSMul G X) (_ : Finite X),
        IsFrobeniusAction G X := by
  refine ⟨fun ⟨hfin, H, hH⟩ ↦ ?_, fun ⟨X, _, _, _, hF⟩ ↦ hF.isFrobeniusGroup⟩
  let _ : Finite G := hfin
  exact ⟨G ⧸ H, inferInstance, faithfulSMul_quotient_of_isFrobeniusComplement hH, inferInstance,
    isFrobeniusAction_quotient_of_isFrobeniusComplement hH⟩

end AbstractFrobeniusGroup

end Papers.arxiv_2312_06691
