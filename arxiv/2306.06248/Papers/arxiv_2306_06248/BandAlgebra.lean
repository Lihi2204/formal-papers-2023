module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achintya Raya Polavarapu, Vladimir G.
   Troitsky, "A representation of sup-completion", arXiv:2306.06248v1,
   https://arxiv.org/abs/2306.06248v1, DOI: https://doi.org/10.1090/proc/16796. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.VectorLattice.Band

/-!
# Complete Boolean Algebra of Bands in Archimedean Vector Lattices

Bundled bands (`Band X`) of an Archimedean real vector lattice `X` equipped with their
`CompleteBooleanAlgebra` structure via disjoint complements and the bipolar theorem $B = B^{dd}$,
together with principal band (`Band.principal`) identities used in the Maeda–Ogasawara
representation for Polavarapu–Troitsky (*A representation of sup-completion*, `arXiv:2306.06248`).

## Main declarations

- `Papers.«arxiv-2306.06248».Band`, `Papers.«arxiv-2306.06248».Band.instCompleteBooleanAlgebra`,
  `Papers.«arxiv-2306.06248».Band.principal`,
  `Papers.«arxiv-2306.06248».Band.compl_anti`,
  `Papers.«arxiv-2306.06248».Band.le_compl_iff_inf_eq_bot`,
  `Papers.«arxiv-2306.06248».Band.disjoint_iff_principal_inf_eq_bot`,
  `Papers.«arxiv-2306.06248».Band.principal_le_compl_principal_iff`,
  `Papers.«arxiv-2306.06248».Band.principal_inf_of_nonneg`

## Source correspondence

- Section 1 (`main.tex`, lines 142–145) and Section 4
  (lines 556–564): complete Boolean algebra of bands in an Archimedean vector lattice.
-/

public section

namespace Papers.arxiv_2306_06248

open Set VectorLattice

/-- A bundled band (order-closed solid linear subspace) of a real vector lattice `X`. -/
@[ext]
structure Band (X : Type*) [AddCommGroup X] [Lattice X] [Module ℝ X] where
  /-- The underlying real submodule of `X`. -/
  toSubmodule : Submodule ℝ X
  /-- Proof that `toSubmodule` is a band (`VectorLattice.IsBand`). -/
  isBand : VectorLattice.IsBand toSubmodule

namespace Band

section Basic
variable {X : Type*} [AddCommGroup X] [Lattice X] [Module ℝ X]

/-- Membership of elements of `X` in a bundled band `B : Band X`. -/
instance instSetLike : SetLike (Band X) X where
  coe B := B.toSubmodule
  coe_injective _ _ h := Band.ext (SetLike.coe_injective h)

/-- Subset inclusion partial order on `Band X`. -/
instance instPartialOrder : PartialOrder (Band X) := PartialOrder.ofSetLike (Band X)

/-- `Band.toSubmodule` is injective. -/
theorem toSubmodule_injective : Function.Injective (Band.toSubmodule (X := X)) :=
  fun _ _ ↦ Band.ext

/-- Membership in `B.toSubmodule` agrees with `SetLike` membership in `B : Band X`. -/
@[simp, grind =] lemma mem_toSubmodule {B : Band X} {x : X} : x ∈ B.toSubmodule ↔ x ∈ B := Iff.rfl

/-- Membership in a constructed band agrees with membership in its underlying submodule. -/
@[simp, grind =] lemma mem_mk {M : Submodule ℝ X} {hM : VectorLattice.IsBand M} {x : X} :
    x ∈ (⟨M, hM⟩ : Band X) ↔ x ∈ M := Iff.rfl

/-- Order comparison on `Band X` agrees with submodule inclusion. -/
@[simp] lemma toSubmodule_le_toSubmodule {A B : Band X} : A.toSubmodule ≤ B.toSubmodule ↔ A ≤ B :=
  Iff.rfl

/-- Greatest band `⊤` (the whole vector lattice `X`). -/
instance instOrderTop : OrderTop (Band X) where
  top := ⟨⊤, VectorLattice.isBand_top⟩
  le_top _ _ _ := trivial

/-- Underlying submodule of `⊤ : Band X`. -/
@[simp] lemma toSubmodule_top : (⊤ : Band X).toSubmodule = ⊤ := rfl
/-- Every element belongs to `⊤ : Band X`. -/
@[simp] lemma mem_top (x : X) : x ∈ (⊤ : Band X) := trivial

/-- Binary intersection of bands. -/
instance instMin : Min (Band X) where
  min A B := ⟨A.toSubmodule ⊓ B.toSubmodule,
    ⟨fun _ _ hxy hy ↦ ⟨A.isBand.1 hxy hy.1, B.isBand.1 hxy hy.2⟩,
     fun _ _ hS hx ↦ ⟨A.isBand.2 (fun s hs ↦ (hS s hs).1) hx,
       B.isBand.2 (fun s hs ↦ (hS s hs).2) hx⟩⟩⟩

/-- Underlying submodule of `A ⊓ B` in `Band X`. -/
@[simp] lemma toSubmodule_inf (A B : Band X) :
    (A ⊓ B).toSubmodule = A.toSubmodule ⊓ B.toSubmodule := rfl

/-- Membership in `A ⊓ B` is conjunction of memberships. -/
@[simp, grind =] lemma mem_inf {A B : Band X} {x : X} : x ∈ A ⊓ B ↔ x ∈ A ∧ x ∈ B := Iff.rfl

/-- Arbitrary intersection of a set of bands. -/
instance instInfSet : InfSet (Band X) where
  sInf S := ⟨sInf (Band.toSubmodule '' S),
    VectorLattice.isBand_sInf (by rintro _ ⟨B, _, rfl⟩; exact B.isBand)⟩

/-- Underlying submodule of `sInf S` in `Band X`. -/
@[simp] lemma toSubmodule_sInf (S : Set (Band X)) :
    (sInf S).toSubmodule = sInf (Band.toSubmodule '' S) := rfl

/-- Membership in `sInf S` is universal membership across `B ∈ S`. -/
@[simp, grind =] lemma mem_sInf {S : Set (Band X)} {x : X} : x ∈ sInf S ↔ ∀ B ∈ S, x ∈ B := by
  change x ∈ (sInf (Band.toSubmodule '' S) : Submodule ℝ X) ↔ _; simp [Submodule.mem_sInf]

/-- The principal band generated by an element `x : X`. -/
@[expose]
def principal (x : X) : Band X :=
  ⟨VectorLattice.principalBand x, VectorLattice.isBand_principalBand x⟩

/-- Definitional unfolding of `Band.principal`. -/
lemma principal_def (x : X) :
    principal x = ⟨VectorLattice.principalBand x, VectorLattice.isBand_principalBand x⟩ := rfl

/-- Underlying submodule of `Band.principal x` is `VectorLattice.principalBand x`. -/
@[simp] lemma toSubmodule_principal (x : X) :
    (principal x).toSubmodule = VectorLattice.principalBand x := rfl

/-- Every element belongs to the principal band it generates. -/
theorem mem_principal_self (x : X) : x ∈ principal x := VectorLattice.mem_principalBand_self x

/-- Universal property of `Band.principal`: `principal x ≤ B ↔ x ∈ B`. -/
@[simp, grind =] theorem principal_le_iff {x : X} {B : Band X} : principal x ≤ B ↔ x ∈ B :=
  VectorLattice.principalBand_le_iff B.isBand

/-- Monotonicity of `Band.principal` under modulus comparison `|x| ≤ |y|`. -/
theorem principal_mono_of_abs_le {x y : X} (h : |x| ≤ |y|) : principal x ≤ principal y :=
  principal_le_iff.mpr ((principal y).isBand.isOrderIdeal.mem_of_abs_le h (mem_principal_self y))

/-- Scaling by a nonzero real scalar preserves the principal band. -/
theorem principal_smul_of_ne_zero {c : ℝ} (hc : c ≠ 0) (x : X) :
    principal (c • x) = principal x := by
  refine le_antisymm ?_ ?_ <;> rw [principal_le_iff]
  · exact (principal x).toSubmodule.smul_mem c (mem_principal_self x)
  · have h : c⁻¹ • (c • x) ∈ principal (c • x) :=
      (principal (c • x)).toSubmodule.smul_mem c⁻¹ (mem_principal_self (c • x))
    rwa [inv_smul_smul₀ hc] at h
end Basic

section Ordered
variable {X : Type*} [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X] [Module ℝ X]

/-- Least band `⊥` (the zero subspace `{0}`). -/
instance instOrderBot : OrderBot (Band X) where
  bot := ⟨⊥, VectorLattice.isBand_bot⟩
  bot_le B _ hx := by rw [(Submodule.mem_bot ℝ).mp hx]; exact B.toSubmodule.zero_mem

/-- Inhabited instance on `Band X` witnessed by `⊥`. -/
instance instInhabited : Inhabited (Band X) := ⟨⊥⟩

/-- Underlying submodule of `⊥ : Band X`. -/
@[simp] lemma toSubmodule_bot : (⊥ : Band X).toSubmodule = ⊥ := rfl
/-- Membership in `⊥ : Band X` means `x = 0`. -/
@[simp, grind =] lemma mem_bot {x : X} : x ∈ (⊥ : Band X) ↔ x = 0 := Submodule.mem_bot ℝ
/-- `Band.principal 0` is the bottom band `⊥`. -/
@[simp] theorem principal_zero : principal (0 : X) = ⊥ := Band.ext VectorLattice.principalBand_zero

/-- `Band.principal x` equals `⊥` if and only if `x = 0`. -/
@[simp, grind =] theorem principal_eq_bot_iff {x : X} : principal x = ⊥ ↔ x = 0 :=
  ⟨fun h ↦ mem_bot.mp (h ▸ mem_principal_self x), by rintro rfl; exact principal_zero⟩

/-- `Band.principal |x| = Band.principal x`. -/
@[simp] theorem principal_abs (x : X) : principal |x| = principal x :=
  Band.ext (VectorLattice.principalBand_abs x)

section DisjointComplement
variable [PosSMulMono ℝ X]

/-- Disjoint complement $B^d$ on `Band X`. -/
instance instCompl : Compl (Band X) where
  compl B := ⟨VectorLattice.disjointComplementSubmodule (B : Set X),
    VectorLattice.isBand_disjointComplementSubmodule (B : Set X)⟩

/-- Underlying submodule of `Bᶜ` in `Band X`. -/
@[simp] lemma toSubmodule_compl (B : Band X) :
    Bᶜ.toSubmodule = VectorLattice.disjointComplementSubmodule (B : Set X) := rfl

/-- Membership in `Bᶜ` means disjointness from all elements of `B`. -/
@[simp, grind =] lemma mem_compl_iff {B : Band X} {x : X} :
    x ∈ Bᶜ ↔ ∀ y ∈ B, VectorLattice.Disjoint x y := Iff.rfl

/-- Disjoint complement is antitone on `Band X`. -/
theorem compl_anti {A B : Band X} (h : A ≤ B) : Bᶜ ≤ Aᶜ := fun _ hx y hy ↦ hx y (h hy)

/-- Orthogonality Galois criterion `A ≤ Bᶜ ↔ A ⊓ B = ⊥` in `Band X`. -/
theorem le_compl_iff_inf_eq_bot {A B : Band X} : A ≤ Bᶜ ↔ A ⊓ B = ⊥ := by
  refine ⟨fun h ↦ le_antisymm (fun x hx ↦ mem_bot.mpr ?_) bot_le, fun h x hxA y hyB ↦ ?_⟩
  · exact VectorLattice.disjoint_self_iff.mp (h hx.1 x hx.2)
  · rw [VectorLattice.disjoint_iff]
    have h1 : |x| ⊓ |y| ∈ A := A.isBand.isOrderIdeal.mem_of_nonneg_of_le
      (le_inf (abs_nonneg x) (abs_nonneg y)) inf_le_left (A.isBand.isOrderIdeal.abs_mem hxA)
    have h2 : |x| ⊓ |y| ∈ B := B.isBand.isOrderIdeal.mem_of_nonneg_of_le
      (le_inf (abs_nonneg x) (abs_nonneg y)) inf_le_right (B.isBand.isOrderIdeal.abs_mem hyB)
    exact mem_bot.mp (h ▸ ⟨h1, h2⟩)

/-- `principal x ≤ (principal y)ᶜ` if and only if `x` and `y` are disjoint in `X`. -/
theorem principal_le_compl_principal_iff {x y : X} :
    principal x ≤ (principal y)ᶜ ↔ VectorLattice.Disjoint x y := by
  refine ⟨fun h ↦ h (mem_principal_self x) y (mem_principal_self y), fun hxy ↦ ?_⟩
  have h1 : principal x ≤ ⟨VectorLattice.disjointComplementSubmodule {y},
      VectorLattice.isBand_disjointComplementSubmodule {y}⟩ :=
    principal_le_iff.mpr fun z hz ↦ by rwa [Set.mem_singleton_iff.mp hz]
  intro w hw z hz
  have h2 : principal y ≤ ⟨VectorLattice.disjointComplementSubmodule {w},
      VectorLattice.isBand_disjointComplementSubmodule {w}⟩ :=
    principal_le_iff.mpr fun t ht ↦ by
      rw [Set.mem_singleton_iff.mp ht]; exact (h1 hw y rfl).symm
  exact (h2 hz w rfl).symm

/-- Two elements of `X` are disjoint if and only if their principal bands have bottom meet. -/
theorem disjoint_iff_principal_inf_eq_bot {x y : X} :
    VectorLattice.Disjoint x y ↔ principal x ⊓ principal y = ⊥ := by
  rw [← principal_le_compl_principal_iff, le_compl_iff_inf_eq_bot]

/-- Binary join `(Aᶜ ⊓ Bᶜ)ᶜ` on `Band X`. -/
instance instMax : Max (Band X) where max A B := (Aᶜ ⊓ Bᶜ)ᶜ
/-- Arbitrary join `(sInf (Compl.compl '' S))ᶜ` on `Band X`. -/
instance instSupSet : SupSet (Band X) where sSup S := (sInf (Compl.compl '' S))ᶜ
end DisjointComplement

section Archimedean
variable [PosSMulMono ℝ X] [IsArchimedeanLatticeGroup X]

private lemma compl_compl_aux (B : Band X) : Bᶜᶜ = B :=
  Band.ext (VectorLattice.isBand_iff_eq_doubleDisjointComplement.mp B.isBand).symm

private lemma compl_le_compl_iff_aux {A B : Band X} : Aᶜ ≤ Bᶜ ↔ B ≤ A :=
  ⟨fun h ↦ by simpa [compl_compl_aux] using compl_anti h, compl_anti⟩

omit [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [IsArchimedeanLatticeGroup X] in
private lemma inf_comm_aux (A B : Band X) : A ⊓ B = B ⊓ A := SetLike.ext fun _ ↦ and_comm

omit [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [IsArchimedeanLatticeGroup X] in
private lemma inf_assoc_aux (A B C : Band X) : (A ⊓ B) ⊓ C = A ⊓ (B ⊓ C) :=
  SetLike.ext fun _ ↦ and_assoc

private lemma le_sup_left_aux (A B : Band X) : A ≤ A ⊔ B := by
  change A ≤ (Aᶜ ⊓ Bᶜ)ᶜ; rw [← compl_le_compl_iff_aux, compl_compl_aux]; exact fun _ hx ↦ hx.1

private lemma le_sup_right_aux (A B : Band X) : B ≤ A ⊔ B := by
  change B ≤ (Aᶜ ⊓ Bᶜ)ᶜ; rw [← compl_le_compl_iff_aux, compl_compl_aux]; exact fun _ hx ↦ hx.2

private lemma sup_le_aux {A B C : Band X} (hA : A ≤ C) (hB : B ≤ C) : A ⊔ B ≤ C := by
  change (Aᶜ ⊓ Bᶜ)ᶜ ≤ C; rw [← compl_le_compl_iff_aux, compl_compl_aux]
  exact fun _ hx ↦ ⟨compl_anti hA hx, compl_anti hB hx⟩

private lemma inf_sup_left_le (A B C : Band X) : A ⊓ (B ⊔ C) ≤ (A ⊓ B) ⊔ (A ⊓ C) := by
  set D := (A ⊓ B) ⊔ (A ⊓ C)
  have hB : B ≤ (A ⊓ Dᶜ)ᶜ := by
    rw [le_compl_iff_inf_eq_bot, inf_comm_aux, inf_assoc_aux, inf_comm_aux Dᶜ B, ← inf_assoc_aux,
      ← le_compl_iff_inf_eq_bot, compl_compl_aux]
    exact le_sup_left_aux (A ⊓ B) (A ⊓ C)
  have hC : C ≤ (A ⊓ Dᶜ)ᶜ := by
    rw [le_compl_iff_inf_eq_bot, inf_comm_aux, inf_assoc_aux, inf_comm_aux Dᶜ C, ← inf_assoc_aux,
      ← le_compl_iff_inf_eq_bot, compl_compl_aux]
    exact le_sup_right_aux (A ⊓ B) (A ⊓ C)
  have hBC : B ⊔ C ≤ (A ⊓ Dᶜ)ᶜ := sup_le_aux hB hC
  rwa [le_compl_iff_inf_eq_bot, inf_comm_aux, inf_assoc_aux, inf_comm_aux Dᶜ (B ⊔ C),
    ← inf_assoc_aux, ← le_compl_iff_inf_eq_bot, compl_compl_aux] at hBC

/-- The bands of an Archimedean real vector lattice `X` form a `CompleteBooleanAlgebra`. -/
instance instCompleteBooleanAlgebra : CompleteBooleanAlgebra (Band X) where
  __ := instPartialOrder
  bot := ⊥
  bot_le _ := bot_le
  top := ⊤
  le_top _ := le_top
  inf := (· ⊓ ·)
  inf_le_left _ _ _ hx := hx.1
  inf_le_right _ _ _ hx := hx.2
  le_inf _ _ _ h1 h2 _ hx := ⟨h1 hx, h2 hx⟩
  sup := (· ⊔ ·)
  le_sup_left a b := by exact le_sup_left_aux a b
  le_sup_right a b := by exact le_sup_right_aux a b
  sup_le _ _ _ ha hb := by exact sup_le_aux ha hb
  sSup := sSup
  isLUB_sSup S := by
    refine ⟨fun B hB ↦ ?_, fun C hC ↦ ?_⟩
    · change B ≤ (sInf (Compl.compl '' S))ᶜ
      rw [← compl_le_compl_iff_aux, compl_compl_aux]
      exact fun _ hx ↦ mem_sInf.mp hx Bᶜ ⟨B, hB, rfl⟩
    · change (sInf (Compl.compl '' S))ᶜ ≤ C
      rw [← compl_le_compl_iff_aux, compl_compl_aux]
      exact fun _ hx ↦ mem_sInf.mpr (by rintro _ ⟨B, hB, rfl⟩; exact compl_anti (hC hB) hx)
  sInf := sInf
  isGLB_sInf S :=
    ⟨fun B hB _ hx ↦ mem_sInf.mp hx B hB, fun C hC _ hx ↦ mem_sInf.mpr fun B hB ↦ hC hB hx⟩
  compl := Compl.compl
  sdiff A B := A ⊓ Bᶜ
  himp A B := B ⊔ Aᶜ
  sdiff_eq _ _ := rfl
  himp_eq _ _ := rfl
  inf_compl_le_bot B := by
    rw [inf_comm_aux]; exact ((le_compl_iff_inf_eq_bot (A := Bᶜ) (B := B)).mp le_rfl).le
  top_le_sup_compl B := by
    change ⊤ ≤ (Bᶜ ⊓ Bᶜᶜ)ᶜ
    rw [compl_compl_aux, (le_compl_iff_inf_eq_bot (A := Bᶜ) (B := B)).mp le_rfl]
    exact fun x _ _ hy ↦ (mem_bot.mp hy) ▸ VectorLattice.disjoint_zero_right x
  le_sup_inf x y z := by
    have h1 := inf_sup_left_le (x ⊔ y) x z
    have hzx : z ⊓ x ≤ x := fun _ hx ↦ hx.2
    have hxyx : (x ⊔ y) ⊓ x ≤ x := fun _ hx ↦ hx.2
    have h3 : (x ⊔ y) ⊓ z ≤ x ⊔ (y ⊓ z) := by
      rw [inf_comm_aux]
      exact (inf_sup_left_le z x y).trans (sup_le_aux (hzx.trans (le_sup_left_aux _ _))
        (by rw [inf_comm_aux z y]; exact le_sup_right_aux _ _))
    exact h1.trans (sup_le_aux (hxyx.trans (le_sup_left_aux _ _)) h3)

/-- Infinite distributivity `A ⊓ sSup S ≤ ⨆ B ∈ S, (A ⊓ B)` in `Band X`. -/
theorem inf_sSup_le_biSup (A : Band X) (S : Set (Band X)) : A ⊓ sSup S ≤ ⨆ B ∈ S, (A ⊓ B) :=
  (inf_sSup_eq (a := A) (s := S)).le

/-- For nonnegative elements `0 ≤ a, b`, `principal (a ⊓ b) = principal a ⊓ principal b`. -/
theorem principal_inf_of_nonneg {a b : X} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    principal (a ⊓ b) = principal a ⊓ principal b := by
  have hab_a : |a ⊓ b| ≤ |a| := by rw [abs_of_nonneg (le_inf ha hb), abs_of_nonneg ha]; simp
  have hab_b : |a ⊓ b| ≤ |b| := by rw [abs_of_nonneg (le_inf ha hb), abs_of_nonneg hb]; simp
  refine le_antisymm (le_inf (principal_mono_of_abs_le hab_a) (principal_mono_of_abs_le hab_b)) ?_
  rw [← compl_compl (principal (a ⊓ b)), le_compl_iff_inf_eq_bot]
  refine eq_bot_iff.mpr fun z ⟨⟨hza, hzb⟩, hzc⟩ ↦ mem_bot.mpr ?_
  have hinf0 : (|z| ⊓ a) ⊓ b = 0 := by
    rw [inf_assoc, ← abs_of_nonneg (le_inf ha hb)]
    exact hzc (a ⊓ b) (mem_principal_self _)
  have hmem_bc : |z| ⊓ a ∈ (principal b)ᶜ := principal_le_iff.mp <|
    principal_le_compl_principal_iff.mpr
      ((VectorLattice.disjoint_iff_of_nonneg (le_inf (abs_nonneg z) ha) hb).mpr hinf0)
  have hmem_b : |z| ⊓ a ∈ principal b :=
    (principal b).isBand.isOrderIdeal.mem_of_nonneg_of_le (le_inf (abs_nonneg z) ha) inf_le_left
      ((principal b).isBand.isOrderIdeal.abs_mem hzb)
  have hza0 : |z| ⊓ a = 0 :=
    mem_bot.mp ((inf_compl_eq_bot : principal b ⊓ (principal b)ᶜ = ⊥) ▸ ⟨hmem_b, hmem_bc⟩)
  have hmem_ac : z ∈ (principal a)ᶜ := principal_le_iff.mp <|
    principal_le_compl_principal_iff.mpr (by rwa [VectorLattice.disjoint_iff, abs_of_nonneg ha])
  exact mem_bot.mp ((inf_compl_eq_bot : principal a ⊓ (principal a)ᶜ = ⊥) ▸ ⟨hza, hmem_ac⟩)
end Archimedean
end Ordered
end Band

end Papers.arxiv_2306_06248
