module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton A. Klyachko, Mikhail A. Mikheenko,
   Vitaly A. Roman'kov, "Equations over solvable groups", arXiv:2303.13240,
   https://arxiv.org/abs/2303.13240v3, DOI: https://doi.org/10.1016/j.jalgebra.2023.10.004.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Equations.Nonsingular
public import PaperLib.GroupTheory.GroupExtension.KaloujnineKrasner
public import PaperLib.GroupTheory.Solvable.DerivedLength
public import PaperLib.GroupTheory.Subgroup.Variety.Quasivariety
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2303_13240.QuasivarietyHowie
public import Papers.arxiv_2303_13240.SemidirectNonsingular

/-!
# Main Theorem and Solvable Subnormal-Series Corollaries

This module formalizes the Main Theorem (in both its finite-system simplified form and its full
Howie-quasivariety form) and the two solvable subnormal-series corollaries from Section 0
(`lines 258–288`) and Section 3 (`lines 733–795`) of Klyachko–Mikheenko–Roman'kov,
*Equations over solvable groups* (`arXiv:2303.13240`), under standard Lean axioms:

1. **Main Theorem (simplified form)**:
   If $\mathcal{K}$ is a Howie quasivariety, $G$ is an extension of a normal subgroup
   $B \in \mathcal{K}$ by a torsion-free abelian group $A = G / B$, and $\{w_i = 1 \mid i \in I\}$
   is a finite nonsingular system of equations over $G$, then the system is solvable in an
   overgroup $\widetilde{G} \supseteq G$ that is again an extension of a group in $\mathcal{K}$ by
   a torsion-free abelian group. The proof passes to the induced system over $A$, solves it in a
   torsion-free abelian overgroup $\widetilde{A}$, embeds $G$ into the regular wreath product
   $B \wr_r \widetilde{A} \simeq^* (\widetilde{A} \to B) \rtimes \widetilde{A}$ via the
   Kaloujnine–Krasner theorem, performs the variable shift $x \mapsto \widetilde{a}_x x$ to
   trivialize the quotient solution, and invokes the split-extension construction.
2. **Main Theorem (full form)**:
   For any Howie quasivariety $\mathcal{K}$, the extension class
   `ClassExtension K (fun A ↦ IsMulCommutative A ∧ IsMulTorsionFree A)` is again a Howie
   quasivariety, obtained by combining Mal'cev's product theorem for quasivarieties with the
   finite-system reduction and the simplified Main Theorem.
3. **Solvable subnormal-series corollaries**:
   Iterating the Main Theorem from the Howie quasivariety of abelian groups (respectively, of
   trivial groups) shows that for every $n \in \mathbb{N}$, the class of groups admitting a
   subnormal series
   $G = G_0 \trianglerighteq G_1 \trianglerighteq \dots \trianglerighteq G_{n+1} = 1$
   with abelian quotients that are all torsion-free except possibly $G_n / G_{n+1}$ (respectively,
   a subnormal series $G = G_0 \trianglerighteq \dots \trianglerighteq G_n = 1$ with all quotients
   torsion-free abelian) is a Howie quasivariety, and every group in such a class is solvable of
   derived length at most the series length.

## Main declarations

- `Papers.arxiv_2303_13240.mainTheorem_simplified`: Main Theorem (simplified finite-system form).
- `Papers.arxiv_2303_13240.isHowieQuasivariety_classExtension_torsionFreeAbelian`:
  Main Theorem (full Howie-quasivariety form).
- `Papers.arxiv_2303_13240.classExtensionTower`,
  `Papers.arxiv_2303_13240.isHowieQuasivariety_classExtensionTower_torsionFreeAbelian`:
  iterated extension tower and inductive preservation of the Howie-quasivariety property.
- `Papers.arxiv_2303_13240.HasAbelianSubnormalSeries`,
  `Papers.arxiv_2303_13240.HasTorsionFreeAbelianSubnormalSeries`:
  subnormal-series predicates with definitional, equivalence, and tower characterizations.
- `Papers.arxiv_2303_13240.isHowieQuasivariety_hasAbelianSubnormalSeries`,
  `Papers.arxiv_2303_13240.isHowieQuasivariety_hasTorsionFreeAbelianSubnormalSeries`,
  `Papers.arxiv_2303_13240.isSolvableInClass_hasAbelianSubnormalSeries`,
  `Papers.arxiv_2303_13240.isSolvableInClass_hasTorsionFreeAbelianSubnormalSeries`:
  Howie-quasivariety and solvability corollaries for both subnormal-series classes.
- `Papers.arxiv_2303_13240.derivedLength_le_of_hasAbelianSubnormalSeries`,
  `Papers.arxiv_2303_13240.derivedLength_le_of_hasTorsionFreeAbelianSubnormalSeries`:
  solvability and derived-length bounds for groups with abelian subnormal series.
- `Papers.arxiv_2303_13240.isMulTorsionFree_of_hasTorsionFreeAbelianSubnormalSeries`:
  every group admitting a torsion-free abelian subnormal series is torsion-free.
- `Papers.arxiv_2303_13240.hasAbelianSubnormalSeries_two_not_torsionFree_witness`:
  unconditional non-vacuity and separation witness on `Multiplicative (ZMod 3) ⋊ Multiplicative ℤ`.

## Source correspondence

- `RAZR-U-E.TEX`:
  - Main Theorem (simplified form, Section 2/3, `lines 733–795`):
    `Papers.arxiv_2303_13240.mainTheorem_simplified`.
  - Main Theorem (full form, Section 0, `lines 258–260`):
    `Papers.arxiv_2303_13240.isHowieQuasivariety_classExtension_torsionFreeAbelian`.
  - Subnormal-series corollaries (Section 0, `lines 263–288`):
    `Papers.arxiv_2303_13240.classExtensionTower`,
    `Papers.arxiv_2303_13240.HasAbelianSubnormalSeries`,
    `Papers.arxiv_2303_13240.HasTorsionFreeAbelianSubnormalSeries`,
    `Papers.arxiv_2303_13240.isHowieQuasivariety_hasAbelianSubnormalSeries`,
    `Papers.arxiv_2303_13240.isHowieQuasivariety_hasTorsionFreeAbelianSubnormalSeries`,
    `Papers.arxiv_2303_13240.isSolvableInClass_hasAbelianSubnormalSeries`,
    `Papers.arxiv_2303_13240.isSolvableInClass_hasTorsionFreeAbelianSubnormalSeries`,
    `Papers.arxiv_2303_13240.derivedLength_le_of_hasAbelianSubnormalSeries`,
    `Papers.arxiv_2303_13240.derivedLength_le_of_hasTorsionFreeAbelianSubnormalSeries`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_13240

open PaperLib PaperLib.Group Group TauCeti.GroupAlgGeom

universe u

section MainTheorem

private lemma eval_map_left_main {G H M X : Type*} [Group G] [Group H] [Group M]
    (φ : G →* H) (ι : H →* M) (v : X → M) (w : GX G X) :
    eval ι v (Monoid.Coprod.map φ (MonoidHom.id (FreeGroup X)) w) =
      eval (ι.comp φ) v w := by
  have hhom :
      (eval ι v).comp (Monoid.Coprod.map φ (MonoidHom.id (FreeGroup X))) =
        eval (ι.comp φ) v :=
    Monoid.Coprod.hom_ext (MonoidHom.ext fun _ ↦ by simp)
      (FreeGroup.ext_hom _ _ fun _ ↦ by simp)
  exact DFunLike.congr_fun hhom w

/-- **Main Theorem (simplified form, generalized to arbitrary index sets)**: if `K` is a Howie
quasivariety, `G` is an extension of a normal subgroup `B ∈ K` by a torsion-free abelian quotient
`G ⧸ B`, and `w : I → G[X]` is a nonsingular system of equations over `G`, then `w` is solvable in
an overgroup belonging to `ClassExtension K (fun H ↦ IsMulCommutative H ∧ IsMulTorsionFree H)`. -/
theorem mainTheorem_simplified {K : ∀ (H : Type u) [Group H], Prop}
    (hK : IsHowieQuasivariety K) {G X I : Type u} [Group G]
    (hG : ClassExtension K (fun H ↦ IsMulCommutative H ∧ IsMulTorsionFree H) G)
    {w : I → GX G X} (hw : IsNonsingular w) :
    IsSolvableInClass
      (ClassExtension K (fun H ↦ IsMulCommutative H ∧ IsMulTorsionFree H)) w := by
  -- Step 1: Decompose `G` as an extension `1 → B → G → A → 1` and push `w` to `A = G ⧸ B`.
  obtain ⟨B, hB_norm, hKB, hcommA, htfA⟩ := classExtension_iff.mp hG
  have : B.Normal := hB_norm
  let A : Type u := G ⧸ B
  let instGA : Group A := inferInstance
  let instCGA : CommGroup A :=
    { instGA with mul_comm := hcommA.is_comm.comm }
  let w_A : I → GX A X := fun i ↦
    Monoid.Coprod.map (QuotientGroup.mk' B) (MonoidHom.id (FreeGroup X)) (w i)
  have hw_A : IsNonsingular w_A := hw.map_left (QuotientGroup.mk' B)
  -- Step 2: Solve `w_A` in a torsion-free abelian overgroup `A_tilde`.
  obtain ⟨A_tilde, instCA_tilde, htfA_tilde, ι_A, sol_A, hι_A_inj, hsol_A⟩ :=
    exists_commGroup_isMulTorsionFree_solution (A := A) hw_A
  -- Step 3: Embed `G` into `B ≀ᵣ (G ⧸ B) ↪ B ≀ᵣ A_tilde ≃* (A_tilde → B) ⋊ A_tilde`.
  let φ : A_tilde →* MulAut (A_tilde → B) :=
    RegularWreathProduct.leftShiftAction (↥B) A_tilde
  let S : Type u := (A_tilde → B) ⋊[φ] A_tilde
  let emb₁ : G →* (↥B ≀ᵣ (G ⧸ B)) :=
    RegularWreathProduct.kaloujnineKrasnerSubgroupHom B
  let emb₂ : (↥B ≀ᵣ (G ⧸ B)) →* (↥B ≀ᵣ A_tilde) :=
    RegularWreathProduct.mapRightOfInjective (↥B) hι_A_inj
  let emb₃ : (↥B ≀ᵣ A_tilde) →* S :=
    (RegularWreathProduct.mulEquivSemidirectProduct (↥B) A_tilde).toMonoidHom
  let emb : G →* S := emb₃.comp (emb₂.comp emb₁)
  have hemb_inj : Function.Injective emb :=
    (RegularWreathProduct.mulEquivSemidirectProduct (↥B) A_tilde).injective.comp
      ((RegularWreathProduct.mapRightOfInjective_injective (↥B) hι_A_inj).comp
        (RegularWreathProduct.kaloujnineKrasnerSubgroupHom_injective B))
  have hright_emb : SemidirectProduct.rightHom.comp emb = ι_A.comp (QuotientGroup.mk' B) := by
    calc
      SemidirectProduct.rightHom.comp (emb₃.comp (emb₂.comp emb₁))
          = (SemidirectProduct.rightHom.comp emb₃).comp (emb₂.comp emb₁) :=
            (MonoidHom.comp_assoc _ _ _).symm
      _ = RegularWreathProduct.rightHom.comp (emb₂.comp emb₁) := by
          ext x
          simp [emb₃]
      _ = (RegularWreathProduct.rightHom.comp emb₂).comp emb₁ :=
          (MonoidHom.comp_assoc _ _ _).symm
      _ = (ι_A.comp RegularWreathProduct.rightHom).comp emb₁ := by
          rw [RegularWreathProduct.rightHom_comp_mapRightOfInjective]
      _ = ι_A.comp (RegularWreathProduct.rightHom.comp emb₁) :=
          MonoidHom.comp_assoc _ _ _
      _ = ι_A.comp (QuotientGroup.mk' B) := by
          rw [RegularWreathProduct.rightHom_comp_kaloujnineKrasnerSubgroupHom]
  have hKB_pow : K (A_tilde → B) :=
    (isHowieQuasivariety_iff.mp hK).1.pi (fun _ : A_tilde ↦ hKB)
  -- Step 4: Push `w` to `S` and apply the variable shift `x ↦ sol_A x * x`.
  let w_S : I → GX S X := fun i ↦
    Monoid.Coprod.map emb (MonoidHom.id (FreeGroup X)) (w i)
  have hw_S : IsNonsingular w_S := hw.map_left emb
  let c : X → S := fun x ↦ SemidirectProduct.inr (sol_A x)
  let changeVars : GX S X →* GX S X :=
    eval (Monoid.Coprod.inl : S →* GX S X)
      (fun x ↦ Monoid.Coprod.inl (c x) * Monoid.Coprod.inr (FreeGroup.of x))
  let w_shift : I → GX S X := fun i ↦ changeVars (w_S i)
  have hw_shift : IsNonsingular w_shift := by
    have hrow : (fun i ↦ exponentSumRat (w_shift i)) = (fun i ↦ exponentSumRat (w_S i)) := by
      funext i
      exact exponentSumRat_eval_changeVars c (w_S i)
    change LinearIndependent ℚ (fun i ↦ exponentSumRat (w_shift i))
    rw [hrow]
    exact hw_S
  have hshift_triv : ∀ i, Monoid.Coprod.lift SemidirectProduct.rightHom 1 (w_shift i) = 1 := by
    let ψ : GX S X →* A_tilde := Monoid.Coprod.lift SemidirectProduct.rightHom 1
    have hcomp :
        ψ.comp (changeVars.comp (Monoid.Coprod.map emb (MonoidHom.id (FreeGroup X)))) =
          (eval ι_A sol_A).comp
            (Monoid.Coprod.map (QuotientGroup.mk' B) (MonoidHom.id (FreeGroup X))) := by
      refine Monoid.Coprod.hom_ext (MonoidHom.ext fun g ↦ ?_)
        (FreeGroup.ext_hom _ _ fun x ↦ ?_)
      · simp only [MonoidHom.comp_apply, Monoid.Coprod.map_apply_inl, changeVars, eval_inl,
          ψ, Monoid.Coprod.lift_apply_inl, eval_inl]
        exact DFunLike.congr_fun hright_emb g
      · simp [ψ, changeVars, c]
        rfl
    intro i
    have hi := DFunLike.congr_fun hcomp (w i)
    exact hi.trans (hsol_A i)
  -- Step 5: Solve the shifted system via the split-extension theorem and shift variables back.
  obtain ⟨G_tilde, instG_tilde, ι_S, v_shift, hclass, hι_S_inj, hsol_shift⟩ :=
    isSolvableInClass_iff.mp
      (exists_semidirect_solution_of_trivial_quotient hK hKB_pow φ hw_shift hshift_triv)
  let v_S : X → G_tilde := fun x ↦ ι_S (c x) * v_shift x
  have hback : (eval ι_S v_shift).comp changeVars = eval ι_S v_S := by
    refine Monoid.Coprod.hom_ext (MonoidHom.ext fun s ↦ ?_)
      (FreeGroup.ext_hom _ _ fun x ↦ ?_)
    · simp [changeVars]
    · simp [changeVars, v_S]
  rw [isSolvableInClass_iff]
  refine ⟨G_tilde, instG_tilde, ι_S.comp emb, v_S, hclass, hι_S_inj.comp hemb_inj, fun i ↦ ?_⟩
  rw [← eval_map_left_main]
  have hi := DFunLike.congr_fun hback (w_S i)
  exact hi.symm.trans (hsol_shift i)

/-- **Main Theorem (full form)**: if `K` is a Howie quasivariety of groups in universe `u`, then
the extension class `ClassExtension K (fun A ↦ IsMulCommutative A ∧ IsMulTorsionFree A)` of groups
from `K` by torsion-free abelian groups is again a Howie quasivariety. -/
theorem isHowieQuasivariety_classExtension_torsionFreeAbelian
    {K : ∀ (G : Type u) [Group G], Prop} (hK : IsHowieQuasivariety K) :
    IsHowieQuasivariety
      (ClassExtension K (fun A ↦ IsMulCommutative A ∧ IsMulTorsionFree A)) := by
  obtain ⟨hKqvar, _⟩ := isHowieQuasivariety_iff.mp hK
  have hqvar :
      Group.IsQuasivariety
        (ClassExtension K (fun A ↦ IsMulCommutative A ∧ IsMulTorsionFree A)) :=
    Group.isQuasivariety_classExtension hKqvar
      (isHowieQuasivariety_iff.mp isHowieQuasivariety_torsionFreeAbelian.{u}).1
  refine isHowieQuasivariety_iff.mpr ⟨hqvar, ?_⟩
  exact (isHowieClass_iff_forall_finite hqvar).mpr
    fun _ _ hG _ _ _ _ hw ↦ mainTheorem_simplified hK hG hw

end MainTheorem

section SubnormalSeriesCorollaries

/-- The `n`-step iterated extension tower `classExtensionTower K₀ Q n`, starting from `K₀` at
`n = 0` and taking `ClassExtension (classExtensionTower K₀ Q n) Q` at `n + 1`. -/
def classExtensionTower (K₀ Q : ∀ (G : Type u) [Group G], Prop) :
    ℕ → ∀ (G : Type u) [Group G], Prop
  | 0 => K₀
  | n + 1 => ClassExtension (classExtensionTower K₀ Q n) Q

/-- Base case `n = 0` of `classExtensionTower`. -/
@[simp, grind =]
theorem classExtensionTower_zero (K₀ Q : ∀ (G : Type u) [Group G], Prop) :
    classExtensionTower K₀ Q 0 = K₀ := by
  rfl

/-- Inductive step `n + 1` of `classExtensionTower`. -/
@[simp, grind =]
theorem classExtensionTower_succ (K₀ Q : ∀ (G : Type u) [Group G], Prop) (n : ℕ) :
    classExtensionTower K₀ Q (n + 1) = ClassExtension (classExtensionTower K₀ Q n) Q := by
  rfl

/-- By induction on `n`, iterating extensions by torsion-free abelian groups starting from any
Howie quasivariety `K₀` yields a Howie quasivariety at every level `n : ℕ`. -/
theorem isHowieQuasivariety_classExtensionTower_torsionFreeAbelian
    {K₀ : ∀ (G : Type u) [Group G], Prop} (hK₀ : IsHowieQuasivariety K₀) (n : ℕ) :
    IsHowieQuasivariety
      (classExtensionTower K₀ (fun A ↦ IsMulCommutative A ∧ IsMulTorsionFree A) n) := by
  induction n with
  | zero => exact hK₀
  | succ n ih => exact isHowieQuasivariety_classExtension_torsionFreeAbelian ih

/-- A group `G` admits a length-`n` abelian subnormal series
`G = G_0 ⊵ G_1 ⊵ ... ⊵ G_n = ⊥` whose successive quotients `G_i / G_{i+1}` are all abelian and
all torsion-free except possibly the last one (`i = n - 1`). -/
def HasAbelianSubnormalSeries (n : ℕ) (G : Type u) [Group G] : Prop :=
  ∃ (H : Fin (n + 1) → Subgroup G)
    (_ : ∀ i : Fin n, ((H i.succ).subgroupOf (H i.castSucc)).Normal),
    H 0 = ⊤ ∧
    H (Fin.last n) = ⊥ ∧
    (∀ i : Fin n, H i.succ ≤ H i.castSucc) ∧
    (∀ i : Fin n,
      IsMulCommutative (H i.castSucc ⧸ (H i.succ).subgroupOf (H i.castSucc))) ∧
    (∀ i : Fin n, i.val + 1 < n →
      IsMulTorsionFree (H i.castSucc ⧸ (H i.succ).subgroupOf (H i.castSucc)))

/-- Definitional unfolding of `HasAbelianSubnormalSeries`. -/
theorem hasAbelianSubnormalSeries_def (n : ℕ) (G : Type u) [Group G] :
    HasAbelianSubnormalSeries n G =
      ∃ (H : Fin (n + 1) → Subgroup G)
        (_ : ∀ i : Fin n, ((H i.succ).subgroupOf (H i.castSucc)).Normal),
        H 0 = ⊤ ∧
        H (Fin.last n) = ⊥ ∧
        (∀ i : Fin n, H i.succ ≤ H i.castSucc) ∧
        (∀ i : Fin n,
          IsMulCommutative (H i.castSucc ⧸ (H i.succ).subgroupOf (H i.castSucc))) ∧
        (∀ i : Fin n, i.val + 1 < n →
          IsMulTorsionFree (H i.castSucc ⧸ (H i.succ).subgroupOf (H i.castSucc))) := by
  rfl

/-- Equivalence characterization of `HasAbelianSubnormalSeries`. -/
@[simp, grind =]
theorem hasAbelianSubnormalSeries_iff {n : ℕ} {G : Type u} [Group G] :
    HasAbelianSubnormalSeries n G ↔
      ∃ (H : Fin (n + 1) → Subgroup G)
        (_ : ∀ i : Fin n, ((H i.succ).subgroupOf (H i.castSucc)).Normal),
        H 0 = ⊤ ∧
        H (Fin.last n) = ⊥ ∧
        (∀ i : Fin n, H i.succ ≤ H i.castSucc) ∧
        (∀ i : Fin n,
          IsMulCommutative (H i.castSucc ⧸ (H i.succ).subgroupOf (H i.castSucc))) ∧
        (∀ i : Fin n, i.val + 1 < n →
          IsMulTorsionFree (H i.castSucc ⧸ (H i.succ).subgroupOf (H i.castSucc))) := by
  exact Iff.rfl

/-- A group `G` admits a length-`n` torsion-free abelian subnormal series
`G = G_0 ⊵ G_1 ⊵ ... ⊵ G_n = ⊥` whose successive quotients `G_i / G_{i+1}` are all torsion-free
abelian. -/
def HasTorsionFreeAbelianSubnormalSeries (n : ℕ) (G : Type u) [Group G] : Prop :=
  ∃ (H : Fin (n + 1) → Subgroup G)
    (_ : ∀ i : Fin n, ((H i.succ).subgroupOf (H i.castSucc)).Normal),
    H 0 = ⊤ ∧
    H (Fin.last n) = ⊥ ∧
    (∀ i : Fin n, H i.succ ≤ H i.castSucc) ∧
    (∀ i : Fin n,
      IsMulCommutative (H i.castSucc ⧸ (H i.succ).subgroupOf (H i.castSucc)) ∧
      IsMulTorsionFree (H i.castSucc ⧸ (H i.succ).subgroupOf (H i.castSucc)))

/-- Definitional unfolding of `HasTorsionFreeAbelianSubnormalSeries`. -/
theorem hasTorsionFreeAbelianSubnormalSeries_def (n : ℕ) (G : Type u) [Group G] :
    HasTorsionFreeAbelianSubnormalSeries n G =
      ∃ (H : Fin (n + 1) → Subgroup G)
        (_ : ∀ i : Fin n, ((H i.succ).subgroupOf (H i.castSucc)).Normal),
        H 0 = ⊤ ∧
        H (Fin.last n) = ⊥ ∧
        (∀ i : Fin n, H i.succ ≤ H i.castSucc) ∧
        (∀ i : Fin n,
          IsMulCommutative (H i.castSucc ⧸ (H i.succ).subgroupOf (H i.castSucc)) ∧
          IsMulTorsionFree (H i.castSucc ⧸ (H i.succ).subgroupOf (H i.castSucc))) := by
  rfl

/-- Equivalence characterization of `HasTorsionFreeAbelianSubnormalSeries`. -/
@[simp, grind =]
theorem hasTorsionFreeAbelianSubnormalSeries_iff {n : ℕ} {G : Type u} [Group G] :
    HasTorsionFreeAbelianSubnormalSeries n G ↔
      ∃ (H : Fin (n + 1) → Subgroup G)
        (_ : ∀ i : Fin n, ((H i.succ).subgroupOf (H i.castSucc)).Normal),
        H 0 = ⊤ ∧
        H (Fin.last n) = ⊥ ∧
        (∀ i : Fin n, H i.succ ≤ H i.castSucc) ∧
        (∀ i : Fin n,
          IsMulCommutative (H i.castSucc ⧸ (H i.succ).subgroupOf (H i.castSucc)) ∧
          IsMulTorsionFree (H i.castSucc ⧸ (H i.succ).subgroupOf (H i.castSucc))) := by
  exact Iff.rfl

/-- Every torsion-free abelian subnormal series is in particular an abelian subnormal series. -/
theorem HasTorsionFreeAbelianSubnormalSeries.toHasAbelianSubnormalSeries {n : ℕ} {G : Type u}
    [Group G] (h : HasTorsionFreeAbelianSubnormalSeries n G) : HasAbelianSubnormalSeries n G := by
  obtain ⟨H, hnorm, h0, hlast, hanti, hq⟩ := h
  have : ∀ i : Fin n, ((H i.succ).subgroupOf (H i.castSucc)).Normal := hnorm
  exact ⟨H, hnorm, h0, hlast, hanti, fun i ↦ (hq i).1, fun i _ ↦ (hq i).2⟩

private def HasSeriesInClass (K₀ Q : ∀ (H : Type u) [Group H], Prop)
    (n : ℕ) (G : Type u) [Group G] : Prop :=
  ∃ (H : Fin (n + 1) → Subgroup G)
    (_ : ∀ i : Fin n, ((H i.succ).subgroupOf (H i.castSucc)).Normal),
    H 0 = ⊤ ∧
    K₀ (H (Fin.last n)) ∧
    (∀ i : Fin n, H i.succ ≤ H i.castSucc) ∧
    (∀ i : Fin n, Q (H i.castSucc ⧸ (H i.succ).subgroupOf (H i.castSucc)))

private noncomputable def subgroupMapQuotientEquiv {G : Type*} [Group G]
    (N : Subgroup G) (A B : Subgroup N)
    [hnorm : (A.subgroupOf B).Normal]
    [((A.map N.subtype).subgroupOf (B.map N.subtype)).Normal] :
    (B ⧸ A.subgroupOf B) ≃*
      ((B.map N.subtype) ⧸ (A.map N.subtype).subgroupOf (B.map N.subtype)) := by
  let e : B ≃* B.map N.subtype :=
    B.equivMapOfInjective N.subtype N.subtype_injective
  have hmap :
      (A.subgroupOf B).map e.toMonoidHom =
        (A.map N.subtype).subgroupOf (B.map N.subtype) := by
    ext ⟨y, hyB⟩
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, Subgroup.mem_subgroupOf]
    constructor
    · rintro ⟨⟨b, hbB⟩, hbA, heq⟩
      exact ⟨b, hbA, congrArg Subtype.val heq⟩
    · rintro ⟨a, haA, rfl⟩
      obtain ⟨b, hbB, hba⟩ := hyB
      have hab : a = b := Subtype.ext hba.symm
      exact ⟨⟨a, hab ▸ hbB⟩, haA, rfl⟩
  exact QuotientGroup.congr
    (A.subgroupOf B) ((A.map N.subtype).subgroupOf (B.map N.subtype)) e hmap

private def quotientBotEquiv (K : Type*) [Group K] : (K ⧸ (⊥ : Subgroup K)) ≃* K :=
  QuotientGroup.quotientBot

private lemma isMulTorsionFree_of_mulEquiv {A B : Type*} [Group A] [Group B]
    (e : A ≃* B) (hB : IsMulTorsionFree B) : IsMulTorsionFree A :=
  ⟨fun _ hm _ _ hcomm hab ↦
    e.injective (hB.1 hm (hcomm.map e) (by rw [← map_pow, ← map_pow, hab]))⟩

private lemma hasSeriesInClass_iff_classExtensionTower
    {K₀ Q : ∀ (H : Type u) [Group H], Prop}
    (hK₀ : Group.IsIsoClosed K₀) (hQ : Group.IsIsoClosed Q)
    (n : ℕ) (G : Type u) [Group G] :
    HasSeriesInClass K₀ Q n G ↔ classExtensionTower K₀ Q n G := by
  induction n generalizing G with
  | zero =>
    constructor
    · rintro ⟨H, _, h0, hlast, -, -⟩
      have htop : H (Fin.last 0) = ⊤ := h0
      have hKG : K₀ (⊤ : Subgroup G) := htop ▸ hlast
      exact isIsoClosed_iff.mp hK₀ Subgroup.topEquiv hKG
    · intro hG
      refine ⟨fun _ ↦ ⊤, fun i ↦ Fin.elim0 i, rfl,
        isIsoClosed_iff.mp hK₀ Subgroup.topEquiv.symm hG,
        fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | succ n ih =>
    constructor
    · rintro ⟨H, hnorm, h0, hlast, hanti, hq⟩
      have : ∀ i : Fin (n + 1), ((H i.succ).subgroupOf (H i.castSucc)).Normal := hnorm
      let N : Subgroup G := H (Fin.succ 0)
      have h0c : H (0 : Fin (n + 1)).castSucc = ⊤ := h0
      let eTopH : H (0 : Fin (n + 1)).castSucc ≃* G :=
        (MulEquiv.subgroupCongr h0c).trans Subgroup.topEquiv
      have hmap0 :
          ((H (0 : Fin (n + 1)).succ).subgroupOf (H (0 : Fin (n + 1)).castSucc)).map
              eTopH.toMonoidHom = N := by
        ext x
        simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, Subgroup.mem_subgroupOf]
        constructor
        · rintro ⟨a, ha, rfl⟩
          exact ha
        · intro hx
          exact ⟨⟨x, h0c.symm ▸ trivial⟩, hx, rfl⟩
      have hN_norm : N.Normal := by
        rw [← hmap0]
        exact (hnorm 0).map eTopH.toMonoidHom eTopH.surjective
      let eQuot0 :
          (H (0 : Fin (n + 1)).castSucc ⧸
            (H (0 : Fin (n + 1)).succ).subgroupOf (H (0 : Fin (n + 1)).castSucc)) ≃*
          (G ⧸ N) :=
        QuotientGroup.congr
          ((H (0 : Fin (n + 1)).succ).subgroupOf (H (0 : Fin (n + 1)).castSucc)) N eTopH hmap0
      have hQN : Q (G ⧸ N) := isIsoClosed_iff.mp hQ eQuot0 (hq 0)
      have hle_N : ∀ k : Fin (n + 1), H k.succ ≤ N := by
        intro k
        induction k using Fin.induction with
        | zero => exact le_rfl
        | succ k ihk => exact (hanti k.succ).trans ihk
      let H' : Fin (n + 1) → Subgroup N := fun k ↦ (H k.succ).subgroupOf N
      have hH'_last : H' (Fin.last n) ≃* H (Fin.last (n + 1)) :=
        Subgroup.subgroupOfEquivOfLe (hle_N (Fin.last n))
      have hmap_k : ∀ k : Fin n,
          ((H' k.succ).subgroupOf (H' k.castSucc)).map
              (Subgroup.subgroupOfEquivOfLe (hle_N k.castSucc)).toMonoidHom =
            (H k.succ.succ).subgroupOf (H k.succ.castSucc) := by
        intro k
        ext ⟨y, hy⟩
        simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, Subgroup.mem_subgroupOf]
        constructor
        · rintro ⟨⟨⟨b, hbN⟩, hbK⟩, hbS, heq⟩
          have hby : b = y := congrArg Subtype.val heq
          exact hby ▸ hbS
        · intro hyS
          exact ⟨⟨⟨y, hle_N k.castSucc hy⟩, hy⟩, hyS, rfl⟩
      have hnorm' : ∀ k : Fin n, ((H' k.succ).subgroupOf (H' k.castSucc)).Normal := by
        intro k
        let eK := Subgroup.subgroupOfEquivOfLe (hle_N k.castSucc)
        have h1 : ((H' k.succ).subgroupOf (H' k.castSucc)).map eK.toMonoidHom =
            (H k.succ.succ).subgroupOf (H k.succ.castSucc) := hmap_k k
        have h3 : ((H k.succ.succ).subgroupOf (H k.succ.castSucc)).map eK.symm.toMonoidHom =
            (H' k.succ).subgroupOf (H' k.castSucc) := by
          rw [← h1, Subgroup.map_map]
          ext x
          simp only [Subgroup.mem_map, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
          exact ⟨fun ⟨y, hy, hyx⟩ ↦ (eK.symm_apply_apply y ▸ hyx) ▸ hy,
            fun hx ↦ ⟨x, hx, eK.symm_apply_apply x⟩⟩
        rw [← h3]
        exact (hnorm k.succ).map eK.symm.toMonoidHom eK.symm.surjective
      have hseriesN : HasSeriesInClass K₀ Q n N := by
        refine ⟨H', hnorm', Subgroup.subgroupOf_self N,
          isIsoClosed_iff.mp hK₀ hH'_last.symm hlast,
          fun k x hx ↦ hanti k.succ hx, fun k ↦ ?_⟩
        let eK : (H' k.castSucc ⧸ (H' k.succ).subgroupOf (H' k.castSucc)) ≃*
            (H k.succ.castSucc ⧸ (H k.succ.succ).subgroupOf (H k.succ.castSucc)) :=
          QuotientGroup.congr ((H' k.succ).subgroupOf (H' k.castSucc))
            ((H k.succ.succ).subgroupOf (H k.succ.castSucc))
            (Subgroup.subgroupOfEquivOfLe (hle_N k.castSucc)) (hmap_k k)
        exact isIsoClosed_iff.mp hQ eK.symm (hq k.succ)
      rw [classExtensionTower_succ, classExtension_iff]
      exact ⟨N, hN_norm, (ih N).mp hseriesN, hQN⟩
    · intro hG
      rw [classExtensionTower_succ, classExtension_iff] at hG
      obtain ⟨N, hN_norm, hN, hQN⟩ := hG
      have : N.Normal := hN_norm
      obtain ⟨H', hnorm', h0', hlast', hanti', hq'⟩ := (ih N).mpr hN
      have : ∀ k : Fin n, ((H' k.succ).subgroupOf (H' k.castSucc)).Normal := hnorm'
      let H : Fin (n + 2) → Subgroup G :=
        Fin.cases ⊤ fun k ↦ (H' k).map N.subtype
      have hH0 : H 0 = ⊤ := rfl
      have hHlast : H (Fin.last (n + 1)) = (H' (Fin.last n)).map N.subtype := by
        dsimp only [H]
        rw [← Fin.succ_last, Fin.cases_succ]
      have hH1 : H (Fin.succ 0) = N := by
        change (H' 0).map N.subtype = N
        rw [h0', Subgroup.map_top, Subgroup.range_subtype]
      have h0c : H (0 : Fin (n + 1)).castSucc = ⊤ := rfl
      let eTopH : H (0 : Fin (n + 1)).castSucc ≃* G :=
        (MulEquiv.subgroupCongr h0c).trans Subgroup.topEquiv
      have hmap0 :
          ((H (0 : Fin (n + 1)).succ).subgroupOf (H (0 : Fin (n + 1)).castSucc)).map
              eTopH.toMonoidHom = N := by
        ext x
        simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, Subgroup.mem_subgroupOf, hH1]
        constructor
        · rintro ⟨a, ha, rfl⟩
          exact ha
        · intro hx
          exact ⟨⟨x, trivial⟩, hx, rfl⟩
      have hnormH : ∀ i : Fin (n + 1), ((H i.succ).subgroupOf (H i.castSucc)).Normal := by
        intro i
        refine Fin.induction ?_ (fun k _ ↦ ?_) i
        · have hrev :
              N.map eTopH.symm.toMonoidHom =
                (H (0 : Fin (n + 1)).succ).subgroupOf (H (0 : Fin (n + 1)).castSucc) := by
            rw [← hmap0, Subgroup.map_map]
            ext x
            simp only [Subgroup.mem_map, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
            exact ⟨fun ⟨y, hy, hyx⟩ ↦ (eTopH.symm_apply_apply y ▸ hyx) ▸ hy,
              fun hx ↦ ⟨x, hx, eTopH.symm_apply_apply x⟩⟩
          rw [← hrev]
          exact hN_norm.map eTopH.symm.toMonoidHom eTopH.symm.surjective
        · let e := (H' k.castSucc).equivMapOfInjective N.subtype N.subtype_injective
          have hmap :
              ((H' k.succ).subgroupOf (H' k.castSucc)).map e.toMonoidHom =
                ((H' k.succ).map N.subtype).subgroupOf ((H' k.castSucc).map N.subtype) := by
            ext ⟨y, hy⟩
            simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, Subgroup.mem_subgroupOf]
            constructor
            · rintro ⟨⟨b, hb⟩, hb', heq⟩
              exact ⟨b, hb', congrArg Subtype.val heq⟩
            · rintro ⟨a, ha, rfl⟩
              obtain ⟨b, hb, hba⟩ := hy
              have hab : a = b := Subtype.ext hba.symm
              exact ⟨⟨a, hab ▸ hb⟩, ha, rfl⟩
          change (((H' k.succ).map N.subtype).subgroupOf ((H' k.castSucc).map N.subtype)).Normal
          rw [← hmap]
          exact (hnorm' k).map e.toMonoidHom e.surjective
      refine ⟨H, hnormH, hH0, ?_, ?_, ?_⟩
      · rw [hHlast]
        exact isIsoClosed_iff.mp hK₀
          ((H' (Fin.last n)).equivMapOfInjective N.subtype N.subtype_injective) hlast'
      · intro i
        refine Fin.induction ?_ (fun k _ ↦ ?_) i
        · simp [H]
        · exact Subgroup.map_mono (hanti' k)
      · intro i
        refine Fin.induction ?_ (fun k _ ↦ ?_) i
        · let eQuot0 :
              (H (0 : Fin (n + 1)).castSucc ⧸
                (H (0 : Fin (n + 1)).succ).subgroupOf (H (0 : Fin (n + 1)).castSucc)) ≃*
              (G ⧸ N) :=
            QuotientGroup.congr
              ((H (0 : Fin (n + 1)).succ).subgroupOf (H (0 : Fin (n + 1)).castSucc))
              N eTopH hmap0
          exact isIsoClosed_iff.mp hQ eQuot0.symm hQN
        · have : (((H' k.succ).map N.subtype).subgroupOf ((H' k.castSucc).map N.subtype)).Normal :=
            hnormH k.succ
          exact isIsoClosed_iff.mp hQ
            (subgroupMapQuotientEquiv N (H' k.succ) (H' k.castSucc)) (hq' k)

/-- For every `n : ℕ`, `HasAbelianSubnormalSeries (n + 1)` coincides with the `n`-step extension
tower starting from abelian groups and extending by torsion-free abelian groups. -/
theorem hasAbelianSubnormalSeries_succ_iff_classExtensionTower (n : ℕ) (G : Type u) [Group G] :
    HasAbelianSubnormalSeries (n + 1) G ↔
      classExtensionTower (fun H _ ↦ IsMulCommutative H)
        (fun H _ ↦ IsMulCommutative H ∧ IsMulTorsionFree H) n G := by
  have hK₀ : Group.IsIsoClosed.{u} (fun H _ ↦ IsMulCommutative H) :=
    Group.isQuasivariety_isMulCommutative.isIsoClosed
  have hQ : Group.IsIsoClosed.{u} (fun H _ ↦ IsMulCommutative H ∧ IsMulTorsionFree H) :=
    (isHowieQuasivariety_iff.mp isHowieQuasivariety_torsionFreeAbelian.{u}).1.isIsoClosed
  rw [← hasSeriesInClass_iff_classExtensionTower hK₀ hQ n G]
  constructor
  · rintro ⟨H, hnorm, h0, hlast, hanti, hcomm, htf⟩
    have : ∀ i : Fin (n + 1), ((H i.succ).subgroupOf (H i.castSucc)).Normal := hnorm
    let H' : Fin (n + 1) → Subgroup G := fun k ↦ H k.castSucc
    have hlast_bot :
        (H (Fin.last n).succ).subgroupOf (H (Fin.last n).castSucc) = ⊥ := by
      ext x
      have hsucc : (Fin.last n : Fin (n + 1)).succ = Fin.last (n + 1) := rfl
      simp [hsucc, hlast]
    have hcomm_last : IsMulCommutative (H' (Fin.last n)) := by
      have : IsMulCommutative (H (Fin.last n).castSucc ⧸
          (H (Fin.last n).succ).subgroupOf (H (Fin.last n).castSucc)) := hcomm (Fin.last n)
      let eLast : (H (Fin.last n).castSucc ⧸
          (H (Fin.last n).succ).subgroupOf (H (Fin.last n).castSucc)) ≃*
          H' (Fin.last n) :=
        (QuotientGroup.quotientMulEquivOfEq hlast_bot).trans
          (quotientBotEquiv (H' (Fin.last n)))
      exact ⟨⟨fun a b ↦
        eLast.symm.injective (by rw [map_mul, map_mul, mul_comm' (eLast.symm a) (eLast.symm b)])⟩⟩
    refine ⟨H', fun i ↦ hnorm i.castSucc, h0, hcomm_last, fun i ↦ hanti i.castSucc, fun i ↦ ?_⟩
    exact ⟨hcomm i.castSucc, htf i.castSucc (Nat.add_lt_add_right i.isLt 1)⟩
  · rintro ⟨H', hnorm', h0', hcomm_last', hanti', hq'⟩
    have : ∀ k : Fin n, ((H' k.succ).subgroupOf (H' k.castSucc)).Normal := hnorm'
    let H : Fin (n + 2) → Subgroup G := Fin.snoc (α := fun _ ↦ Subgroup G) H' ⊥
    have hH0 : H 0 = ⊤ := by
      change Fin.snoc (α := fun _ ↦ Subgroup G) H' ⊥ (0 : Fin (n + 1)).castSucc = ⊤
      rw [Fin.snoc_castSucc]
      exact h0'
    have hHlast : H (Fin.last (n + 1)) = ⊥ := by
      simp [H]
    have hcast_k : ∀ k : Fin n, H k.castSucc.castSucc = H' k.castSucc := fun k ↦ by
      simp [H]
    have hsucc_k : ∀ k : Fin n, H k.castSucc.succ = H' k.succ := fun k ↦ by
      dsimp only [H]
      exact Fin.snoc_castSucc (α := fun _ ↦ Subgroup G) ⊥ H' k.succ
    have hmap_k : ∀ k : Fin n,
        ((H k.castSucc.succ).subgroupOf (H k.castSucc.castSucc)).map
            (MulEquiv.subgroupCongr (hcast_k k)).toMonoidHom =
          (H' k.succ).subgroupOf (H' k.castSucc) := by
      intro k
      ext ⟨y, hy⟩
      simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, Subgroup.mem_subgroupOf]
      constructor
      · rintro ⟨⟨b, hb⟩, hbS, heq⟩
        have hby : b = y := congrArg Subtype.val heq
        subst hby
        exact (hsucc_k k) ▸ hbS
      · intro hyS
        exact ⟨⟨y, (hcast_k k).symm ▸ hy⟩, (hsucc_k k).symm ▸ hyS, rfl⟩
    have hnormH : ∀ i : Fin (n + 1), ((H i.succ).subgroupOf (H i.castSucc)).Normal := by
      intro i
      refine Fin.reverseInduction ?_ (fun k _ ↦ ?_) i
      · have hbot : (H (Fin.last n).succ).subgroupOf (H (Fin.last n).castSucc) = ⊥ := by
          ext x
          simp [H, Fin.snoc_last]
        rw [hbot]
        exact inferInstance
      · let e := MulEquiv.subgroupCongr (hcast_k k)
        have hrev :
            ((H' k.succ).subgroupOf (H' k.castSucc)).map e.symm.toMonoidHom =
              (H k.castSucc.succ).subgroupOf (H k.castSucc.castSucc) := by
          rw [← hmap_k k, Subgroup.map_map]
          ext x
          simp only [Subgroup.mem_map, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
          exact ⟨fun ⟨y, hy, hyx⟩ ↦ (e.symm_apply_apply y ▸ hyx) ▸ hy,
            fun hx ↦ ⟨x, hx, e.symm_apply_apply x⟩⟩
        rw [← hrev]
        exact (hnorm' k).map e.symm.toMonoidHom e.symm.surjective
    refine ⟨H, hnormH, hH0, hHlast, ?_, ?_, ?_⟩
    · intro i
      refine Fin.reverseInduction ?_ (fun k _ ↦ ?_) i
      · simp [H, Fin.snoc_last]
      · rw [hsucc_k k, hcast_k k]
        exact hanti' k
    · intro i
      refine Fin.reverseInduction ?_ (fun k _ ↦ ?_) i
      · have hbot : (H (Fin.last n).succ).subgroupOf (H (Fin.last n).castSucc) = ⊥ := by
          ext x
          simp [H, Fin.snoc_last]
        have hcast : H (Fin.last n).castSucc = H' (Fin.last n) := by simp [H]
        have : IsMulCommutative (H' (Fin.last n)) := hcomm_last'
        let e : (H (Fin.last n).castSucc ⧸
            (H (Fin.last n).succ).subgroupOf (H (Fin.last n).castSucc)) ≃*
            H' (Fin.last n) :=
          (QuotientGroup.quotientMulEquivOfEq hbot).trans
            ((quotientBotEquiv (H (Fin.last n).castSucc)).trans
              (MulEquiv.subgroupCongr hcast))
        exact ⟨⟨fun a b ↦
          e.injective (by rw [map_mul, map_mul, mul_comm' (e a) (e b)])⟩⟩
      · let eQuot := QuotientGroup.congr
          ((H k.castSucc.succ).subgroupOf (H k.castSucc.castSucc))
          ((H' k.succ).subgroupOf (H' k.castSucc))
          (MulEquiv.subgroupCongr (hcast_k k)) (hmap_k k)
        have : IsMulCommutative (H' k.castSucc ⧸ (H' k.succ).subgroupOf (H' k.castSucc)) :=
          (hq' k).1
        exact ⟨⟨fun a b ↦
          eQuot.injective (by rw [map_mul, map_mul, mul_comm' (eQuot a) (eQuot b)])⟩⟩
    · intro i
      refine Fin.reverseInduction ?_ (fun k _ _ ↦ ?_) i
      · intro hi
        simp at hi
      · let eQuot := QuotientGroup.congr
          ((H k.castSucc.succ).subgroupOf (H k.castSucc.castSucc))
          ((H' k.succ).subgroupOf (H' k.castSucc))
          (MulEquiv.subgroupCongr (hcast_k k)) (hmap_k k)
        exact isMulTorsionFree_of_mulEquiv eQuot (hq' k).2

/-- For every `n : ℕ`, `HasTorsionFreeAbelianSubnormalSeries n` coincides with the `n`-step
extension tower starting from trivial groups and extending by torsion-free abelian groups. -/
theorem hasTorsionFreeAbelianSubnormalSeries_iff_classExtensionTower (n : ℕ) (G : Type u)
    [Group G] :
    HasTorsionFreeAbelianSubnormalSeries n G ↔
      classExtensionTower (fun H _ ↦ Subsingleton H)
        (fun H _ ↦ IsMulCommutative H ∧ IsMulTorsionFree H) n G := by
  have hK₀ : Group.IsIsoClosed.{u} (fun H _ ↦ Subsingleton H) :=
    Group.isQuasivariety_subsingleton.isIsoClosed
  have hQ : Group.IsIsoClosed.{u} (fun H _ ↦ IsMulCommutative H ∧ IsMulTorsionFree H) :=
    (isHowieQuasivariety_iff.mp isHowieQuasivariety_torsionFreeAbelian.{u}).1.isIsoClosed
  rw [← hasSeriesInClass_iff_classExtensionTower hK₀ hQ n G]
  constructor
  · rintro ⟨H, hnorm, h0, hlast, hanti, hq⟩
    have hsub : Subsingleton (H (Fin.last n)) := by
      rw [hlast]
      infer_instance
    exact ⟨H, hnorm, h0, hsub, hanti, hq⟩
  · rintro ⟨H, hnorm, h0, hsub, hanti, hq⟩
    have hlast : H (Fin.last n) = ⊥ :=
      (Subgroup.eq_bot_iff_forall _).mpr fun x hx ↦
        congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : H (Fin.last n)) 1)
    exact ⟨H, hnorm, h0, hlast, hanti, hq⟩

/-- **First solvable subnormal-series corollary**: for each positive integer `n + 1`, the class of
groups admitting a subnormal series `G = G_0 ⊵ G_1 ⊵ ... ⊵ G_{n+1} = ⊥` with abelian quotients
that are all torsion-free except possibly `G_n / G_{n+1}` is a Howie quasivariety. -/
theorem isHowieQuasivariety_hasAbelianSubnormalSeries (n : ℕ) :
    IsHowieQuasivariety.{u} (HasAbelianSubnormalSeries (n + 1)) :=
  (isHowieQuasivariety_congr fun G _ ↦
    hasAbelianSubnormalSeries_succ_iff_classExtensionTower n G).mpr
    (isHowieQuasivariety_classExtensionTower_torsionFreeAbelian
      isHowieQuasivariety_isMulCommutative.{u} n)

/-- **Second solvable subnormal-series corollary**: for every `n : ℕ`, the class of groups
admitting a subnormal series `G = G_0 ⊵ G_1 ⊵ ... ⊵ G_n = ⊥` whose successive quotients are all
torsion-free abelian is a Howie quasivariety. -/
theorem isHowieQuasivariety_hasTorsionFreeAbelianSubnormalSeries (n : ℕ) :
    IsHowieQuasivariety.{u} (HasTorsionFreeAbelianSubnormalSeries n) :=
  (isHowieQuasivariety_congr fun G _ ↦
    hasTorsionFreeAbelianSubnormalSeries_iff_classExtensionTower n G).mpr
    (isHowieQuasivariety_classExtensionTower_torsionFreeAbelian
      isHowieQuasivariety_subsingleton.{u} n)

/-- Every nonsingular system of equations over a group `G` admitting a length-`(n + 1)` abelian
subnormal series (torsion-free on all factors except possibly the last) is solvable in an
overgroup admitting such a series of the same length. -/
theorem isSolvableInClass_hasAbelianSubnormalSeries (n : ℕ) {G X I : Type u} [Group G]
    (hG : HasAbelianSubnormalSeries (n + 1) G) {w : I → GX G X} (hw : IsNonsingular w) :
    IsSolvableInClass (HasAbelianSubnormalSeries (n + 1)) w :=
  isHowieClass_iff.mp
    (isHowieQuasivariety_iff.mp (isHowieQuasivariety_hasAbelianSubnormalSeries n)).2 G hG X I w hw

/-- Every nonsingular system of equations over a group `G` admitting a length-`n` torsion-free
abelian subnormal series is solvable in an overgroup admitting such a series of the same length. -/
theorem isSolvableInClass_hasTorsionFreeAbelianSubnormalSeries (n : ℕ) {G X I : Type u} [Group G]
    (hG : HasTorsionFreeAbelianSubnormalSeries n G) {w : I → GX G X} (hw : IsNonsingular w) :
    IsSolvableInClass (HasTorsionFreeAbelianSubnormalSeries n) w :=
  isHowieClass_iff.mp
    (isHowieQuasivariety_iff.mp
      (isHowieQuasivariety_hasTorsionFreeAbelianSubnormalSeries n)).2 G hG X I w hw

/-- Any group `G` admitting a length-`n` abelian subnormal series is solvable and has derived
length at most `n`. -/
theorem derivedLength_le_of_hasAbelianSubnormalSeries {n : ℕ} {G : Type u} [Group G]
    (hG : HasAbelianSubnormalSeries n G) :
    Group.IsSolvable G ∧ Group.derivedLength G ≤ n := by
  obtain ⟨H, hnorm, h0, hlast, hanti, hcomm, _⟩ := hG
  have : ∀ i : Fin n, ((H i.succ).subgroupOf (H i.castSucc)).Normal := hnorm
  have hle : ∀ (k : ℕ) (hk : k ≤ n),
      Subgroup.derivedSeries G k ≤ H ⟨k, Nat.lt_succ_of_le hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0' : H ⟨0, Nat.lt_succ_of_le (Nat.zero_le n)⟩ = ⊤ := h0
      rw [Subgroup.derivedSeries_zero, h0']
    | succ k ih =>
      intro hk
      let i : Fin n := ⟨k, hk⟩
      have hcomm_i : IsMulCommutative (H i.castSucc ⧸ (H i.succ).subgroupOf (H i.castSucc)) :=
        hcomm i
      have hcomm_le :
          _root_.commutator (H i.castSucc) ≤ (H i.succ).subgroupOf (H i.castSucc) :=
        (Subgroup.Normal.quotient_commutative_iff_commutator_le).mp hcomm_i
      have hmap_comm :
          (_root_.commutator (H i.castSucc)).map (H i.castSucc).subtype =
            ⁅H i.castSucc, H i.castSucc⁆ := by
        rw [_root_.commutator_def, Subgroup.map_commutator, Subgroup.map_top,
          Subgroup.range_subtype]
      have hmap_sub :
          ((H i.succ).subgroupOf (H i.castSucc)).map (H i.castSucc).subtype ≤ H i.succ := by
        rw [Subgroup.map_subgroupOf_eq_of_le (hanti i)]
      have hk_le : Subgroup.derivedSeries G k ≤ H i.castSucc := ih (Nat.le_of_succ_le hk)
      rw [Subgroup.derivedSeries_succ]
      calc
        ⁅Subgroup.derivedSeries G k, Subgroup.derivedSeries G k⁆
            ≤ ⁅H i.castSucc, H i.castSucc⁆ := Subgroup.commutator_mono hk_le hk_le
        _ = (_root_.commutator (H i.castSucc)).map (H i.castSucc).subtype := hmap_comm.symm
        _ ≤ ((H i.succ).subgroupOf (H i.castSucc)).map (H i.castSucc).subtype :=
            Subgroup.map_mono hcomm_le
        _ ≤ H i.succ := hmap_sub
  have hbot : Subgroup.derivedSeries G n = ⊥ := by
    apply le_bot_iff.mp
    have hn := hle n le_rfl
    have hlast_eq : H ⟨n, Nat.lt_succ_self n⟩ = ⊥ := hlast
    rwa [hlast_eq] at hn
  have hsolv : Group.IsSolvable G := ⟨⟨n, hbot⟩⟩
  exact ⟨hsolv, Group.derivedLength_le_iff.mpr hbot⟩

/-- Any group `G` admitting a length-`n` torsion-free abelian subnormal series is solvable and has
derived length at most `n`. -/
theorem derivedLength_le_of_hasTorsionFreeAbelianSubnormalSeries {n : ℕ} {G : Type u} [Group G]
    (hG : HasTorsionFreeAbelianSubnormalSeries n G) :
    Group.IsSolvable G ∧ Group.derivedLength G ≤ n :=
  derivedLength_le_of_hasAbelianSubnormalSeries hG.toHasAbelianSubnormalSeries

/-- Any group `G` admitting a length-`n` torsion-free abelian subnormal series is torsion-free. -/
theorem isMulTorsionFree_of_hasTorsionFreeAbelianSubnormalSeries {n : ℕ} {G : Type u} [Group G]
    (hG : HasTorsionFreeAbelianSubnormalSeries n G) : IsMulTorsionFree G := by
  rw [hasTorsionFreeAbelianSubnormalSeries_iff_classExtensionTower] at hG
  induction n generalizing G with
  | zero =>
    rw [classExtensionTower_zero] at hG
    exact ⟨fun _ _ a b _ _ ↦ @Subsingleton.elim G hG a b⟩
  | succ n ih =>
    rw [classExtensionTower_succ, classExtension_iff] at hG
    obtain ⟨N, hN_norm, hN, _, htfQ⟩ := hG
    have : N.Normal := hN_norm
    have htfN : IsMulTorsionFree N := ih hN
    refine ⟨fun m hm a b hcomm hab ↦ ?_⟩
    let q : G →* G ⧸ N := QuotientGroup.mk' N
    have hq : q a = q b :=
      htfQ.1 hm (hcomm.map q) (by rw [← map_pow, ← map_pow, hab])
    have hmem : a⁻¹ * b ∈ N := QuotientGroup.eq.mp hq
    let c : N := ⟨a⁻¹ * b, hmem⟩
    have hc_pow : c ^ m = (1 : N) ^ m := by
      apply Subtype.ext
      rw [Subgroup.coe_pow, one_pow, Subgroup.coe_one]
      calc
        (a⁻¹ * b) ^ m = (a⁻¹) ^ m * b ^ m := hcomm.inv_left.mul_pow m
        _ = (a ^ m)⁻¹ * b ^ m := by rw [inv_pow]
        _ = (b ^ m)⁻¹ * b ^ m := by rw [hab]
        _ = 1 := inv_mul_cancel _
    have hc1 : c = 1 := htfN.1 hm (Commute.one_right c) hc_pow
    have hab1 : a⁻¹ * b = 1 := congrArg Subtype.val hc1
    exact inv_mul_eq_one.mp hab1

/-- Unconditional non-vacuity and separation witness for the solvable subnormal-series corollaries:
the non-abelian split metabelian group `Multiplicative (ZMod 3) ⋊ Multiplicative ℤ` (with
inversion action `(-1)^k`) is neither abelian nor torsion-free, admits a length-`2` abelian
subnormal series with torsion-free outer factor, admits no length-`2` torsion-free abelian
subnormal series, and has the single-variable nonsingular equation `x ^ 2 * b⁻¹ = 1` solvable in
an overgroup with a length-`2` abelian subnormal series. -/
theorem hasAbelianSubnormalSeries_two_not_torsionFree_witness :
    let B := Multiplicative (ZMod 3)
    let A := Multiplicative ℤ
    let φ : A →* MulAut B :=
      { toFun a :=
          if Even (Multiplicative.toAdd a) then 1
          else
            { toFun b := b⁻¹
              invFun b := b⁻¹
              left_inv b := inv_inv b
              right_inv b := inv_inv b
              map_mul' b₁ b₂ := (mul_inv_rev b₁ b₂).trans (mul_comm _ _) }
        map_one' := by
          ext b
          simp
        map_mul' a₁ a₂ := by
          ext b
          dsimp only [MulAut.mul_apply]
          have hadd : Even (Multiplicative.toAdd (a₁ * a₂)) ↔
              (Even (Multiplicative.toAdd a₁) ↔ Even (Multiplicative.toAdd a₂)) := by
            rw [toAdd_mul, Int.even_add]
          by_cases h₁ : Even (Multiplicative.toAdd a₁) <;>
            by_cases h₂ : Even (Multiplicative.toAdd a₂)
          · have h12 : Even (Multiplicative.toAdd (a₁ * a₂)) := hadd.mpr (iff_of_true h₁ h₂)
            simp [h₁, h₂, h12]
          · have h12 : ¬ Even (Multiplicative.toAdd (a₁ * a₂)) :=
              fun h ↦ h₂ ((hadd.mp h).mp h₁)
            simp [h₁, h₂, h12]
          · have h12 : ¬ Even (Multiplicative.toAdd (a₁ * a₂)) :=
              fun h ↦ h₁ ((hadd.mp h).mpr h₂)
            simp [h₁, h₂, h12]
          · have h12 : Even (Multiplicative.toAdd (a₁ * a₂)) := hadd.mpr (iff_of_false h₁ h₂)
            simp [h₁, h₂, h12] }
    let G := B ⋊[φ] A
    ¬ IsMulCommutative G ∧
      ¬ IsMulTorsionFree G ∧
      HasAbelianSubnormalSeries 2 G ∧
      ¬ HasTorsionFreeAbelianSubnormalSeries 2 G ∧
      IsSolvableInClass (HasAbelianSubnormalSeries 2)
        (fun _ : Unit ↦
          (Monoid.Coprod.inr (FreeGroup.of ()) : GX G Unit) ^ 2 *
            (Monoid.Coprod.inl
              (SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod 3))))⁻¹) := by
  intro B A φ G
  have hnotcomm : ¬ IsMulCommutative G := by
    intro hcomm
    let x : G := SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod 3))
    let y : G := SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ))
    have hxy : y * x = x * y := hcomm.is_comm.comm y x
    have hleft : (Multiplicative.ofAdd (1 : ZMod 3))⁻¹ = Multiplicative.ofAdd (1 : ZMod 3) := by
      have h : (y * x).left = (x * y).left := congrArg SemidirectProduct.left hxy
      rw [SemidirectProduct.mul_left, SemidirectProduct.mul_left] at h
      have hodd : ¬ Even (1 : ℤ) := by decide
      simpa [x, y, φ, hodd] using h
    have hneg : -(1 : ZMod 3) = (1 : ZMod 3) := by
      have h := congrArg Multiplicative.toAdd hleft
      rwa [toAdd_inv, toAdd_ofAdd] at h
    exact absurd hneg (by decide)
  have hnottf : ¬ IsMulTorsionFree G := by
    intro htf
    let x : G := SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod 3))
    have hx3 : x ^ 3 = (1 : G) ^ 3 := by
      rw [one_pow]
      change SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod 3)) ^ 3 = 1
      rw [← map_pow]
      have h3 : (Multiplicative.ofAdd (1 : ZMod 3)) ^ 3 = 1 := by
        rw [← ofAdd_nsmul]
        have h0 : (3 : ℕ) • (1 : ZMod 3) = 0 := by decide
        rw [h0]
        rfl
      rw [h3, map_one]
    have hx1 : x = 1 := htf.1 (by decide : (3 : ℕ) ≠ 0) (Commute.one_right x) hx3
    have h10 := congrArg (fun g : G ↦ Multiplicative.toAdd g.left) hx1
    simp [x] at h10
  have hser : HasAbelianSubnormalSeries 2 G := by
    rw [hasAbelianSubnormalSeries_succ_iff_classExtensionTower 1 G,
      classExtensionTower_succ, classExtensionTower_zero, classExtension_iff]
    let N : Subgroup G := (SemidirectProduct.rightHom : G →* A).ker
    have hN_norm : N.Normal := MonoidHom.normal_ker _
    have hrange : (SemidirectProduct.inl : B →* G).range = N :=
      SemidirectProduct.range_inl_eq_ker_rightHom
    let eN : B ≃* N :=
      (MonoidHom.ofInjective SemidirectProduct.inl_injective).trans
        (MulEquiv.subgroupCongr hrange)
    let eQ : (G ⧸ N) ≃* A :=
      QuotientGroup.quotientKerEquivOfSurjective SemidirectProduct.rightHom
        SemidirectProduct.rightHom_surjective
    have hcommN : IsMulCommutative N :=
      ⟨⟨fun a b ↦ eN.symm.injective (by rw [map_mul, map_mul, mul_comm])⟩⟩
    have hcommQ : IsMulCommutative (G ⧸ N) :=
      ⟨⟨fun q₁ q₂ ↦ eQ.injective (by rw [map_mul, map_mul, mul_comm])⟩⟩
    have htfQ : IsMulTorsionFree (G ⧸ N) :=
      isMulTorsionFree_of_mulEquiv eQ inferInstance
    exact ⟨N, hN_norm, hcommN, hcommQ, htfQ⟩
  have hnot_tfser : ¬ HasTorsionFreeAbelianSubnormalSeries 2 G :=
    fun h ↦ hnottf (isMulTorsionFree_of_hasTorsionFreeAbelianSubnormalSeries h)
  let w : Unit → GX G Unit := fun _ ↦
    (Monoid.Coprod.inr (FreeGroup.of ()) : GX G Unit) ^ 2 *
      (Monoid.Coprod.inl (SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod 3))))⁻¹
  have hw : IsNonsingular w := by
    rw [isNonsingular_unit_iff]
    dsimp [w]
    simp
  have hsol : IsSolvableInClass (HasAbelianSubnormalSeries 2) w :=
    isSolvableInClass_hasAbelianSubnormalSeries 1 hser hw
  exact ⟨hnotcomm, hnottf, hser, hnot_tfser, hsol⟩

end SubnormalSeriesCorollaries

end Papers.arxiv_2303_13240
