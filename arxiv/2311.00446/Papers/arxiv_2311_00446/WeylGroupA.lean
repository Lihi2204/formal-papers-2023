module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Wilkinson, "Weyl Group Representation
   of Billiard Trajectories for One-dimensional Hard Sphere Dynamics", arXiv:2311.00446 (v1),
   https://arxiv.org/abs/2311.00446. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Papers.arxiv_2311_00446.TableGeometry
public import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic

/-!
# Root System $A_{N-1}$ and Weyl Group Action (`arXiv:2311.00446v1`)

Formalizes Section 2.5 of Mark Wilkinson's preprint
*Weyl Group Representation of Billiard Trajectories for One-dimensional Hard Sphere Dynamics*
(`arXiv:2311.00446v1`).

## Main declarations

* `rootSystemA`, `simpleRootsA`, `wallHyperplane`, `hyperplanePencil`, `fundamentalChamber`:
  root system $A_{N-1}$, positive/simple roots $\Delta$, boundary hyperplanes $\Pi_{i,j}$,
  hyperplane pencil $\Pi$, and fundamental Weyl chamber $c = \mathcal{Q}^\circ$.
* `reflectionMatrix`, `weylGroupA`, `permMulEquivWeylGroupA`, `weylAction`: reflection matrices
  $s_{i,j} \in \mathrm{O}(N)$, Weyl group $W \le \mathrm{O}(N)$, group isomorphism
  $\mathfrak{s}(N) \simeq^* W$, and linear isometric action on $\mathbb{R}^N$.
* `pairwiseDisjoint_perm_shift_fundamentalTable`, `pairwiseDisjoint_weylChambers`,
  `existsUnique_weyl_chamber`, `exists_weylAction_mem_fundamentalTable`: pairwise disjointness
  of shifted pieces and chambers, Proposition 2.4, and sorting into
  $\mathcal{Q}$.

## Source correspondence

* Section 2.5, Eqs. (30)--(36) and Proposition 2.4: `rootSystemA`,
  `simpleRootsA`, `wallHyperplane`, `hyperplanePencil`, `fundamentalChamber`,
  `fundamentalChamber_eq_interior`, `reflectionMatrix`, `weylGroupA`, `permMulEquivWeylGroupA`,
  `existsUnique_weyl_chamber`.

## Formalization Notes

* None in this module.
-/

namespace Papers.arxiv_2311_00446

open scoped Matrix

public section

/-- The root system $A_{N-1} = \{e_i^N - e_j^N : i \neq j\} \subset \mathbb{R}^N$. -/
def rootSystemA (N : ℕ) : Set (ConfigSpace N) :=
  {α : ConfigSpace N | ∃ i j : Fin N, i ≠ j ∧ α = basisVec N i - basisVec N j}

@[simp]
theorem mem_rootSystemA_iff {N : ℕ} {α : ConfigSpace N} :
    α ∈ rootSystemA N ↔ ∃ i j : Fin N, i ≠ j ∧ α = basisVec N i - basisVec N j := by
  rfl

/-- The positive/simple root set $\Delta = \{-e_i^N + e_j^N : 1 \le i < j \le N\}$. -/
def simpleRootsA (N : ℕ) : Set (ConfigSpace N) :=
  {β : ConfigSpace N | ∃ i j : Fin N, i < j ∧ β = -basisVec N i + basisVec N j}

@[simp]
theorem mem_simpleRootsA_iff {N : ℕ} {β : ConfigSpace N} :
    β ∈ simpleRootsA N ↔ ∃ i j : Fin N, i < j ∧ β = -basisVec N i + basisVec N j := by
  rfl

/-- The boundary hyperplane $\Pi_{i,j} = \{Y \in \mathbb{R}^N : y_i = y_j\}$. -/
def wallHyperplane (N : ℕ) (i j : Fin N) : Set (ConfigSpace N) :=
  {Y : ConfigSpace N | Y i = Y j}

@[simp]
theorem mem_wallHyperplane_iff {N : ℕ} {i j : Fin N} {Y : ConfigSpace N} :
    Y ∈ wallHyperplane N i j ↔ Y i = Y j := by
  rfl

/-- The pencil of hyperplanes $\Pi = \bigcup_{1 \le i < j \le N} \Pi_{i,j}$. -/
def hyperplanePencil (N : ℕ) : Set (ConfigSpace N) :=
  ⋃ (i : Fin N) (j : Fin N) (_ : i < j), wallHyperplane N i j

@[simp]
theorem mem_hyperplanePencil_iff {N : ℕ} {Y : ConfigSpace N} :
    Y ∈ hyperplanePencil N ↔ ∃ i j : Fin N, i < j ∧ Y i = Y j := by
  simp [hyperplanePencil, wallHyperplane]

theorem mem_hyperplanePencil_iff_not_injective {N : ℕ} (Y : ConfigSpace N) :
    Y ∈ hyperplanePencil N ↔ ¬ Function.Injective Y := by
  simp only [mem_hyperplanePencil_iff, Function.Injective, not_forall]
  constructor
  · rintro ⟨i, j, hij, hEq⟩
    exact ⟨i, j, hEq, ne_of_lt hij⟩
  · rintro ⟨i, j, hEq, hne⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨i, j, hlt, hEq⟩
    · exact ⟨j, i, hgt, hEq.symm⟩

/-- The fundamental Weyl chamber
$c = \{Y \in \mathbb{R}^N : Y \cdot \beta > 0\ \forall \beta \in \Delta\}$. -/
def fundamentalChamber (N : ℕ) : Set (ConfigSpace N) :=
  {Y : ConfigSpace N | ∀ β ∈ simpleRootsA N, 0 < inner ℝ Y β}

theorem inner_simpleRoot_eq {N : ℕ} (Y : ConfigSpace N) (i j : Fin N) :
    inner ℝ Y (-basisVec N i + basisVec N j) = Y j - Y i := by
  simp [inner_add_right, inner_neg_right, sub_eq_neg_add]

/-- The fundamental Weyl chamber coincides with $\mathcal{Q}^\circ$. -/
theorem fundamentalChamber_eq_interior (N : ℕ) :
    fundamentalChamber N = interior (fundamentalTable N) := by
  rw [interior_fundamentalTable]
  ext Y
  simp only [fundamentalChamber, simpleRootsA, Set.mem_ofPred_eq, StrictMono]
  constructor
  · intro h i j hij
    have hpos := h (-basisVec N i + basisVec N j) ⟨i, j, hij, rfl⟩
    rw [inner_simpleRoot_eq] at hpos
    linarith
  · intro h β ⟨i, j, hij, hβ⟩
    subst hβ
    rw [inner_simpleRoot_eq]
    linarith [h hij]

@[simp]
theorem mem_fundamentalChamber_iff {N : ℕ} {Y : ConfigSpace N} :
    Y ∈ fundamentalChamber N ↔ StrictMono Y := by
  rw [fundamentalChamber_eq_interior, interior_fundamentalTable, Set.mem_ofPred_eq]

/-- The reflection matrix $s_{i,j} = I_N - (e_i^N - e_j^N) \otimes (e_i^N - e_j^N)$. -/
def reflectionMatrix (N : ℕ) (i j : Fin N) : Matrix (Fin N) (Fin N) ℝ :=
  1 - Matrix.vecMulVec
    (fun k => if k = i then (1 : ℝ) else if k = j then -1 else 0)
    (fun k => if k = i then (1 : ℝ) else if k = j then -1 else 0)

/-- Each reflection matrix $s_{i,j}$ ($i \neq j$) equals the swap permutation matrix. -/
theorem reflectionMatrix_eq_swap_permMatrix {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    reflectionMatrix N i j = (Equiv.swap i j).permMatrix ℝ := by
  ext a b
  simp only [reflectionMatrix, Matrix.sub_apply, Matrix.one_apply, Matrix.vecMulVec_apply,
    Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def,
    Option.some.injEq, Equiv.swap_apply_def]
  split_ifs <;> subst_vars <;> simp_all

/-- Each reflection matrix $s_{i,j}$ ($i \neq j$) belongs to $\mathrm{O}(N)$. -/
theorem reflectionMatrix_mem_orthogonalGroup {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    reflectionMatrix N i j ∈ Matrix.orthogonalGroup (Fin N) ℝ := by
  rw [reflectionMatrix_eq_swap_permMatrix hij]
  exact Matrix.permMatrix_mem_orthogonalGroup ℝ (Equiv.swap i j)

/-- The Weyl group $W \le \mathrm{O}(N)$ of $A_{N-1}$ generated by reflections
$\{s_{i,j} : 1 \le i < j \le N\}$. -/
def weylGroupA (N : ℕ) : Subgroup (Matrix.orthogonalGroup (Fin N) ℝ) :=
  Subgroup.closure
    {g : Matrix.orthogonalGroup (Fin N) ℝ |
      ∃ i j : Fin N, i < j ∧ (g : Matrix (Fin N) (Fin N) ℝ) = reflectionMatrix N i j}

theorem reflectionMatrix_mem_weylGroupA {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    (⟨reflectionMatrix N i j, reflectionMatrix_mem_orthogonalGroup hij⟩ :
      Matrix.orthogonalGroup (Fin N) ℝ) ∈ weylGroupA N := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact Subgroup.subset_closure ⟨i, j, hlt, rfl⟩
  · refine Subgroup.subset_closure ⟨j, i, hgt, ?_⟩
    change reflectionMatrix N i j = reflectionMatrix N j i
    rw [reflectionMatrix_eq_swap_permMatrix hij, reflectionMatrix_eq_swap_permMatrix (ne_of_lt hgt),
      Equiv.swap_comm]

/-- Group homomorphism $\mathfrak{s}(N) \to^* \mathrm{O}(N)$ sending $\pi$ to
$(\pi^{-1}).\mathrm{permMatrix}$. -/
noncomputable def permToOrthogonalHom (N : ℕ) :
    Equiv.Perm (Fin N) →* Matrix.orthogonalGroup (Fin N) ℝ where
  toFun σ := ⟨(σ⁻¹).permMatrix ℝ, Matrix.permMatrix_mem_orthogonalGroup ℝ σ⁻¹⟩
  map_one' := by
    ext i j
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Matrix.one_apply]
  map_mul' σ τ := by
    ext i j
    simp only [mul_inv_rev, Matrix.permMatrix_mul, Submonoid.coe_mul]

theorem permToOrthogonalHom_mem_weylGroupA {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    permToOrthogonalHom N σ ∈ weylGroupA N := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one =>
    rw [map_one]
    exact Subgroup.one_mem _
  | swap_mul σ a b hab ih =>
    have hswap : permToOrthogonalHom N (Equiv.swap a b) ∈ weylGroupA N := by
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · refine Subgroup.subset_closure ⟨a, b, hlt, ?_⟩
        simp only [permToOrthogonalHom, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.swap_inv]
        exact (reflectionMatrix_eq_swap_permMatrix hab).symm
      · have hrefl : reflectionMatrix N b a = (Equiv.swap b a).permMatrix ℝ :=
          reflectionMatrix_eq_swap_permMatrix (ne_of_lt hgt)
        rw [Equiv.swap_comm a b]
        refine Subgroup.subset_closure ⟨b, a, hgt, ?_⟩
        simp only [permToOrthogonalHom, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.swap_inv]
        exact hrefl.symm
    rw [map_mul]
    exact Subgroup.mul_mem _ hswap ih

theorem weylGroupA_eq_range_permToOrthogonalHom (N : ℕ) :
    weylGroupA N = (permToOrthogonalHom N).range := by
  apply le_antisymm
  · rw [weylGroupA, Subgroup.closure_le]
    rintro g ⟨i, j, hij, hg⟩
    refine ⟨Equiv.swap i j, ?_⟩
    ext
    simp only [permToOrthogonalHom, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.swap_inv]
    rw [hg, reflectionMatrix_eq_swap_permMatrix (ne_of_lt hij)]
  · rintro g ⟨σ, rfl⟩
    exact permToOrthogonalHom_mem_weylGroupA σ

/-- Explicit group isomorphism $\mathfrak{s}(N) \simeq^* W$. -/
noncomputable def permMulEquivWeylGroupA (N : ℕ) : Equiv.Perm (Fin N) ≃* weylGroupA N :=
  (MulEquiv.ofBijective (permToOrthogonalHom N).rangeRestrict
    ⟨fun σ τ h => by
      ext i
      let e : Fin N → ℝ := fun k => if k = i then 1 else 0
      have hmat : ((permToOrthogonalHom N σ).1 : Matrix (Fin N) (Fin N) ℝ) =
          ((permToOrthogonalHom N τ).1 : Matrix (Fin N) (Fin N) ℝ) :=
        congrArg Subtype.val (congrArg Subtype.val h)
      have hvec : (((permToOrthogonalHom N σ).1 : Matrix (Fin N) (Fin N) ℝ) *ᵥ e) (σ i) =
          (((permToOrthogonalHom N τ).1 : Matrix (Fin N) (Fin N) ℝ) *ᵥ e) (σ i) :=
        congrFun (congrArg (fun M : Matrix (Fin N) (Fin N) ℝ => M *ᵥ e) hmat) (σ i)
      change ((σ⁻¹).permMatrix ℝ *ᵥ e) (σ i) = ((τ⁻¹).permMatrix ℝ *ᵥ e) (σ i) at hvec
      simp only [Matrix.permMatrix_mulVec, Function.comp_apply, e, Equiv.Perm.coe_inv,
        Equiv.symm_apply_apply, ↓reduceIte] at hvec
      congr 1
      by_cases heq : σ i = τ i
      · exact heq
      · exfalso
        have hne : τ.symm (σ i) ≠ i := by
          intro hinv
          exact heq (by simpa using congrArg τ hinv)
        simp [hne] at hvec,
     (permToOrthogonalHom N).rangeRestrict_surjective⟩).trans
    (MulEquiv.subgroupCongr (weylGroupA_eq_range_permToOrthogonalHom N).symm)

/-- Fintype instance on $W$ transferred from $\mathfrak{s}(N)$. -/
noncomputable instance instFintypeWeylGroupA (N : ℕ) : Fintype (weylGroupA N) :=
  Fintype.ofEquiv (Equiv.Perm (Fin N)) (permMulEquivWeylGroupA N).toEquiv

theorem coe_permMulEquivWeylGroupA {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    ((permMulEquivWeylGroupA N σ : weylGroupA N).1 : Matrix (Fin N) (Fin N) ℝ) =
      (σ⁻¹).permMatrix ℝ := by
  rfl

/-- Orthogonal action $g \cdot Y = g Y$ of $g \in W$ on $\mathbb{R}^N$. -/
noncomputable def weylAction (N : ℕ) (g : weylGroupA N) :
    ConfigSpace N ≃ₗᵢ[ℝ] ConfigSpace N where
  toFun Y := WithLp.toLp 2 ((g.1 : Matrix (Fin N) (Fin N) ℝ) *ᵥ Y.ofLp)
  invFun Y := WithLp.toLp 2 (((g⁻¹ : weylGroupA N).1 : Matrix (Fin N) (Fin N) ℝ) *ᵥ Y.ofLp)
  left_inv Y := by
    ext i
    simp [Matrix.mulVec_mulVec]
  right_inv Y := by
    ext i
    simp [Matrix.mulVec_mulVec]
  map_add' X Y := by
    ext i
    simp [Matrix.mulVec_add]
  map_smul' c X := by
    ext i
    simp [Matrix.mulVec_smul]
  norm_map' Y := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
      PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs, sq_abs]
    change ∑ i : Fin N, ((g.1 : Matrix (Fin N) (Fin N) ℝ) *ᵥ Y.ofLp) i ^ 2 =
      ∑ x : Fin N, Y.ofLp x ^ 2
    have hdot :
        (∑ i : Fin N, ((g.1 : Matrix (Fin N) (Fin N) ℝ) *ᵥ Y.ofLp) i ^ 2) =
          dotProduct ((g.1 : Matrix (Fin N) (Fin N) ℝ) *ᵥ Y.ofLp)
            ((g.1 : Matrix (Fin N) (Fin N) ℝ) *ᵥ Y.ofLp) := by
      simp [dotProduct, sq]
    rw [hdot, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec]
    have horth :
        (g.1 : Matrix (Fin N) (Fin N) ℝ)ᵀ * (g.1 : Matrix (Fin N) (Fin N) ℝ) = 1 :=
      g.1.2.1
    rw [horth, Matrix.vecMul_one]
    simp [dotProduct, sq]

theorem weylAction_apply {N : ℕ} (g : weylGroupA N) (Y : ConfigSpace N) :
    weylAction N g Y = WithLp.toLp 2 ((g.1 : Matrix (Fin N) (Fin N) ℝ) *ᵥ Y.ofLp) := by
  rfl

@[simp]
theorem weylAction_one {N : ℕ} (Y : ConfigSpace N) : weylAction N 1 Y = Y := by
  ext i
  simp [weylAction_apply]

@[simp]
theorem weylAction_mul {N : ℕ} (g₁ g₂ : weylGroupA N) (Y : ConfigSpace N) :
    weylAction N (g₁ * g₂) Y = weylAction N g₁ (weylAction N g₂ Y) := by
  ext i
  simp [weylAction_apply, Matrix.mulVec_mulVec]

@[simp]
theorem weylAction_inv_eq_symm {N : ℕ} (g : weylGroupA N) :
    weylAction N g⁻¹ = (weylAction N g).symm := by
  ext Y i
  rfl

theorem weylAction_perm {N : ℕ} (σ : Equiv.Perm (Fin N)) (Y : ConfigSpace N) :
    weylAction N (permMulEquivWeylGroupA N σ) Y = permAction σ Y := by
  ext i
  simp only [weylAction_apply, coe_permMulEquivWeylGroupA, Matrix.permMatrix_mulVec,
    permAction_apply, Equiv.Perm.coe_inv, Function.comp_apply]

@[simp]
theorem weylAction_ones {N : ℕ} (g : weylGroupA N) :
    weylAction N g (onesVec N) = onesVec N := by
  obtain ⟨σ, rfl⟩ := (permMulEquivWeylGroupA N).surjective g
  ext i
  simp [weylAction_perm]

@[simp]
theorem weylAction_symm_ones {N : ℕ} (g : weylGroupA N) :
    (weylAction N g).symm (onesVec N) = onesVec N := by
  rw [(weylAction N g).symm_apply_eq]
  exact (weylAction_ones g).symm

theorem mem_preimage_chamber_iff {N : ℕ} (σ : Equiv.Perm (Fin N)) (Y : ConfigSpace N) :
    Y ∈ (weylAction N (permMulEquivWeylGroupA N σ)).symm '' fundamentalChamber N ↔
      StrictMono (fun i : Fin N => Y (σ.symm i)) := by
  have heq : (weylAction N (permMulEquivWeylGroupA N σ)).symm '' fundamentalChamber N =
      (weylAction N (permMulEquivWeylGroupA N σ)) ⁻¹' fundamentalChamber N :=
    (weylAction N (permMulEquivWeylGroupA N σ)).toEquiv.image_symm_eq_preimage _
  rw [heq, Set.mem_preimage, fundamentalChamber_eq_interior, interior_fundamentalTable,
    Set.mem_ofPred_eq, weylAction_perm]
  simp [StrictMono, permAction_apply]

private theorem perm_eq_of_strictMono {N : ℕ} {Y : ConfigSpace N} {σ₁ σ₂ : Equiv.Perm (Fin N)}
    (h₁ : StrictMono (fun i : Fin N => Y (σ₁ i)))
    (h₂ : StrictMono (fun i : Fin N => Y (σ₂ i))) : σ₁ = σ₂ := by
  ext i
  rcases i with ⟨n, hn⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    let i : Fin N := ⟨n, hn⟩
    let j : Fin N := σ₂.symm (σ₁ i)
    let k : Fin N := σ₁.symm (σ₂ i)
    have hij : i ≤ j := by
      by_contra hlt
      push Not at hlt
      have heq : (σ₁ j).1 = (σ₂ j).1 := ih j.1 hlt j.2
      have hfin : σ₁ j = σ₂ j := Fin.ext heq
      have h1 : σ₁ j = σ₁ i := hfin.trans (Equiv.apply_symm_apply σ₂ (σ₁ i))
      exact ne_of_lt hlt (σ₁.injective h1)
    have hik : i ≤ k := by
      by_contra hlt
      push Not at hlt
      have heq : (σ₁ k).1 = (σ₂ k).1 := ih k.1 hlt k.2
      have hfin : σ₁ k = σ₂ k := Fin.ext heq
      have h1 : σ₂ i = σ₂ k := (Equiv.apply_symm_apply σ₁ (σ₂ i)).symm.trans hfin
      exact ne_of_lt hlt (σ₂.injective h1.symm)
    have hy1 : Y (σ₂ i) ≤ Y (σ₁ i) := by
      calc
        Y (σ₂ i) ≤ Y (σ₂ j) := h₂.monotone hij
        _ = Y (σ₁ i) := by simp [j]
    have hy2 : Y (σ₁ i) ≤ Y (σ₂ i) := by
      calc
        Y (σ₁ i) ≤ Y (σ₁ k) := h₁.monotone hik
        _ = Y (σ₂ i) := by simp [k]
    have hyj : Y (σ₂ i) = Y (σ₂ j) := by
      have : Y (σ₂ j) = Y (σ₁ i) := by simp [j]
      linarith
    have hji : i = j := h₂.injective hyj
    have hfin : σ₁ i = σ₂ i := by
      calc
        σ₁ i = σ₂ j := (Equiv.apply_symm_apply σ₂ (σ₁ i)).symm
        _ = σ₂ i := by rw [← hji]
    exact congrArg Fin.val hfin

/-- For $r > 0$, the pieces $(\pi \circ S_{2r})\mathcal{Q}$ are pairwise disjoint across
$\pi \in \mathfrak{s}(N)$. -/
theorem pairwiseDisjoint_perm_shift_fundamentalTable {N : ℕ} {r : ℝ} (hr : 0 < r) :
    Pairwise fun π₁ π₂ : Equiv.Perm (Fin N) =>
      Disjoint
        ((fun X => permAction π₁ (shiftMap N (2 * r) X)) '' fundamentalTable N)
        ((fun X => permAction π₂ (shiftMap N (2 * r) X)) '' fundamentalTable N) := by
  intro π₁ π₂ hne
  rw [Set.disjoint_left]
  rintro Y ⟨X₁, hX₁, rfl⟩ ⟨X₂, hX₂, hEq⟩
  dsimp only at hEq
  have hX₁' : Monotone X₁ := mem_fundamentalTable_iff.mp hX₁
  have hX₂' : Monotone X₂ := mem_fundamentalTable_iff.mp hX₂
  have hst₁ : StrictMono (fun i : Fin N => (permAction π₁ (shiftMap N (2 * r) X₁)) (π₁ i)) := by
    intro i j hij
    simp only [permAction_apply, shiftMap_apply, Equiv.symm_apply_apply]
    have hmon := hX₁' (le_of_lt hij)
    have hij_r : ((i : ℕ) : ℝ) < (j : ℕ) := by exact_mod_cast hij
    nlinarith
  have hst₂ : StrictMono (fun i : Fin N => (permAction π₁ (shiftMap N (2 * r) X₁)) (π₂ i)) := by
    intro i j hij
    rw [← hEq]
    simp only [permAction_apply, shiftMap_apply, Equiv.symm_apply_apply]
    have hmon := hX₂' (le_of_lt hij)
    have hij_r : ((i : ℕ) : ℝ) < (j : ℕ) := by exact_mod_cast hij
    nlinarith
  exact hne (perm_eq_of_strictMono hst₁ hst₂)

/-- The Weyl chamber preimages $\{g^{-1} c : g \in W\}$ are pairwise disjoint. -/
theorem pairwiseDisjoint_weylChambers (N : ℕ) :
    Pairwise fun g₁ g₂ : weylGroupA N =>
      Disjoint ((weylAction N g₁).symm '' fundamentalChamber N)
        ((weylAction N g₂).symm '' fundamentalChamber N) := by
  intro g₁ g₂ hne
  obtain ⟨σ₁, rfl⟩ := (permMulEquivWeylGroupA N).surjective g₁
  obtain ⟨σ₂, rfl⟩ := (permMulEquivWeylGroupA N).surjective g₂
  rw [Set.disjoint_left]
  intro Y hY₁ hY₂
  rw [mem_preimage_chamber_iff] at hY₁ hY₂
  exact hne (congrArg _ (Equiv.symm_bijective.injective (perm_eq_of_strictMono hY₁ hY₂)))

/-- For every $X \in \mathbb{R}^N \setminus \Pi$, there exists a unique $g \in W$ such that
$X \in g^{-1} c$. -/
theorem existsUnique_weyl_chamber {N : ℕ} {X : ConfigSpace N}
    (hX : X ∉ hyperplanePencil N) :
    ∃! g : weylGroupA N, X ∈ (weylAction N g).symm '' fundamentalChamber N := by
  have hinj : Function.Injective X := by
    by_contra hni
    exact hX ((mem_hyperplanePencil_iff_not_injective X).2 hni)
  let σ : Equiv.Perm (Fin N) := (Tuple.sort (fun i => X i)).symm
  refine ⟨permMulEquivWeylGroupA N σ, ?_, ?_⟩
  · dsimp only
    rw [mem_preimage_chamber_iff]
    simp only [σ, Equiv.symm_symm]
    exact (Tuple.monotone_sort (fun i => X i)).strictMono_of_injective
      (hinj.comp (Tuple.sort (fun i => X i)).injective)
  · intro g hg
    by_contra hne
    refine Set.disjoint_left.mp (pairwiseDisjoint_weylChambers N hne) hg ?_
    rw [mem_preimage_chamber_iff]
    simp only [σ, Equiv.symm_symm]
    exact (Tuple.monotone_sort (fun i => X i)).strictMono_of_injective
      (hinj.comp (Tuple.sort (fun i => X i)).injective)

/-- Every vector $X \in \mathbb{R}^N$ is mapped into $\mathcal{Q}$ by some $g \in W$. -/
theorem exists_weylAction_mem_fundamentalTable {N : ℕ} (X : ConfigSpace N) :
    ∃ g : weylGroupA N, weylAction N g X ∈ fundamentalTable N := by
  let σ : Equiv.Perm (Fin N) := (Tuple.sort (fun i => X i)).symm
  refine ⟨permMulEquivWeylGroupA N σ, ?_⟩
  rw [weylAction_perm, mem_fundamentalTable_iff]
  intro i j hij
  simp only [permAction_apply, σ, Equiv.symm_symm]
  exact Tuple.monotone_sort (fun k => X k) hij

end

end Papers.arxiv_2311_00446
