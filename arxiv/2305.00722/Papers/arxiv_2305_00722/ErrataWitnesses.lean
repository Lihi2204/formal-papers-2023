module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanuel Breuillard, "An exposition of
   Jordan's original proof of his theorem on finite subgroups of $\GL_n(\C)$", arXiv:2305.00722,
   https://arxiv.org/abs/2305.00722. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2305_00722.FansAndTori

/-!
# Formalization Notes Counterexamples on $\mathrm{GL}_n(\mathbb{C})$

Compiling counterexamples on genuine subgroups of $\mathrm{GL}_n(\mathbb{C})$ illustrating two
local discrepancies in Emmanuel Breuillard's exposition of Jordan's theorem (`arXiv:2305.00722`),
verified under standard Lean axioms:

1. **Equivalence lemma maximal $M$-fan (`erratum1_counterexample`, Section 2, line 268)**:
   In $\mathrm{GL}_2(\mathbb{C})$, take $G = A = \langle \mathrm{diag}(1, -1) \rangle \cong C_2$
   with $J = 2$ and $M = J + 1 = 3 > J$. Its minimal root torus $S = S_A$ is the full diagonal
   torus, so $G \cap S = G$ has order $2$ and ratio set $\{1, -1\}$ of cardinality $2 \notin \{1\}
   \cup [3, \infty)$. Thus $G \cap S$ is not a $3$-fan; the unique maximal $3$-fan in $G$ is
   the scalar subgroup $\Phi = \{I_2\}$, of index $[G : \Phi] = 2 \le 2 (3 - 1)^{2 - 1} = 4$.
2. **Dimension-split range and centralizer bound (`erratum2_range_and_bound_witness`, Section 3,
   lines 285 and 298)**:
   - At line 285, the strict lower bound $1 < r < n$ has no integer solutions when $n = 2$,
     whereas the non-trivial subgroup
     $G = \langle \mathrm{diag}(1, -1) \rangle \le \mathrm{GL}_2(\mathbb{C})$ preserves a direct
     sum decomposition $\mathbb{C}^2 = V_0 \oplus V_1$ with $r = \dim V_0 = 1$ ($0 < 1 < 2$).
   - At line 298, setting $N := N(n - 1)$ instead of $\max_{0 < r < n} N(r) N(n - r)$ fails at
     $n = 4$ whenever $N(1) = 1$, $N(2) = 3$, and $N(3) = 6$, since $N(2) N(4 - 2) = 9 > 6 =
     N(4 - 1)$.
-/

@[expose] public section

namespace Papers.arxiv_2305_00722

open Matrix

/-! ### 1. Two-element diagonal reflection subgroup of `GL (Fin 2) ℂ` -/

section ReflectionSubgroup

/-- The unit vector `(1, -1) : Fin 2 → ℂˣ`. -/
def diagReflectionVec : Fin 2 → ℂˣ := ![1, -1]

/-- Definitional unfolding of `diagReflectionVec`. -/
theorem diagReflectionVec_def : diagReflectionVec = (![1, -1] : Fin 2 → ℂˣ) := rfl

@[simp] theorem diagReflectionVec_zero : diagReflectionVec 0 = 1 := rfl
@[simp] theorem diagReflectionVec_one : diagReflectionVec 1 = -1 := rfl

theorem one_ne_neg_one_units_complex : (1 : ℂˣ) ≠ -1 := by
  intro h
  have hval : ((1 : ℂˣ) : ℂ) = ((-1 : ℂˣ) : ℂ) := congrArg Units.val h
  norm_num at hval

/-- The reflection matrix `diag(1, -1)` in `GL (Fin 2) ℂ`. -/
noncomputable def diagReflection : GL (Fin 2) ℂ := glDiagonal diagReflectionVec

/-- Definitional unfolding of `diagReflection`. -/
theorem diagReflection_def : diagReflection = glDiagonal (![1, -1] : Fin 2 → ℂˣ) := rfl

theorem diagReflection_sq : diagReflection ^ 2 = 1 := by
  rw [sq, diagReflection, glDiagonal_mul]
  have hvec : diagReflectionVec * diagReflectionVec = 1 := by ext i; fin_cases i <;> simp
  rw [hvec, glDiagonal_one]

theorem diagReflection_ne_one : diagReflection ≠ 1 := by
  intro h
  have hvec := congrFun (glDiagonal_injective (h.trans glDiagonal_one.symm)) 1
  simp only [diagReflectionVec_one, Pi.one_apply] at hvec
  exact one_ne_neg_one_units_complex hvec.symm

/-- The 2-element subgroup `{I₂, diag(1, -1)} ≤ GL (Fin 2) ℂ`. -/
noncomputable def diagReflectionGroup : Subgroup (GL (Fin 2) ℂ) :=
  Subgroup.zpowers diagReflection

/-- Definitional unfolding of `diagReflectionGroup`. -/
theorem diagReflectionGroup_def :
    diagReflectionGroup = Subgroup.zpowers (glDiagonal (![1, -1] : Fin 2 → ℂˣ)) := rfl

@[simp]
theorem mem_diagReflectionGroup_iff {g : GL (Fin 2) ℂ} :
    g ∈ diagReflectionGroup ↔ g = 1 ∨ g = diagReflection := by
  refine ⟨?_, ?_⟩
  · rintro ⟨k, rfl⟩
    dsimp only
    have hzpow2 : diagReflection ^ (2 : ℤ) = 1 := by exact_mod_cast diagReflection_sq
    have hdiv : diagReflection ^ k = diagReflection ^ (k % 2) := by
      conv_lhs => rw [← Int.mul_ediv_add_emod k 2, zpow_add, zpow_mul, hzpow2, one_zpow, one_mul]
    rw [hdiv]
    rcases Int.emod_two_eq_zero_or_one k with hk0 | hk1
    · left; simp [hk0]
    · right; simp [hk1]
  · rintro (rfl | rfl)
    · exact diagReflectionGroup.one_mem
    · exact Subgroup.mem_zpowers diagReflection

theorem diagReflectionGroup_toSet :
    (diagReflectionGroup : Set (GL (Fin 2) ℂ)) = {1, diagReflection} := by
  ext g; simp

theorem diagReflectionGroup_finite : (diagReflectionGroup : Set (GL (Fin 2) ℂ)).Finite := by
  rw [diagReflectionGroup_toSet]; exact Set.toFinite _

instance instFiniteDiagReflectionGroup : Finite diagReflectionGroup :=
  diagReflectionGroup_finite.to_subtype

theorem card_diagReflectionGroup : Nat.card diagReflectionGroup = 2 := by
  rw [← SetLike.coe_sort_coe, Nat.card_coe_set_eq, diagReflectionGroup_toSet,
    Set.ncard_pair diagReflection_ne_one.symm]

theorem diagReflectionGroup_ne_bot : diagReflectionGroup ≠ ⊥ := by
  intro hbot
  have hmem : diagReflection ∈ (⊥ : Subgroup (GL (Fin 2) ℂ)) :=
    hbot ▸ Subgroup.mem_zpowers diagReflection
  exact diagReflection_ne_one (Subgroup.mem_bot.mp hmem)

theorem isDiagonalizable_of_mem_diagReflectionGroup {g : GL (Fin 2) ℂ}
    (hg : g ∈ diagReflectionGroup) : (g : Matrix (Fin 2) (Fin 2) ℂ).IsDiagonalizable := by
  rcases mem_diagReflectionGroup_iff.mp hg with rfl | rfl
  · simpa using (Matrix.isDiagonalizable_one : (1 : Matrix (Fin 2) (Fin 2) ℂ).IsDiagonalizable)
  · rw [diagReflection, coe_glDiagonal]; exact Matrix.isDiagonalizable_diagonal _

theorem exists_glDiagonal_of_mem_diagReflectionGroup {g : GL (Fin 2) ℂ}
    (hg : g ∈ diagReflectionGroup) : ∃ a : Fin 2 → ℂˣ, g = glDiagonal a := by
  rcases mem_diagReflectionGroup_iff.mp hg with rfl | rfl
  · exact ⟨1, glDiagonal_one.symm⟩
  · exact ⟨diagReflectionVec, rfl⟩

/-! ### 2. Minimal root torus, ratio set, and maximal 3-fan of `diagReflectionGroup` -/

theorem minimalRootTorus_diagReflectionGroup :
    minimalRootTorus diagReflectionGroup = diagonalRootTorus (∅ : Set (Fin 2 × Fin 2)) := by
  rw [minimalRootTorus_eq_diagonalRootTorus_of_diagonal diagReflectionGroup
    fun _ hg ↦ exists_glDiagonal_of_mem_diagReflectionGroup hg]
  refine le_antisymm (diagonalRootTorus_anti (Set.empty_subset _)) ?_
  rintro _ ⟨a, rfl, _⟩
  refine ⟨a, rfl, fun ⟨i, j⟩ hp ↦ ?_⟩
  have hp_refl := hp diagReflectionVec (Subgroup.mem_zpowers diagReflection)
  fin_cases i <;> fin_cases j <;> simp at hp_refl ⊢

theorem diagReflectionGroup_le_minimalRootTorus :
    diagReflectionGroup ≤ minimalRootTorus diagReflectionGroup :=
  le_minimalRootTorus diagReflectionGroup

theorem ratioSet_diagReflectionGroup_zero_one :
    ratioSet diagReflectionGroup 0 1 = {(1 : ℂˣ), -1} := by
  ext r
  simp only [mem_ratioSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨a, ha, rfl⟩
    rcases mem_diagReflectionGroup_iff.mp ha with h1 | h2
    · left; simp [glDiagonal_injective (h1.trans glDiagonal_one.symm)]
    · right; simp [glDiagonal_injective h2]
  · rintro (rfl | rfl)
    · exact ⟨1, by simp, by simp⟩
    · exact ⟨diagReflectionVec, Subgroup.mem_zpowers diagReflection, by simp⟩

theorem not_isMFan_three_diagReflectionGroup : ¬ IsMFan 3 diagReflectionGroup := by
  intro h3
  have hrat := h3.forall_ratioSet_of_diagonal
    (fun _ hg ↦ exists_glDiagonal_of_mem_diagReflectionGroup hg) 0 1
  rw [ratioSet_diagReflectionGroup_zero_one] at hrat
  rcases hrat with hsingle | hcard
  · have hmem : (-1 : ℂˣ) ∈ ({(1 : ℂˣ)} : Set ℂˣ) := by rw [← hsingle]; simp
    exact one_ne_neg_one_units_complex (Set.mem_singleton_iff.mp hmem).symm
  · rw [Set.ncard_pair one_ne_neg_one_units_complex] at hcard
    omega

theorem scalarSubgroup_diagReflectionGroup : scalarSubgroup diagReflectionGroup = ⊥ := by
  rw [eq_bot_iff]
  rintro x ⟨⟨c, rfl⟩, hxG⟩
  rw [Subgroup.mem_bot]
  rcases mem_diagReflectionGroup_iff.mp hxG with h1 | h2
  · exact h1
  · exfalso
    have hconst : (fun _ : Fin 2 ↦ c) = diagReflectionVec :=
      glDiagonal_injective ((glDiagonal_const c).trans h2)
    exact one_ne_neg_one_units_complex ((congrFun hconst 0).symm.trans (congrFun hconst 1))

theorem isMaximalMFan_three_scalarSubgroup_diagReflectionGroup :
    IsMaximalMFan 3 diagReflectionGroup (scalarSubgroup diagReflectionGroup) := by
  refine ⟨inf_le_right, isMFan_scalarSubgroup (by omega) diagReflectionGroup, ?_⟩
  intro F' hF'G hMF' _
  have hF'_fin : Finite F' :=
    Finite.of_injective (Subgroup.inclusion hF'G) (Subgroup.inclusion_injective _)
  have hdvd : Nat.card F' ∣ Nat.card diagReflectionGroup := Subgroup.card_dvd_of_le hF'G
  rw [card_diagReflectionGroup] at hdvd
  have hpos : 0 < Nat.card F' := Nat.card_pos
  have hle2 : Nat.card F' ≤ 2 := Nat.le_of_dvd (by omega) hdvd
  rcases Nat.eq_or_lt_of_le hle2 with h2 | hlt2
  · exfalso
    have heq : F' = diagReflectionGroup :=
      Subgroup.eq_of_le_of_card_ge hF'G (by rw [card_diagReflectionGroup, h2])
    exact not_isMFan_three_diagReflectionGroup (heq ▸ hMF')
  · have hbot : F' = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      have hsub : Subsingleton F' := Finite.card_le_one_iff_subsingleton.mp (by omega)
      exact Subgroup.mem_bot.mpr (congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : F') 1))
    rw [scalarSubgroup_diagReflectionGroup, hbot]

theorem eq_scalarSubgroup_of_isMaximalMFan_three (F' : Subgroup (GL (Fin 2) ℂ))
    (hmax : IsMaximalMFan 3 diagReflectionGroup F') :
    F' = scalarSubgroup diagReflectionGroup := by
  rcases hmax with ⟨hF'G, hMF', _⟩
  have hle : scalarSubgroup diagReflectionGroup ≤ F' :=
    scalarSubgroup_diagReflectionGroup ▸ bot_le
  exact (isMaximalMFan_three_scalarSubgroup_diagReflectionGroup.2.2 F' hF'G hMF' hle).symm

/-- **Erratum 1 Witness (Section 2, line 268)**:
In `GL (Fin 2) ℂ`, let `G = A = Subgroup.zpowers (glDiagonal ![1, -1])` (so `J = 2` and
`M = J + 1 = 3 > J`). Then `S := minimalRootTorus A` equals `diagonalRootTorus ∅`, so `G ⊓ S = G`
has cardinality `2`, `G ≤ S`, and `ratioSet (G ⊓ S) 0 1 = {1, -1}` has cardinality `2`, violating
the `3`-fan dichotomy (`¬ IsMFan 3 (G ⊓ S)`). Consequently, the unique maximal `3`-fan in `G` is
`scalarSubgroup G = ⊥` (of index `2 ≤ 2 * (3 - 1) ^ 1 = 4`), not `G ⊓ S`. -/
theorem erratum1_counterexample :
    let G : Subgroup (GL (Fin 2) ℂ) := Subgroup.zpowers (glDiagonal (![1, -1] : Fin 2 → ℂˣ))
    let A : Subgroup (GL (Fin 2) ℂ) := G
    let S : Subgroup (GL (Fin 2) ℂ) := minimalRootTorus A
    let J := 2
    let M := J + 1
    ∃ (_ : Finite G),
      ((∀ g ∈ G, (g : Matrix (Fin 2) (Fin 2) ℂ).IsDiagonalizable) ∧
        A ≤ G ∧ G ≤ Subgroup.normalizer A ∧ IsMulCommutative A ∧
        A.relIndex G = 1 ∧ A.relIndex G ≤ J ∧ J < M) ∧
      (IsRootTorus S ∧ S = diagonalRootTorus (∅ : Set (Fin 2 × Fin 2)) ∧
        G ≤ S ∧ G ⊓ S = G ∧ Nat.card ↥(G ⊓ S) = 2) ∧
      (ratioSet (G ⊓ S) 0 1 = {(1 : ℂˣ), -1} ∧
        (ratioSet (G ⊓ S) 0 1).ncard = 2 ∧
        ¬ IsMFan M (G ⊓ S)) ∧
      (scalarSubgroup G = ⊥ ∧
        IsMaximalMFan M G (scalarSubgroup G) ∧
        (∀ F' : Subgroup (GL (Fin 2) ℂ), IsMaximalMFan M G F' → F' = scalarSubgroup G) ∧
        (scalarSubgroup G).relIndex G = 2 ∧
        (scalarSubgroup G).relIndex G ≤ J * (M - 1) ^ (2 - 1)) := by
  dsimp only
  change ∃ (_ : Finite diagReflectionGroup), _
  have hcomm : IsMulCommutative diagReflectionGroup := by
    refine ⟨⟨fun x y ↦ Subtype.ext ?_⟩⟩
    rcases mem_diagReflectionGroup_iff.mp x.2 with hx | hx <;>
      rcases mem_diagReflectionGroup_iff.mp y.2 with hy | hy <;> simp [hx, hy]
  refine ⟨instFiniteDiagReflectionGroup, ?_, ?_, ?_, ?_⟩
  · have hidx : diagReflectionGroup.relIndex diagReflectionGroup = 1 := Subgroup.relIndex_self _
    refine ⟨fun _ hg ↦ isDiagonalizable_of_mem_diagReflectionGroup hg,
      le_rfl, Subgroup.le_normalizer, hcomm, hidx,
      by rw [← diagReflectionGroup_def, hidx]; omega, by omega⟩
  · have hGS : diagReflectionGroup ⊓ minimalRootTorus diagReflectionGroup = diagReflectionGroup :=
      inf_of_le_left diagReflectionGroup_le_minimalRootTorus
    refine ⟨isRootTorus_minimalRootTorus
        (isSimultaneouslyDiagonalizable_of_isMulCommutative diagReflectionGroup
          fun _ hg ↦ isDiagonalizable_of_mem_diagReflectionGroup hg),
      minimalRootTorus_diagReflectionGroup, diagReflectionGroup_le_minimalRootTorus, hGS,
      by change Nat.card ↥(diagReflectionGroup ⊓ minimalRootTorus diagReflectionGroup) = 2
         rw [hGS, card_diagReflectionGroup]⟩
  · change ratioSet (diagReflectionGroup ⊓ minimalRootTorus diagReflectionGroup) 0 1 = _ ∧
      (ratioSet (diagReflectionGroup ⊓ minimalRootTorus diagReflectionGroup) 0 1).ncard = 2 ∧
      ¬ IsMFan 3 (diagReflectionGroup ⊓ minimalRootTorus diagReflectionGroup)
    rw [inf_of_le_left diagReflectionGroup_le_minimalRootTorus]
    refine ⟨ratioSet_diagReflectionGroup_zero_one, ?_, not_isMFan_three_diagReflectionGroup⟩
    rw [ratioSet_diagReflectionGroup_zero_one, Set.ncard_pair one_ne_neg_one_units_complex]
  · change scalarSubgroup diagReflectionGroup = ⊥ ∧
      IsMaximalMFan 3 diagReflectionGroup (scalarSubgroup diagReflectionGroup) ∧
      (∀ F' : Subgroup (GL (Fin 2) ℂ),
        IsMaximalMFan 3 diagReflectionGroup F' → F' = scalarSubgroup diagReflectionGroup) ∧
      (scalarSubgroup diagReflectionGroup).relIndex diagReflectionGroup = 2 ∧
      (scalarSubgroup diagReflectionGroup).relIndex diagReflectionGroup ≤ 2 * (2 + 1 - 1) ^ (2 - 1)
    have hrel : (scalarSubgroup diagReflectionGroup).relIndex diagReflectionGroup = 2 := by
      rw [scalarSubgroup_diagReflectionGroup, Subgroup.relIndex_bot_left, card_diagReflectionGroup]
    refine ⟨scalarSubgroup_diagReflectionGroup,
      isMaximalMFan_three_scalarSubgroup_diagReflectionGroup,
      eq_scalarSubgroup_of_isMaximalMFan_three, hrel, by omega⟩

end ReflectionSubgroup

/-! ### 3. Coordinate subspace decomposition in `ℂ²` and inductive bound counterexamples -/

section DimensionSplitAndBound

/-- The first coordinate line `{(z, 0) | z ∈ ℂ}` in `Fin 2 → ℂ`. -/
def coordSubspaceZero : Submodule ℂ (Fin 2 → ℂ) :=
  LinearMap.ker (LinearMap.proj (1 : Fin 2))

/-- The second coordinate line `{(0, w) | w ∈ ℂ}` in `Fin 2 → ℂ`. -/
def coordSubspaceOne : Submodule ℂ (Fin 2 → ℂ) :=
  LinearMap.ker (LinearMap.proj (0 : Fin 2))

theorem isCompl_coordSubspace : IsCompl coordSubspaceZero coordSubspaceOne := by
  rw [isCompl_iff]
  refine ⟨?_, ?_⟩
  · rw [disjoint_iff, Submodule.eq_bot_iff]
    rintro v ⟨hv0, hv1⟩
    simp only [coordSubspaceZero, coordSubspaceOne, SetLike.mem_coe, LinearMap.mem_ker,
      LinearMap.proj_apply] at hv0 hv1
    ext i; fin_cases i <;> simp [hv0, hv1]
  · rw [codisjoint_iff, Submodule.eq_top_iff']
    intro v
    have hsplit : v = ![v 0, 0] + ![0, v 1] := by ext i; fin_cases i <;> simp
    rw [hsplit]
    exact Submodule.add_mem_sup (by simp [coordSubspaceZero]) (by simp [coordSubspaceOne])

theorem finrank_coordSubspaceZero : Module.finrank ℂ coordSubspaceZero = 1 := by
  let e : coordSubspaceZero ≃ₗ[ℂ] ℂ :=
    { toFun := fun v ↦ v.1 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      invFun := fun z ↦ ⟨![z, 0], by simp [coordSubspaceZero]⟩
      left_inv := fun ⟨v, hv⟩ ↦ by
        rw [coordSubspaceZero, LinearMap.mem_ker, LinearMap.proj_apply] at hv
        ext i; fin_cases i <;> simp [hv]
      right_inv := fun _ ↦ rfl }
  rw [LinearEquiv.finrank_eq e, Module.finrank_self]

theorem finrank_coordSubspaceOne : Module.finrank ℂ coordSubspaceOne = 1 := by
  let e : coordSubspaceOne ≃ₗ[ℂ] ℂ :=
    { toFun := fun v ↦ v.1 1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      invFun := fun w ↦ ⟨![0, w], by simp [coordSubspaceOne]⟩
      left_inv := fun ⟨v, hv⟩ ↦ by
        rw [coordSubspaceOne, LinearMap.mem_ker, LinearMap.proj_apply] at hv
        ext i; fin_cases i <;> simp [hv]
      right_inv := fun _ ↦ rfl }
  rw [LinearEquiv.finrank_eq e, Module.finrank_self]

theorem diagReflectionGroup_mem_coordSubspace {g : GL (Fin 2) ℂ}
    (hg : g ∈ diagReflectionGroup) :
    (∀ v ∈ coordSubspaceZero, (g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v ∈ coordSubspaceZero) ∧
      (∀ v ∈ coordSubspaceOne, (g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v ∈ coordSubspaceOne) := by
  obtain ⟨a, rfl⟩ := exists_glDiagonal_of_mem_diagReflectionGroup hg
  refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
  · rw [coordSubspaceZero, LinearMap.mem_ker, LinearMap.proj_apply] at hv ⊢
    simp [coe_glDiagonal, Matrix.mulVec_diagonal, hv]
  · rw [coordSubspaceOne, LinearMap.mem_ker, LinearMap.proj_apply] at hv ⊢
    simp [coe_glDiagonal, Matrix.mulVec_diagonal, hv]

/-- **Erratum 2 Witness (Section 3, lines 285 and 298)**:
1. At line 285 (`1 < r < n`): for `n = 2`, there is no natural number `r` with `1 < r ∧ r < 2`,
   whereas the non-trivial diagonal subgroup `G = Subgroup.zpowers (glDiagonal ![1, -1])` in
   `GL (Fin 2) ℂ` preserves the direct sum decomposition `ℂ² = V₀ ⊕ V₁` with `r = dim V₀ = 1`
   (`0 < 1 ∧ 1 < 2`).
2. At line 298 (`N := N(n - 1)` vs `max_{0 < r < n} N(r) N(n - r)`): for `n = 4` and any function
   `N_fn : ℕ → ℕ` with `N_fn 1 = 1`, `N_fn 2 = 3`, `N_fn 3 = 6`, we have
   `N_fn 2 * N_fn (4 - 2) = 9 > 6 = N_fn (4 - 1)`. -/
theorem erratum2_range_and_bound_witness :
    let G : Subgroup (GL (Fin 2) ℂ) := Subgroup.zpowers (glDiagonal (![1, -1] : Fin 2 → ℂˣ))
    (∀ r : ℕ, ¬ (1 < r ∧ r < 2)) ∧
    (G ≠ ⊥ ∧
      ∃ (V₀ V₁ : Submodule ℂ (Fin 2 → ℂ)),
        IsCompl V₀ V₁ ∧
        Module.finrank ℂ V₀ = 1 ∧
        Module.finrank ℂ V₁ = 1 ∧
        (0 < Module.finrank ℂ V₀ ∧ Module.finrank ℂ V₀ < 2) ∧
        ∀ g ∈ G,
          (∀ v ∈ V₀, (g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v ∈ V₀) ∧
          (∀ v ∈ V₁, (g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v ∈ V₁)) ∧
    (∀ (N_fn : ℕ → ℕ),
      N_fn 1 = 1 → N_fn 2 = 3 → N_fn 3 = 6 →
      (0 < 2 ∧ 2 < 4) ∧
      N_fn (4 - 1) < N_fn 2 * N_fn (4 - 2) ∧
      ¬ (N_fn 2 * N_fn (4 - 2) ≤ N_fn (4 - 1))) := by
  dsimp only
  change (∀ r : ℕ, ¬ (1 < r ∧ r < 2)) ∧ (diagReflectionGroup ≠ ⊥ ∧ _) ∧ _
  refine ⟨fun r ↦ by omega, ⟨diagReflectionGroup_ne_bot, coordSubspaceZero, coordSubspaceOne,
    isCompl_coordSubspace, finrank_coordSubspaceZero, finrank_coordSubspaceOne,
    by rw [finrank_coordSubspaceZero]; omega,
    fun g hg ↦ diagReflectionGroup_mem_coordSubspace hg⟩, fun N_fn _ h2 h3 ↦ ?_⟩
  have h42 : 4 - 2 = 2 := rfl
  have h41 : 4 - 1 = 3 := rfl
  rw [h42, h41, h2, h3]
  omega

end DimensionSplitAndBound

end Papers.arxiv_2305_00722
