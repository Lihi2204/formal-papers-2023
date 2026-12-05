module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sagar Saha and K. V. Krishna,
   "A Branch Group in a Class of Non-Contracting Weakly Regular Branch Groups",
   arXiv:2311.06393 (v1), https://arxiv.org/abs/2311.06393v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.GroupAction.BranchGroup.Contracting
public import PaperLib.GroupTheory.GroupAction.BranchGroup.Fractal
public import PaperLib.GroupTheory.GroupAction.BranchGroup.RegularBranch
public import Papers.arxiv_2311_06393.Abelianization
public import Papers.arxiv_2311_06393.FreeSemigroup
public import Papers.arxiv_2311_06393.NonContracting
public import Papers.arxiv_2311_06393.WeaklyBranch

/-!
# Non-Regular-Branch Property and Branch Group Structure of $G_3$

This module formalizes Corollary 4.9 and Section 5.2 (Lemma 5.7, Theorem 5.8, and Theorem 5.9) of
Sagar Saha and K. V. Krishna, *"A Branch Group in a Class of Non-Contracting Weakly Regular Branch
Groups"* (`arXiv:2311.06393v1`):

1. **Failure of regular branching over $G_d'$ (Corollary 4.9)**:
   `not_isRegularBranchOver_commutator_sahaGroup` proves that for every odd $d \ge 3$, $G_d$ is
   not a regular branch group over its commutator subgroup $G_d'$, because $G_d / G_d' \cong
   \mathbb{Z}^d$ has infinite index.
2. **Congruence subgroups $H_k \trianglelefteq G_3$ (Lemma 5.7)**:
   `sahaModSubgroup k` defines $H_k = \{g \in G_3 \mid 2^{k+1} \mid |g|_A\}$ as the kernel of the
   modulo-$2^{k+1}$ total exponent-sum homomorphism `sahaModHom k`, proving normality, index
   $[G_3 : H_k] = 2^{k+1}$, and the coset representative decomposition $g = a^i h$ with
   $0 \le i < 2^{k+1}$ (`exists_pow_a_mul_mem_sahaModSubgroup`).
3. **Rigid stabilizer decomposition $\mathrm{Rist}_{G_3}(k) = (H_k)_{3^k}$ (Theorem 5.8)**:
   `rigidSectionSubgroup_sahaGroup_three` proves $S_{G_3}(v) = H_k$ for every vertex $v$ of
   length $k \ge 1$, yielding `levelRigidStabilizer_sahaGroup_three` and the direct-product
   decomposition `levelRigidStabilizerMulEquiv_sahaModSubgroup`.
4. **Branch group property of $G_3$ (Theorem 5.9)**:
   `relIndex_levelRigidStabilizer_levelStabilizer_sahaGroup_three_le` bounds
   $[\mathrm{St}_{G_3}(k) : \mathrm{Rist}_{G_3}(k)] \le (2^{k+1})^{3^k}$ for every $k \ge 1$,
   establishing `isBranch_sahaGroup_three : TreeAut.IsBranch (sahaGroup 3)` and combining the
   branch, weakly regular branch, and non-contracting properties of $G_3$
   (`isBranch_and_isWeaklyRegularBranch_and_not_isContracting_sahaGroup_three`).
-/

@[expose] public section

namespace Papers.arxiv_2311_06393

open TreeAut
open PaperLib.TreeAut (IsContracting)
open scoped commutatorElement

/-! ### 1. Non-Regular-Branch Property Over $G_d'$ (Corollary 4.9) -/

section NonRegularBranch

/-- For odd $d \ge 3$, Saha and Krishna's group $G_d$ is not a regular branch group over its
commutator subgroup $G_d'$ (Corollary 4.9). -/
theorem not_isRegularBranchOver_commutator_sahaGroup {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d) :
    ¬ IsRegularBranchOver (sahaGroup d) ⁅sahaGroup d, sahaGroup d⁆ := by
  intro hreg
  have hfin : (⁅sahaGroup d, sahaGroup d⁆.subgroupOf (sahaGroup d)).FiniteIndex :=
    hreg.finiteIndex_subgroupOf
  have hquot_fin :
      Finite (sahaGroup d ⧸ ⁅sahaGroup d, sahaGroup d⁆.subgroupOf (sahaGroup d)) :=
    Subgroup.finite_quotient_of_finiteIndex
  have hcomm_eq : ⁅sahaGroup d, sahaGroup d⁆.subgroupOf (sahaGroup d) =
      _root_.commutator (sahaGroup d) := by
    ext x
    rw [← Subgroup.map_subtype_commutator, Subgroup.mem_subgroupOf, Subgroup.mem_map]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ Subtype.ext hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  rw [hcomm_eq] at hquot_fin
  have hinf : Infinite (Fin d → Multiplicative ℤ) :=
    @Pi.infinite_of_right (Fin d) (fun _ ↦ Multiplicative ℤ) _ ⟨⟨0, by omega⟩⟩
  exact not_finite_iff_infinite.mpr hinf
    (Finite.of_equiv _ (sahaGroupQuotCommutatorMulEquiv hd hodd).toEquiv)

end NonRegularBranch

/-! ### 2. Congruence Subgroups $H_k \trianglelefteq G_3$ (Lemma 5.7) -/

section CongruenceSubgroups

/-- Total exponent-sum homomorphism $G_3 \to \mathbb{Z} / 2^{k+1}\mathbb{Z}$ (written
multiplicatively as `Multiplicative (ZMod (2 ^ (k + 1)))`). -/
noncomputable def sahaModHom (k : ℕ) : sahaGroup 3 →* Multiplicative (ZMod (2 ^ (k + 1))) :=
  (AddMonoidHom.toMultiplicative (Int.castRingHom (ZMod (2 ^ (k + 1)))).toAddMonoidHom).comp
    (sahaGroupTotalExpSumHom (by omega) (by decide))

@[simp, grind =]
theorem sahaModHom_apply_sahaSignedEval (k : ℕ) (w : List (Fin 3 × Bool)) :
    sahaModHom k ⟨sahaSignedEval w, sahaSignedEval_mem_sahaGroup w⟩ =
      Multiplicative.ofAdd (signedTotalExpSum w : ZMod (2 ^ (k + 1))) := by
  simp [sahaModHom]

@[simp, grind =]
theorem sahaModHom_apply_sahaGen (k : ℕ) (i : Fin 3) :
    sahaModHom k ⟨sahaGen 3 i, sahaGen_mem_sahaGroup 3 i⟩ =
      Multiplicative.ofAdd (1 : ZMod (2 ^ (k + 1))) := by
  simp [sahaModHom]

/-- Surjectivity of `sahaModHom k` onto `Multiplicative (ZMod (2 ^ (k + 1)))`. -/
theorem surjective_sahaModHom (k : ℕ) : Function.Surjective (sahaModHom k) := by
  intro y
  let a₀ : sahaGroup 3 := ⟨sahaGen 3 0, sahaGen_mem_sahaGroup 3 0⟩
  refine ⟨a₀ ^ (y.toAdd).val, ?_⟩
  rw [map_pow, sahaModHom_apply_sahaGen, ← ofAdd_nsmul, nsmul_eq_mul, mul_one,
    ZMod.natCast_zmod_val, ofAdd_toAdd]

/-- The normal subgroup $H_k = \{g \in G_3 \mid 2^{k+1} \mid |g|_A\} \trianglelefteq G_3$
(for $k \ge 1$, the subgroup $H_k$ of Section 5.2). -/
noncomputable def sahaModSubgroup (k : ℕ) : Subgroup (sahaGroup 3) :=
  (sahaModHom k).ker

instance instNormalSahaModSubgroup (k : ℕ) : (sahaModSubgroup k).Normal :=
  MonoidHom.normal_ker (sahaModHom k)

/-- Membership in `sahaModSubgroup k` holds iff $2^{k+1}$ divides the total exponent sum $|g|_A$. -/
@[simp, grind =]
theorem mem_sahaModSubgroup_iff (k : ℕ) (g : sahaGroup 3) :
    g ∈ sahaModSubgroup k ↔
      (2 ^ (k + 1) : ℤ) ∣ (sahaGroupTotalExpSumHom (by omega) (by decide) g).toAdd := by
  change sahaModHom k g = 1 ↔ _
  have hiff :
      ((sahaGroupTotalExpSumHom (by omega) (by decide) g).toAdd : ZMod (2 ^ (k + 1))) = 0 ↔
        (2 ^ (k + 1) : ℤ) ∣ (sahaGroupTotalExpSumHom (by omega) (by decide) g).toAdd := by
    simpa using ZMod.intCast_zmod_eq_zero_iff_dvd
      (sahaGroupTotalExpSumHom (by omega) (by decide) g).toAdd (2 ^ (k + 1))
  simpa [sahaModHom] using hiff

/-- The commutator subgroup $G_3'$ is contained in $H_k$ for every $k \in \mathbb{N}$. -/
theorem commutator_le_sahaModSubgroup (k : ℕ) :
    _root_.commutator (sahaGroup 3) ≤ sahaModSubgroup k := by
  intro g hg
  rw [commutator_sahaGroup_eq_ker_expSumHom (by omega) (by decide), MonoidHom.mem_ker] at hg
  rw [mem_sahaModSubgroup_iff]
  have hzero : (sahaGroupTotalExpSumHom (by omega) (by decide) g).toAdd = 0 := by
    change ∑ i : Fin 3, (sahaGroupExpSumHom (by omega) (by decide) g i).toAdd = 0
    simp [hg]
  rw [hzero]
  exact dvd_zero _

/-- The quotient $G_3 / H_k$ is isomorphic to $\mathbb{Z} / 2^{k+1}\mathbb{Z}$. -/
noncomputable def sahaGroupQuotModSubgroupMulEquiv (k : ℕ) :
    (sahaGroup 3 ⧸ sahaModSubgroup k) ≃* Multiplicative (ZMod (2 ^ (k + 1))) :=
  QuotientGroup.quotientKerEquivOfSurjective (sahaModHom k) (surjective_sahaModHom k)

/-- The index $[G_3 : H_k]$ equals $2^{k+1}$. -/
theorem index_sahaModSubgroup (k : ℕ) : (sahaModSubgroup k).index = 2 ^ (k + 1) := by
  have : NeZero (2 ^ (k + 1)) := ⟨pow_ne_zero (k + 1) (by omega)⟩
  rw [Subgroup.index_eq_card,
    Nat.card_congr (sahaGroupQuotModSubgroupMulEquiv k).toEquiv,
    Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]

/-- `sahaModSubgroup k` viewed as a subgroup of `TreeAut (Fin 3)` inside `sahaGroup 3`. -/
noncomputable def sahaModTreeSubgroup (k : ℕ) : Subgroup (TreeAut (Fin 3)) :=
  (sahaModSubgroup k).map (sahaGroup 3).subtype

theorem sahaModTreeSubgroup_le (k : ℕ) : sahaModTreeSubgroup k ≤ sahaGroup 3 :=
  Subgroup.map_subtype_le (sahaModSubgroup k)

@[simp, grind =]
theorem sahaModTreeSubgroup_subgroupOf (k : ℕ) :
    (sahaModTreeSubgroup k).subgroupOf (sahaGroup 3) = sahaModSubgroup k := by
  ext x
  rw [Subgroup.mem_subgroupOf, sahaModTreeSubgroup, Subgroup.mem_map]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ Subtype.ext hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩

instance instNormalSahaModTreeSubgroupSubgroupOf (k : ℕ) :
    ((sahaModTreeSubgroup k).subgroupOf (sahaGroup 3)).Normal := by
  rw [sahaModTreeSubgroup_subgroupOf]
  exact instNormalSahaModSubgroup k

/-- Membership characterization for `sahaModTreeSubgroup k` in `TreeAut (Fin 3)`. -/
theorem mem_sahaModTreeSubgroup_iff (k : ℕ) {g : TreeAut (Fin 3)} :
    g ∈ sahaModTreeSubgroup k ↔
      ∃ hg : g ∈ sahaGroup 3, ⟨g, hg⟩ ∈ sahaModSubgroup k := by
  simp [sahaModTreeSubgroup]

/-- Every element $g \in G_3$ can be written as $g = a^i h$ with $0 \le i < 2^{k+1}$ and
$h \in H_k$ (Lemma 5.7). -/
theorem exists_pow_a_mul_mem_sahaModSubgroup (k : ℕ) (g : sahaGroup 3) :
    ∃ (i : ℕ) (h : sahaGroup 3),
      i < 2 ^ (k + 1) ∧ h ∈ sahaModSubgroup k ∧
        g = ⟨sahaGen 3 0, sahaGen_mem_sahaGroup 3 0⟩ ^ i * h := by
  let a₀ : sahaGroup 3 := ⟨sahaGen 3 0, sahaGen_mem_sahaGroup 3 0⟩
  let i : ℕ := ((sahaModHom k g).toAdd).val
  have hi_lt : i < 2 ^ (k + 1) := ZMod.val_lt _
  refine ⟨i, (a₀ ^ i)⁻¹ * g, hi_lt, ?_, (mul_inv_cancel_left (a₀ ^ i) g).symm⟩
  change sahaModHom k ((a₀ ^ i)⁻¹ * g) = 1
  rw [map_mul, map_inv, map_pow, sahaModHom_apply_sahaGen, ← ofAdd_nsmul, nsmul_eq_mul, mul_one,
    ZMod.natCast_zmod_val, ofAdd_toAdd, inv_mul_cancel]

end CongruenceSubgroups

/-! ### 3. Rigid Section Subgroups and Level Rigid Stabilizers of $G_3$ (Theorem 5.8) -/

section RigidSectionSubgroups

private theorem treeAut_ext_firstLevel {X : Type*} {g h : TreeAut X}
    (hperm : g.firstLevelPerm = h.firstLevelPerm)
    (hsec : ∀ x : X, g.restrictLetter x = h.restrictLetter x) : g = h := by
  rw [← wreathMk_firstLevelPerm_restrictLetter g, ← wreathMk_firstLevelPerm_restrictLetter h,
    hperm]
  congr 1
  exact funext hsec

private theorem firstLevelPerm_rigidLift_singleton {X : Type*} (a : X) (h : TreeAut X) :
    (rigidLift [a] h).firstLevelPerm = 1 := by
  classical
  ext y
  by_cases hy : y = a
  · subst hy
    have h1 := apply_singleton (rigidLift [y] h) y
    rw [rigidLift_apply_self, List.singleton_inj] at h1
    exact h1.symm
  · have hnot : ¬ [a] <+: [y] := fun hp ↦ hy (List.cons_prefix_cons.mp hp).1.symm
    have h1 := apply_singleton (rigidLift [a] h) y
    rw [rigidLift_apply_of_not_prefix hnot, List.singleton_inj] at h1
    exact h1.symm

private theorem restrictLetter_rigidLift_singleton {X : Type*} [DecidableEq X] (a : X)
    (h : TreeAut X) (y : X) :
    (rigidLift [a] h).restrictLetter y = if y = a then h else 1 := by
  by_cases hy : y = a
  · subst hy
    simp only [↓reduceIte, ← restrict_singleton]
    exact restrict_rigidLift_self [y] h
  · simp only [hy, ↓reduceIte, ← restrict_singleton]
    refine ((eq_restrict_iff (rigidLift [a] h) [y]).mpr fun w ↦ ?_).symm
    have hnot_yw : ¬ [a] <+: [y] ++ w := fun hp ↦ hy (List.cons_prefix_cons.mp hp).1.symm
    have hnot_y : ¬ [a] <+: [y] := fun hp ↦ hy (List.cons_prefix_cons.mp hp).1.symm
    rw [rigidLift_apply_of_not_prefix hnot_yw, rigidLift_apply_of_not_prefix hnot_y,
      TreeAut.one_apply]

private theorem treeAutPermCongr_rigidLift {X : Type*} (σ : Equiv.Perm X) (v : List X)
    (h : TreeAut X) :
    treeAutPermCongr σ (rigidLift v h) = rigidLift (v.map σ) (treeAutPermCongr σ h) := by
  ext1 w
  rw [treeAutPermCongr_apply]
  by_cases hp : v <+: w.map σ.symm
  · obtain ⟨u, hu⟩ := hp
    have hw : w = v.map σ ++ u.map σ := by
      have hmap := congrArg (List.map σ) hu
      rw [List.map_map, σ.self_comp_symm, List.map_id, List.map_append] at hmap
      exact hmap.symm
    rw [← hu, rigidLift_apply_append, List.map_append]
    conv_rhs => rw [hw, rigidLift_apply_append]
    rw [treeAutPermCongr_apply]
    simp only [List.map_map, σ.symm_comp_self, List.map_id]
  · have hp' : ¬ v.map σ <+: w := by
      intro hps
      apply hp
      have hmap := List.IsPrefix.map σ.symm hps
      rwa [List.map_map, σ.symm_comp_self, List.map_id] at hmap
    rw [rigidLift_apply_of_not_prefix hp, rigidLift_apply_of_not_prefix hp', List.map_map,
      σ.self_comp_symm, List.map_id]

private def fin3PermParity (σ : Equiv.Perm (Fin 3)) : ZMod 2 :=
  if σ = 1 ∨ σ = Equiv.swap 0 1 * Equiv.swap 0 2 ∨
      σ = Equiv.swap 0 2 * Equiv.swap 0 1 then 0 else 1

private theorem fin3PermParity_one : fin3PermParity 1 = 0 := by decide

private theorem fin3PermParity_swap_cycSucc_mul (i : Fin 3) (σ : Equiv.Perm (Fin 3)) :
    fin3PermParity (Equiv.swap i (cycSucc i) * σ) = fin3PermParity σ + 1 := by
  revert i σ; decide

private theorem signedTotalExpSum_mod_two_eq_fin3PermParity (w : List (Fin 3 × Bool)) :
    (signedTotalExpSum w : ZMod 2) = fin3PermParity (sahaSignedEval w).firstLevelPerm := by
  induction w with
  | nil =>
    simp [fin3PermParity_one]
  | cons p w ih =>
    rcases p with ⟨i, b⟩
    rw [signedTotalExpSum_cons, Int.cast_add, ih, sahaSignedEval_cons, firstLevelPerm_mul,
      add_comm]
    cases b with
    | true =>
      rw [sahaLiteralEval_true, firstLevelPerm_sahaGen, fin3PermParity_swap_cycSucc_mul]
      simp
    | false =>
      rw [sahaLiteralEval_false, firstLevelPerm_sahaGen_inv, fin3PermParity_swap_cycSucc_mul]
      have hneg : ((-1 : ℤ) : ZMod 2) = 1 := by decide
      simp [hneg]

private theorem two_dvd_signedTotalExpSum_of_firstLevelPerm_eq_one {w : List (Fin 3 × Bool)}
    (hperm : (sahaSignedEval w).firstLevelPerm = 1) :
    (2 : ℤ) ∣ signedTotalExpSum w := by
  have hz : (signedTotalExpSum w : ZMod 2) = 0 := by
    rw [signedTotalExpSum_mod_two_eq_fin3PermParity, hperm, fin3PermParity_one]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hz

private theorem totalExpSum_restrictLetter_zero_of_trivial_sections
    {f : TreeAut (Fin 3)} (hf : f ∈ sahaGroup 3)
    (h1 : f.restrictLetter 1 = 1) (h2 : f.restrictLetter 2 = 1) :
    (sahaGroupTotalExpSumHom (by omega) (by decide)
      ⟨f.restrictLetter 0, isSelfSimilar_sahaGroup 3 f hf [0]⟩).toAdd =
      2 * (sahaGroupTotalExpSumHom (by omega) (by decide) ⟨f, hf⟩).toAdd := by
  obtain ⟨w, hw⟩ := mem_sahaGroup_iff_exists_sahaSignedEval.mp hf
  have hw_eq : (⟨sahaSignedEval w, sahaSignedEval_mem_sahaGroup w⟩ : sahaGroup 3) = ⟨f, hf⟩ :=
    Subtype.ext hw
  have hsec_eval : ∀ x : Fin 3,
      sahaSignedEval (sahaSectionWord w x) = f.restrictLetter x := fun x ↦ by
    rw [sahaSignedEval_sahaSectionWord, hw]
  have hsum := sum_signedTotalExpSum_sahaSectionWord (by omega) w
  rw [Fin.sum_univ_three] at hsum
  have hs1 : signedTotalExpSum (sahaSectionWord w 1) = 0 := by
    rw [signedTotalExpSum_def]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    exact signedExpSum_eq_zero_of_sahaSignedEval_eq_one (by omega) (by decide)
      ((hsec_eval 1).trans h1) i
  have hs2 : signedTotalExpSum (sahaSectionWord w 2) = 0 := by
    rw [signedTotalExpSum_def]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    exact signedExpSum_eq_zero_of_sahaSignedEval_eq_one (by omega) (by decide)
      ((hsec_eval 2).trans h2) i
  have hsec0_eq : (⟨sahaSignedEval (sahaSectionWord w 0),
      sahaSignedEval_mem_sahaGroup _⟩ : sahaGroup 3) =
      ⟨f.restrictLetter 0, isSelfSimilar_sahaGroup 3 f hf [0]⟩ :=
    Subtype.ext (hsec_eval 0)
  rw [← hsec0_eq, ← hw_eq, sahaGroupTotalExpSumHom_apply_sahaSignedEval,
    sahaGroupTotalExpSumHom_apply_sahaSignedEval, toAdd_ofAdd, toAdd_ofAdd]
  omega

private theorem two_dvd_totalExpSum_of_mem_rigidVertexStabilizer_singleton_zero
    {f : TreeAut (Fin 3)} (hf : f ∈ sahaGroup 3) (hperm : f.firstLevelPerm = 1) :
    (2 : ℤ) ∣ (sahaGroupTotalExpSumHom (by omega) (by decide) ⟨f, hf⟩).toAdd := by
  obtain ⟨w, hw⟩ := mem_sahaGroup_iff_exists_sahaSignedEval.mp hf
  have hw_eq : (⟨sahaSignedEval w, sahaSignedEval_mem_sahaGroup w⟩ : sahaGroup 3) = ⟨f, hf⟩ :=
    Subtype.ext hw
  rw [← hw_eq, sahaGroupTotalExpSumHom_apply_sahaSignedEval, toAdd_ofAdd]
  exact two_dvd_signedTotalExpSum_of_firstLevelPerm_eq_one (hw.symm ▸ hperm)

private theorem commutator_le_rigidSectionSubgroup_singleton_zero :
    ⁅sahaGroup 3, sahaGroup 3⁆ ≤ rigidSectionSubgroup (sahaGroup 3) [0] :=
  (isWeaklyRegularBranchOver_commutator_sahaGroup (by omega) (by decide)).le_rigidSectionSubgroup
    [0]

private theorem mul_sq_ab_mem_rigidSectionSubgroup_singleton_zero :
    (sahaGen 3 0 * sahaGen 3 1) ^ 2 ∈ rigidSectionSubgroup (sahaGroup 3) [0] := by
  let a := sahaGen 3 0
  let b := sahaGen 3 1
  let c := sahaGen 3 2
  let u := a * b * a⁻¹ * sahaXi3
  have hu_perm : u.firstLevelPerm = Equiv.swap 1 2 := by
    dsimp only [u, a, b]
    rw [firstLevelPerm_mul, firstLevelPerm_mul, firstLevelPerm_mul, firstLevelPerm_inv,
      firstLevelPerm_sahaGen, firstLevelPerm_sahaGen, firstLevelPerm_sahaXi3]
    decide
  have hu_sec : ∀ x : Fin 3, u.restrictLetter x = if x = 0 then b * c else 1 := by
    intro x
    dsimp only [u, a, b, c]
    have hcyc0 : cycSucc (0 : Fin 3) = 1 := by decide
    have hcyc1 : cycSucc (1 : Fin 3) = 2 := by decide
    have hsw01_0 : (Equiv.swap (0 : Fin 3) 1) 0 = 1 := by decide
    have hsw01_1 : (Equiv.swap (0 : Fin 3) 1) 1 = 0 := by decide
    have hsw01_2 : (Equiv.swap (0 : Fin 3) 1) 2 = 2 := by decide
    have hsw02_0 : (Equiv.swap (0 : Fin 3) 2) 0 = 2 := by decide
    have hsw02_1 : (Equiv.swap (0 : Fin 3) 2) 1 = 1 := by decide
    have hsw02_2 : (Equiv.swap (0 : Fin 3) 2) 2 = 0 := by decide
    have hsw12_0 : (Equiv.swap (1 : Fin 3) 2) 0 = 0 := by decide
    have hsw12_1 : (Equiv.swap (1 : Fin 3) 2) 1 = 2 := by decide
    have hsw12_2 : (Equiv.swap (1 : Fin 3) 2) 2 = 1 := by decide
    rw [restrictLetter_mul, restrictLetter_mul, restrictLetter_mul, restrictLetter_inv,
      firstLevelPerm_inv, firstLevelPerm_sahaGen, firstLevelPerm_sahaGen, Equiv.swap_inv,
      restrictLetter_sahaGen, restrictLetter_sahaGen, restrictLetter_sahaXi3, mul_one]
    fin_cases x <;>
      simp [firstLevelPerm_sahaXi3, hcyc0, hcyc1, hsw01_0, hsw01_1, hsw01_2, hsw02_0, hsw02_1,
        hsw02_2, hsw12_0, hsw12_1, hsw12_2]
  have hu2_mem : u ^ 2 ∈ sahaGroup 3 :=
    (sahaGroup 3).pow_mem
      ((sahaGroup 3).mul_mem
        ((sahaGroup 3).mul_mem
          ((sahaGroup 3).mul_mem (sahaGen_mem_sahaGroup 3 0) (sahaGen_mem_sahaGroup 3 1))
          ((sahaGroup 3).inv_mem (sahaGen_mem_sahaGroup 3 0)))
        sahaXi3_mem_sahaGroup) 2
  have hu2_eq : u ^ 2 = rigidLift [0] ((b * c) ^ 2) := by
    have hsw0 : (Equiv.swap (1 : Fin 3) 2) 0 = 0 := by decide
    have hsw1 : (Equiv.swap (1 : Fin 3) 2) 1 = 2 := by decide
    have hsw2 : (Equiv.swap (1 : Fin 3) 2) 2 = 1 := by decide
    refine treeAut_ext_firstLevel ?_ fun x ↦ ?_
    · rw [sq, firstLevelPerm_mul, hu_perm, firstLevelPerm_rigidLift_singleton]
      decide
    · rw [sq, restrictLetter_mul, hu_perm, hu_sec, hu_sec, restrictLetter_rigidLift_singleton]
      fin_cases x <;> simp [sq, hsw0, hsw1, hsw2]
  rw [hu2_eq] at hu2_mem
  let σ := cycShiftEquiv 3
  have h1 : treeAutPermCongr σ (rigidLift [0] ((b * c) ^ 2)) ∈ sahaGroup 3 := by
    rw [← map_treeAutPermCongr_cycShiftEquiv_sahaGroup 3]
    exact ⟨_, hu2_mem, rfl⟩
  have h2 : treeAutPermCongr σ
      (treeAutPermCongr σ (rigidLift [0] ((b * c) ^ 2))) ∈ sahaGroup 3 := by
    rw [← map_treeAutPermCongr_cycShiftEquiv_sahaGroup 3]
    exact ⟨_, h1, rfl⟩
  have h2_eq : treeAutPermCongr σ (treeAutPermCongr σ (rigidLift [0] ((b * c) ^ 2))) =
      rigidLift [2] ((a * b) ^ 2) := by
    have hσ0 : σ (σ 0) = (2 : Fin 3) := by decide
    have hcyc1 : cycSucc (cycSucc (1 : Fin 3)) = 0 := by decide
    have hcyc2 : cycSucc (cycSucc (2 : Fin 3)) = 1 := by decide
    dsimp only [a, b, c]
    rw [treeAutPermCongr_rigidLift, treeAutPermCongr_rigidLift, map_pow, map_pow, map_mul, map_mul,
      treeAutPermCongr_cycShiftEquiv_sahaGen, treeAutPermCongr_cycShiftEquiv_sahaGen,
      treeAutPermCongr_cycShiftEquiv_sahaGen, treeAutPermCongr_cycShiftEquiv_sahaGen,
      List.map_cons, List.map_cons, List.map_nil, List.map_nil, hσ0, hcyc1, hcyc2]
  rw [h2_eq] at h2
  have hc_mem : c ∈ sahaGroup 3 := sahaGen_mem_sahaGroup 3 2
  have hconj_mem : c * rigidLift [2] ((a * b) ^ 2) * c⁻¹ ∈ sahaGroup 3 :=
    (sahaGroup 3).mul_mem ((sahaGroup 3).mul_mem hc_mem h2) ((sahaGroup 3).inv_mem hc_mem)
  have hc_app : c ([2] : List (Fin 3)) = [0] := by
    dsimp only [c]
    rw [apply_singleton, firstLevelPerm_sahaGen]
    decide
  have hc_sec : c.restrict [2] = c := by
    dsimp only [c]
    rw [restrict_singleton, restrictLetter_sahaGen_self]
  have hconj_eq : c * rigidLift [2] ((a * b) ^ 2) * c⁻¹ =
      rigidLift [0] (c * (a * b) ^ 2 * c⁻¹) := by
    rw [conj_rigidLift, hc_app, hc_sec]
  rw [hconj_eq] at hconj_mem
  have hcab_K : c * (a * b) ^ 2 * c⁻¹ ∈ rigidSectionSubgroup (sahaGroup 3) [0] := by
    rw [rigidSectionSubgroup_eq_comap, Subgroup.mem_comap]
    exact hconj_mem
  have hab2_G : (a * b) ^ 2 ∈ sahaGroup 3 :=
    (sahaGroup 3).pow_mem
      ((sahaGroup 3).mul_mem (sahaGen_mem_sahaGroup 3 0) (sahaGen_mem_sahaGroup 3 1)) 2
  have hcomm_mem : ⁅c, (a * b) ^ 2⁆ ∈ ⁅sahaGroup 3, sahaGroup 3⁆ :=
    Subgroup.commutator_mem_commutator hc_mem hab2_G
  have hcomm_K : ⁅c, (a * b) ^ 2⁆ ∈ rigidSectionSubgroup (sahaGroup 3) [0] :=
    commutator_le_rigidSectionSubgroup_singleton_zero hcomm_mem
  have heq : (a * b) ^ 2 = ⁅c, (a * b) ^ 2⁆⁻¹ * (c * (a * b) ^ 2 * c⁻¹) := by
    simp only [commutatorElement_def]
    group
  exact heq ▸ (rigidSectionSubgroup (sahaGroup 3) [0]).mul_mem
    ((rigidSectionSubgroup (sahaGroup 3) [0]).inv_mem hcomm_K) hcab_K

/-- The element $c^{-1} b^{-1} a c \xi \in G_3$ used in the base case $k = 1$ of Theorem 5.8
(`main.tex`, line 582). -/
noncomputable def sahaConjXi3 : TreeAut (Fin 3) :=
  (sahaGen 3 2)⁻¹ * (sahaGen 3 1)⁻¹ * sahaGen 3 0 * sahaGen 3 2 * sahaXi3

private theorem sahaConjXi3_mem_sahaGroup : sahaConjXi3 ∈ sahaGroup 3 :=
  (sahaGroup 3).mul_mem
    ((sahaGroup 3).mul_mem
      ((sahaGroup 3).mul_mem
        ((sahaGroup 3).mul_mem ((sahaGroup 3).inv_mem (sahaGen_mem_sahaGroup 3 2))
          ((sahaGroup 3).inv_mem (sahaGen_mem_sahaGroup 3 1)))
        (sahaGen_mem_sahaGroup 3 0))
      (sahaGen_mem_sahaGroup 3 2))
    sahaXi3_mem_sahaGroup

/-- First-level wreath decomposition of `sahaConjXi3 = c⁻¹ * b⁻¹ * a * c * ξ` in $G_3$:
$c^{-1} b^{-1} a c \xi = (a^{-1} c^{-1} a c,\, b^{-1} a,\, c^{-1} b)$. -/
theorem wreath_sahaConjXi3 :
    sahaConjXi3.firstLevelPerm = 1 ∧
      ∀ x : Fin 3,
        sahaConjXi3.restrictLetter x =
          if x = 0 then
            (sahaGen 3 0)⁻¹ * (sahaGen 3 2)⁻¹ * sahaGen 3 0 * sahaGen 3 2
          else if x = 1 then (sahaGen 3 1)⁻¹ * sahaGen 3 0
          else (sahaGen 3 2)⁻¹ * sahaGen 3 1 := by
  have hcyc0 : cycSucc (0 : Fin 3) = 1 := by decide
  have hcyc1 : cycSucc (1 : Fin 3) = 2 := by decide
  have hcyc2 : cycSucc (2 : Fin 3) = 0 := by decide
  have hsw01_0 : (Equiv.swap (0 : Fin 3) 1) 0 = 1 := by decide
  have hsw01_1 : (Equiv.swap (0 : Fin 3) 1) 1 = 0 := by decide
  have hsw01_2 : (Equiv.swap (0 : Fin 3) 1) 2 = 2 := by decide
  have hsw12_0 : (Equiv.swap (1 : Fin 3) 2) 0 = 0 := by decide
  have hsw12_1 : (Equiv.swap (1 : Fin 3) 2) 1 = 2 := by decide
  have hsw12_2 : (Equiv.swap (1 : Fin 3) 2) 2 = 1 := by decide
  have hsw20_0 : (Equiv.swap (2 : Fin 3) 0) 0 = 2 := by decide
  have hsw20_1 : (Equiv.swap (2 : Fin 3) 0) 1 = 1 := by decide
  have hsw20_2 : (Equiv.swap (2 : Fin 3) 0) 2 = 0 := by decide
  refine ⟨?_, fun x ↦ ?_⟩
  · dsimp only [sahaConjXi3]
    rw [firstLevelPerm_mul, firstLevelPerm_mul, firstLevelPerm_mul, firstLevelPerm_mul,
      firstLevelPerm_inv, firstLevelPerm_inv, firstLevelPerm_sahaGen, firstLevelPerm_sahaGen,
      firstLevelPerm_sahaGen, firstLevelPerm_sahaXi3]
    decide
  · dsimp only [sahaConjXi3]
    rw [restrictLetter_mul, restrictLetter_mul, restrictLetter_mul, restrictLetter_mul,
      restrictLetter_inv, restrictLetter_inv, firstLevelPerm_inv, firstLevelPerm_inv,
      firstLevelPerm_sahaGen, firstLevelPerm_sahaGen, firstLevelPerm_sahaGen,
      firstLevelPerm_sahaXi3, Equiv.swap_inv, restrictLetter_sahaGen,
      restrictLetter_sahaGen, restrictLetter_sahaGen, restrictLetter_sahaXi3, mul_one]
    fin_cases x <;>
      simp [restrictLetter_sahaGen_self, Equiv.swap_apply_of_ne_of_ne, hcyc0, hcyc1, hcyc2,
        mul_assoc]

/-- Counterexample to the intermediate identity $c^{-1} b^{-1} a c \xi = (c^{-1} a, e, e)$ in
`main.tex`, line 582 (`arXiv:2311.06393v1`): in $G_3$,
`sahaConjXi3` has non-trivial sections at coordinates $1$ and $2$ and is not equal to
`rigidLift [0] ((sahaGen 3 2)⁻¹ * sahaGen 3 0)`. -/
theorem sahaConjXi3_ne_rigidLift_zero :
    sahaConjXi3 ≠ rigidLift [0] ((sahaGen 3 2)⁻¹ * sahaGen 3 0) := by
  intro h
  have h1 := congrArg (fun g ↦ g.restrictLetter (1 : Fin 3)) h
  rw [wreath_sahaConjXi3.2 1, restrictLetter_rigidLift_singleton] at h1
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero] at h1
  have heq : sahaGen 3 0 = sahaGen 3 1 := (inv_mul_eq_one.mp h1).symm
  have hp := congrArg (fun g ↦ g.firstLevelPerm 0) heq
  rw [firstLevelPerm_sahaGen, firstLevelPerm_sahaGen] at hp
  revert hp; decide

private noncomputable def sahaConjSeed3 : TreeAut (Fin 3) :=
  (sahaGen 3 0)⁻¹ * sahaGen 3 2 *
    (sahaGen 3 0 * (sahaGen 3 1)⁻¹ *
      ((sahaGen 3 0)⁻¹ * (sahaGen 3 2)⁻¹ * sahaGen 3 0 * sahaGen 3 2)⁻¹)

private theorem sahaConjSeed3_mem_rigidSectionSubgroup_singleton_zero :
    sahaConjSeed3 ∈ rigidSectionSubgroup (sahaGroup 3) [0] := by
  let a := sahaGen 3 0
  let b := sahaGen 3 1
  let c := sahaGen 3 2
  let v := sahaConjXi3
  have hv_perm : v.firstLevelPerm = 1 := wreath_sahaConjXi3.1
  have hv_sec : ∀ x : Fin 3,
      v.restrictLetter x =
        if x = 0 then a⁻¹ * c⁻¹ * a * c else if x = 1 then b⁻¹ * a else c⁻¹ * b :=
    wreath_sahaConjXi3.2
  have hv_mem : v ∈ sahaGroup 3 := sahaConjXi3_mem_sahaGroup
  let σ := cycShiftEquiv 3
  let v₂ := treeAutPermCongr σ (treeAutPermCongr σ v)
  have hv₂_mem : v₂ ∈ sahaGroup 3 := by
    have hv₁_mem : treeAutPermCongr σ v ∈ sahaGroup 3 := by
      rw [← map_treeAutPermCongr_cycShiftEquiv_sahaGroup 3]
      exact ⟨v, hv_mem, rfl⟩
    rw [← map_treeAutPermCongr_cycShiftEquiv_sahaGroup 3]
    exact ⟨_, hv₁_mem, rfl⟩
  have hv₂_perm : v₂.firstLevelPerm = 1 := by
    dsimp only [v₂]
    simp [firstLevelPerm_treeAutPermCongr, hv_perm]
  have hv₂_sec : ∀ x : Fin 3,
      v₂.restrictLetter x =
        if x = 0 then a⁻¹ * c else if x = 1 then b⁻¹ * a else c⁻¹ * b⁻¹ * c * b := by
    intro x
    have hpred0 : cycPred (cycPred (0 : Fin 3)) = 1 := by decide
    have hpred1 : cycPred (cycPred (1 : Fin 3)) = 2 := by decide
    have hpred2 : cycPred (cycPred (2 : Fin 3)) = 0 := by decide
    have hcyc0' : cycSucc (cycSucc (0 : Fin 3)) = 2 := by decide
    have hcyc1' : cycSucc (cycSucc (1 : Fin 3)) = 0 := by decide
    have hcyc2' : cycSucc (cycSucc (2 : Fin 3)) = 1 := by decide
    dsimp only [v₂, σ]
    rw [restrictLetter_treeAutPermCongr, restrictLetter_treeAutPermCongr, hv_sec]
    fin_cases x <;>
      simp [a, b, c, hpred0, hpred1, hpred2, hcyc0', hcyc1', hcyc2']
  let w := (a * v * a⁻¹) * v⁻¹
  have hw_mem : w ∈ sahaGroup 3 :=
    (sahaGroup 3).mul_mem
      ((sahaGroup 3).mul_mem
        ((sahaGroup 3).mul_mem (sahaGen_mem_sahaGroup 3 0) hv_mem)
        ((sahaGroup 3).inv_mem (sahaGen_mem_sahaGroup 3 0)))
      ((sahaGroup 3).inv_mem hv_mem)
  have hw_perm : w.firstLevelPerm = 1 := by
    dsimp only [w, a]
    rw [firstLevelPerm_mul, firstLevelPerm_mul, firstLevelPerm_mul, firstLevelPerm_inv,
      firstLevelPerm_inv, hv_perm, mul_one, mul_inv_cancel, inv_one, mul_one]
  have hw_sec : ∀ x : Fin 3,
      w.restrictLetter x =
        if x = 0 then a * b⁻¹ * (a⁻¹ * c⁻¹ * a * c)⁻¹
        else if x = 1 then a * (a⁻¹ * c⁻¹ * a * c) * a⁻¹ * (b⁻¹ * a)⁻¹
        else 1 := by
    intro x
    have hv_inv_perm : v⁻¹.firstLevelPerm = 1 := by rw [firstLevelPerm_inv, hv_perm, inv_one]
    have hcyc0 : cycSucc (0 : Fin 3) = 1 := by decide
    have hsw01_0 : (Equiv.swap (0 : Fin 3) 1) 0 = 1 := by decide
    have hsw01_1 : (Equiv.swap (0 : Fin 3) 1) 1 = 0 := by decide
    have hsw01_2 : (Equiv.swap (0 : Fin 3) 1) 2 = 2 := by decide
    dsimp only [w, a, b]
    rw [restrictLetter_mul, restrictLetter_mul, restrictLetter_mul, restrictLetter_inv,
      restrictLetter_inv, hv_inv_perm, Equiv.Perm.one_apply, firstLevelPerm_inv,
      firstLevelPerm_sahaGen, Equiv.swap_inv, hv_perm, Equiv.Perm.one_apply,
      restrictLetter_sahaGen, hv_sec]
    fin_cases x <;>
      simp [a, b, c, hv_sec, hcyc0, hsw01_0, hsw01_1, hsw01_2, mul_inv_cancel_left, mul_assoc]
  let r₁ := (b⁻¹ * a * (a * (a⁻¹ * c⁻¹ * a * c) * a⁻¹ * (b⁻¹ * a)⁻¹))⁻¹
  let r₂ := (c⁻¹ * b⁻¹ * c * b)⁻¹
  have hr₁_G : r₁ ∈ sahaGroup 3 := by
    dsimp only [r₁, a, b, c]
    have haG := sahaGen_mem_sahaGroup 3 0
    have hbG := sahaGen_mem_sahaGroup 3 1
    have hcG := sahaGen_mem_sahaGroup 3 2
    exact (sahaGroup 3).inv_mem ((sahaGroup 3).mul_mem
      ((sahaGroup 3).mul_mem ((sahaGroup 3).inv_mem hbG) haG)
      ((sahaGroup 3).mul_mem
        ((sahaGroup 3).mul_mem ((sahaGroup 3).mul_mem haG
          ((sahaGroup 3).mul_mem ((sahaGroup 3).mul_mem ((sahaGroup 3).mul_mem
            ((sahaGroup 3).inv_mem haG) ((sahaGroup 3).inv_mem hcG)) haG) hcG))
          ((sahaGroup 3).inv_mem haG))
        ((sahaGroup 3).inv_mem ((sahaGroup 3).mul_mem ((sahaGroup 3).inv_mem hbG) haG))))
  have hr₁_comm : r₁ ∈ ⁅sahaGroup 3, sahaGroup 3⁆ := by
    rw [← Subgroup.map_subtype_commutator]
    refine ⟨⟨r₁, hr₁_G⟩, ?_, rfl⟩
    rw [SetLike.mem_coe, mem_commutator_sahaGroup_iff_expSumHom (by omega) (by decide)]
    let a' : sahaGroup 3 := ⟨sahaGen 3 0, sahaGen_mem_sahaGroup 3 0⟩
    let b' : sahaGroup 3 := ⟨sahaGen 3 1, sahaGen_mem_sahaGroup 3 1⟩
    let c' : sahaGroup 3 := ⟨sahaGen 3 2, sahaGen_mem_sahaGroup 3 2⟩
    have hsub : (⟨r₁, hr₁_G⟩ : sahaGroup 3) =
        (b'⁻¹ * a' * (a' * (a'⁻¹ * c'⁻¹ * a' * c') * a'⁻¹ * (b'⁻¹ * a')⁻¹))⁻¹ := Subtype.ext rfl
    intro i
    rw [hsub]
    apply Multiplicative.toAdd.injective
    simp only [map_mul, map_inv, Pi.mul_apply, Pi.inv_apply, toAdd_mul, toAdd_inv, toAdd_one]
    fin_cases i <;> simp [a', b', c', sahaGroupExpSumHom_apply_sahaGen]
  have hr₂_comm : r₂ ∈ ⁅sahaGroup 3, sahaGroup 3⁆ := by
    have heq : r₂ = ⁅c⁻¹, b⁻¹⁆⁻¹ := by simp [r₂, commutatorElement_def, mul_assoc]
    rw [heq]
    exact (⁅sahaGroup 3, sahaGroup 3⁆).inv_mem
      (Subgroup.commutator_mem_commutator
        ((sahaGroup 3).inv_mem (sahaGen_mem_sahaGroup 3 2))
        ((sahaGroup 3).inv_mem (sahaGen_mem_sahaGroup 3 1)))
  let corr : TreeAut (Fin 3) :=
    wreathMk 1 (fun x : Fin 3 ↦ if x = 0 then 1 else if x = 1 then r₁ else r₂)
  have hcorr_mem : corr ∈ sahaGroup 3 := by
    apply Subgroup.commutator_le_self (sahaGroup 3)
    apply branchingProduct_commutator_sahaGroup_le (by omega) (by decide)
    rw [mem_branchingProduct_iff_firstLevelPerm]
    refine ⟨firstLevelPerm_wreathMk _ _, fun x ↦ ?_⟩
    rw [restrictLetter_wreathMk]
    fin_cases x
    · exact (⁅sahaGroup 3, sahaGroup 3⁆).one_mem
    · exact hr₁_comm
    · exact hr₂_comm
  have htot_eq : v₂ * w * corr = rigidLift [0] sahaConjSeed3 := by
    refine treeAut_ext_firstLevel ?_ fun x ↦ ?_
    · rw [firstLevelPerm_mul, firstLevelPerm_mul, hv₂_perm, hw_perm,
        firstLevelPerm_wreathMk, firstLevelPerm_rigidLift_singleton, mul_one, mul_one]
    · rw [restrictLetter_mul, restrictLetter_mul, firstLevelPerm_wreathMk, Equiv.Perm.one_apply,
        hw_perm, Equiv.Perm.one_apply, restrictLetter_wreathMk, hv₂_sec, hw_sec,
        restrictLetter_rigidLift_singleton]
      fin_cases x
      · dsimp only
        simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte]
        dsimp only [sahaConjSeed3, a, b, c]
        rw [mul_one]
      · dsimp only
        simp only [Fin.mk_one, Fin.isValue, ↓reduceIte, one_ne_zero]
        dsimp only [r₁]
        exact mul_inv_cancel _
      · dsimp only
        simp only [Fin.reduceFinMk, Fin.isValue, ↓reduceIte, Fin.reduceEq]
        dsimp only [r₂]
        rw [mul_one]
        exact mul_inv_cancel _
  rw [rigidSectionSubgroup_eq_comap, Subgroup.mem_comap, ← htot_eq]
  exact (sahaGroup 3).mul_mem ((sahaGroup 3).mul_mem hv₂_mem hw_mem) hcorr_mem

private theorem b_mul_inv_c_mem_rigidSectionSubgroup_singleton_zero :
    sahaGen 3 1 * (sahaGen 3 2)⁻¹ ∈ rigidSectionSubgroup (sahaGroup 3) [0] := by
  let b := sahaGen 3 1
  let c := sahaGen 3 2
  have hs₀_mem : sahaConjSeed3 ∈ rigidSectionSubgroup (sahaGroup 3) [0] :=
    sahaConjSeed3_mem_rigidSectionSubgroup_singleton_zero
  have hs₀_G : sahaConjSeed3 ∈ sahaGroup 3 :=
    (isSelfSimilar_sahaGroup 3).rigidSectionSubgroup_le [0] hs₀_mem
  have hprod_G : (b * c⁻¹) * sahaConjSeed3 ∈ sahaGroup 3 :=
    (sahaGroup 3).mul_mem
      ((sahaGroup 3).mul_mem (sahaGen_mem_sahaGroup 3 1)
        ((sahaGroup 3).inv_mem (sahaGen_mem_sahaGroup 3 2)))
      hs₀_G
  have hprod_comm : (b * c⁻¹) * sahaConjSeed3 ∈ ⁅sahaGroup 3, sahaGroup 3⁆ := by
    rw [← Subgroup.map_subtype_commutator]
    refine ⟨⟨_, hprod_G⟩, ?_, rfl⟩
    rw [SetLike.mem_coe, mem_commutator_sahaGroup_iff_expSumHom (by omega) (by decide)]
    let a' : sahaGroup 3 := ⟨sahaGen 3 0, sahaGen_mem_sahaGroup 3 0⟩
    let b' : sahaGroup 3 := ⟨sahaGen 3 1, sahaGen_mem_sahaGroup 3 1⟩
    let c' : sahaGroup 3 := ⟨sahaGen 3 2, sahaGen_mem_sahaGroup 3 2⟩
    have hsub : (⟨_, hprod_G⟩ : sahaGroup 3) =
        (b' * c'⁻¹) * (a'⁻¹ * c' * (a' * b'⁻¹ * (a'⁻¹ * c'⁻¹ * a' * c')⁻¹)) :=
      Subtype.ext (by dsimp only [b', c', a', b, c, sahaConjSeed3]; rfl)
    intro i
    rw [hsub]
    apply Multiplicative.toAdd.injective
    simp only [map_mul, map_inv, Pi.mul_apply, Pi.inv_apply, toAdd_mul, toAdd_inv, toAdd_one]
    fin_cases i <;> simp [a', b', c', sahaGroupExpSumHom_apply_sahaGen]
  have hprod_K : (b * c⁻¹) * sahaConjSeed3 ∈ rigidSectionSubgroup (sahaGroup 3) [0] :=
    commutator_le_rigidSectionSubgroup_singleton_zero hprod_comm
  have heq : b * c⁻¹ = ((b * c⁻¹) * sahaConjSeed3) * sahaConjSeed3⁻¹ := by group
  rw [heq]
  exact (rigidSectionSubgroup (sahaGroup 3) [0]).mul_mem hprod_K
    ((rigidSectionSubgroup (sahaGroup 3) [0]).inv_mem hs₀_mem)

private theorem inv_c_mul_a_mem_rigidSectionSubgroup_singleton_zero :
    (sahaGen 3 2)⁻¹ * sahaGen 3 0 ∈ rigidSectionSubgroup (sahaGroup 3) [0] := by
  let σ := cycShiftEquiv 3
  have h0 : rigidLift [0] (sahaGen 3 1 * (sahaGen 3 2)⁻¹) ∈ sahaGroup 3 :=
    Subgroup.mem_comap.mp ((SetLike.ext_iff.mp (rigidSectionSubgroup_eq_comap (sahaGroup 3) [0])
      (sahaGen 3 1 * (sahaGen 3 2)⁻¹)).mp b_mul_inv_c_mem_rigidSectionSubgroup_singleton_zero)
  have h1 : treeAutPermCongr σ (rigidLift [0] (sahaGen 3 1 * (sahaGen 3 2)⁻¹)) ∈ sahaGroup 3 := by
    rw [← map_treeAutPermCongr_cycShiftEquiv_sahaGroup 3]
    exact ⟨_, h0, rfl⟩
  have h2 : treeAutPermCongr σ
      (treeAutPermCongr σ (rigidLift [0] (sahaGen 3 1 * (sahaGen 3 2)⁻¹))) ∈ sahaGroup 3 := by
    rw [← map_treeAutPermCongr_cycShiftEquiv_sahaGroup 3]
    exact ⟨_, h1, rfl⟩
  have h2_eq : treeAutPermCongr σ
      (treeAutPermCongr σ (rigidLift [0] (sahaGen 3 1 * (sahaGen 3 2)⁻¹))) =
      rigidLift [2] (sahaGen 3 0 * (sahaGen 3 1)⁻¹) := by
    have hσ0 : σ (σ 0) = (2 : Fin 3) := by decide
    have hcyc1 : cycSucc (cycSucc (1 : Fin 3)) = 0 := by decide
    have hcyc2 : cycSucc (cycSucc (2 : Fin 3)) = 1 := by decide
    simp only [σ, treeAutPermCongr_rigidLift, map_mul, map_inv,
      treeAutPermCongr_cycShiftEquiv_sahaGen, List.map_cons, List.map_nil, hσ0, hcyc1, hcyc2]
  rw [h2_eq] at h2
  have hc_mem : sahaGen 3 2 ∈ sahaGroup 3 := sahaGen_mem_sahaGroup 3 2
  have hconj_mem : sahaGen 3 2 * rigidLift [2] (sahaGen 3 0 * (sahaGen 3 1)⁻¹) *
      (sahaGen 3 2)⁻¹ ∈ sahaGroup 3 :=
    (sahaGroup 3).mul_mem ((sahaGroup 3).mul_mem hc_mem h2) ((sahaGroup 3).inv_mem hc_mem)
  have hc_app : sahaGen 3 2 ([2] : List (Fin 3)) = [0] := by
    rw [apply_singleton, firstLevelPerm_sahaGen]
    decide
  have hc_sec : (sahaGen 3 2).restrict [2] = sahaGen 3 2 := by
    rw [restrict_singleton, restrictLetter_sahaGen_self]
  have hconj_eq : sahaGen 3 2 * rigidLift [2] (sahaGen 3 0 * (sahaGen 3 1)⁻¹) * (sahaGen 3 2)⁻¹ =
      rigidLift [0] (sahaGen 3 2 * sahaGen 3 0 * (sahaGen 3 1)⁻¹ * (sahaGen 3 2)⁻¹) := by
    rw [conj_rigidLift, hc_app, hc_sec]
    simp only [mul_assoc]
  rw [hconj_eq] at hconj_mem
  have h1' : treeAutPermCongr σ
      (rigidLift [0] (sahaGen 3 2 * sahaGen 3 0 * (sahaGen 3 1)⁻¹ * (sahaGen 3 2)⁻¹)) ∈
      sahaGroup 3 := by
    rw [← map_treeAutPermCongr_cycShiftEquiv_sahaGroup 3]
    exact ⟨_, hconj_mem, rfl⟩
  have h2' : treeAutPermCongr σ (treeAutPermCongr σ
      (rigidLift [0] (sahaGen 3 2 * sahaGen 3 0 * (sahaGen 3 1)⁻¹ * (sahaGen 3 2)⁻¹))) ∈
      sahaGroup 3 := by
    rw [← map_treeAutPermCongr_cycShiftEquiv_sahaGroup 3]
    exact ⟨_, h1', rfl⟩
  have h2'_eq : treeAutPermCongr σ (treeAutPermCongr σ
      (rigidLift [0] (sahaGen 3 2 * sahaGen 3 0 * (sahaGen 3 1)⁻¹ * (sahaGen 3 2)⁻¹))) =
      rigidLift [2] (sahaGen 3 1 * sahaGen 3 2 * (sahaGen 3 0)⁻¹ * (sahaGen 3 1)⁻¹) := by
    have hσ0 : σ (σ 0) = (2 : Fin 3) := by decide
    have hcyc0 : cycSucc (cycSucc (0 : Fin 3)) = 2 := by decide
    have hcyc1 : cycSucc (cycSucc (1 : Fin 3)) = 0 := by decide
    have hcyc2 : cycSucc (cycSucc (2 : Fin 3)) = 1 := by decide
    simp only [σ, treeAutPermCongr_rigidLift, map_mul, map_inv,
      treeAutPermCongr_cycShiftEquiv_sahaGen, List.map_cons, List.map_nil, hσ0, hcyc0, hcyc1,
      hcyc2]
  rw [h2'_eq] at h2'
  have hconj2_mem : sahaGen 3 2 *
      rigidLift [2] (sahaGen 3 1 * sahaGen 3 2 * (sahaGen 3 0)⁻¹ * (sahaGen 3 1)⁻¹) *
      (sahaGen 3 2)⁻¹ ∈ sahaGroup 3 :=
    (sahaGroup 3).mul_mem ((sahaGroup 3).mul_mem hc_mem h2') ((sahaGroup 3).inv_mem hc_mem)
  have hconj2_eq : sahaGen 3 2 *
      rigidLift [2] (sahaGen 3 1 * sahaGen 3 2 * (sahaGen 3 0)⁻¹ * (sahaGen 3 1)⁻¹) *
      (sahaGen 3 2)⁻¹ =
      rigidLift [0] (sahaGen 3 2 * sahaGen 3 1 * sahaGen 3 2 * (sahaGen 3 0)⁻¹ *
        (sahaGen 3 1)⁻¹ * (sahaGen 3 2)⁻¹) := by
    rw [conj_rigidLift, hc_app, hc_sec]
    simp only [mul_assoc]
  rw [hconj2_eq] at hconj2_mem
  have hconj2_K : sahaGen 3 2 * sahaGen 3 1 * sahaGen 3 2 * (sahaGen 3 0)⁻¹ *
      (sahaGen 3 1)⁻¹ * (sahaGen 3 2)⁻¹ ∈ rigidSectionSubgroup (sahaGroup 3) [0] := by
    rw [rigidSectionSubgroup_eq_comap, Subgroup.mem_comap]
    exact hconj2_mem
  have hprod_G : ((sahaGen 3 2)⁻¹ * sahaGen 3 0) *
      (sahaGen 3 2 * sahaGen 3 1 * sahaGen 3 2 * (sahaGen 3 0)⁻¹ *
        (sahaGen 3 1)⁻¹ * (sahaGen 3 2)⁻¹) ∈ sahaGroup 3 :=
    (sahaGroup 3).mul_mem
      ((sahaGroup 3).mul_mem ((sahaGroup 3).inv_mem (sahaGen_mem_sahaGroup 3 2))
        (sahaGen_mem_sahaGroup 3 0))
      ((isSelfSimilar_sahaGroup 3).rigidSectionSubgroup_le [0] hconj2_K)
  have hprod_comm : ((sahaGen 3 2)⁻¹ * sahaGen 3 0) *
      (sahaGen 3 2 * sahaGen 3 1 * sahaGen 3 2 * (sahaGen 3 0)⁻¹ *
        (sahaGen 3 1)⁻¹ * (sahaGen 3 2)⁻¹) ∈ ⁅sahaGroup 3, sahaGroup 3⁆ := by
    rw [← Subgroup.map_subtype_commutator]
    refine ⟨⟨_, hprod_G⟩, ?_, rfl⟩
    rw [SetLike.mem_coe, mem_commutator_sahaGroup_iff_expSumHom (by omega) (by decide)]
    let a' : sahaGroup 3 := ⟨sahaGen 3 0, sahaGen_mem_sahaGroup 3 0⟩
    let b' : sahaGroup 3 := ⟨sahaGen 3 1, sahaGen_mem_sahaGroup 3 1⟩
    let c' : sahaGroup 3 := ⟨sahaGen 3 2, sahaGen_mem_sahaGroup 3 2⟩
    have hsub : (⟨_, hprod_G⟩ : sahaGroup 3) =
        (c'⁻¹ * a') * (c' * b' * c' * a'⁻¹ * b'⁻¹ * c'⁻¹) := Subtype.ext rfl
    intro i
    rw [hsub]
    apply Multiplicative.toAdd.injective
    simp only [map_mul, map_inv, Pi.mul_apply, Pi.inv_apply, toAdd_mul, toAdd_inv, toAdd_one]
    fin_cases i <;> simp [a', b', c', sahaGroupExpSumHom_apply_sahaGen]
  have hprod_K : ((sahaGen 3 2)⁻¹ * sahaGen 3 0) *
      (sahaGen 3 2 * sahaGen 3 1 * sahaGen 3 2 * (sahaGen 3 0)⁻¹ *
        (sahaGen 3 1)⁻¹ * (sahaGen 3 2)⁻¹) ∈ rigidSectionSubgroup (sahaGroup 3) [0] :=
    commutator_le_rigidSectionSubgroup_singleton_zero hprod_comm
  have heq : (sahaGen 3 2)⁻¹ * sahaGen 3 0 =
      (((sahaGen 3 2)⁻¹ * sahaGen 3 0) *
        (sahaGen 3 2 * sahaGen 3 1 * sahaGen 3 2 * (sahaGen 3 0)⁻¹ *
          (sahaGen 3 1)⁻¹ * (sahaGen 3 2)⁻¹)) *
      (sahaGen 3 2 * sahaGen 3 1 * sahaGen 3 2 * (sahaGen 3 0)⁻¹ *
        (sahaGen 3 1)⁻¹ * (sahaGen 3 2)⁻¹)⁻¹ := by group
  rw [heq]
  exact (rigidSectionSubgroup (sahaGroup 3) [0]).mul_mem hprod_K
    ((rigidSectionSubgroup (sahaGroup 3) [0]).inv_mem hconj2_K)

/-- Base case ($k = 1$) of Theorem 5.8: the rigid section subgroup $S_{G_3}([0])$ equals $H_1$. -/
theorem rigidSectionSubgroup_singleton_zero_sahaGroup_three :
    rigidSectionSubgroup (sahaGroup 3) [0] = sahaModTreeSubgroup 1 := by
  let K := rigidSectionSubgroup (sahaGroup 3) [0]
  let a := sahaGen 3 0
  let b := sahaGen 3 1
  let c := sahaGen 3 2
  have hK_le_G : K ≤ sahaGroup 3 := (isSelfSimilar_sahaGroup 3).rigidSectionSubgroup_le [0]
  refine le_antisymm ?_ ?_
  · intro h hhK
    have hhG : h ∈ sahaGroup 3 := hK_le_G hhK
    have hlift_mem : rigidLift [0] h ∈ sahaGroup 3 := by
      rwa [rigidSectionSubgroup_eq_comap, Subgroup.mem_comap] at hhK
    have hlift_perm : (rigidLift [0] h).firstLevelPerm = 1 :=
      firstLevelPerm_rigidLift_singleton 0 h
    have hlift_sec0 : (rigidLift [0] h).restrictLetter 0 = h := by
      simp only [restrictLetter_rigidLift_singleton, ↓reduceIte]
    have hlift_sec1 : (rigidLift [0] h).restrictLetter 1 = 1 := by
      rw [restrictLetter_rigidLift_singleton]; split_ifs with h10
      · exact absurd h10 (by decide)
      · rfl
    have hlift_sec2 : (rigidLift [0] h).restrictLetter 2 = 1 := by
      rw [restrictLetter_rigidLift_singleton]; split_ifs with h20
      · exact absurd h20 (by decide)
      · rfl
    rw [mem_sahaModTreeSubgroup_iff]
    refine ⟨hhG, ?_⟩
    rw [mem_sahaModSubgroup_iff]
    have htwice := totalExpSum_restrictLetter_zero_of_trivial_sections
      hlift_mem hlift_sec1 hlift_sec2
    have hsec_eq : (⟨(rigidLift [0] h).restrictLetter 0,
        isSelfSimilar_sahaGroup 3 (rigidLift [0] h) hlift_mem [0]⟩ : sahaGroup 3) = ⟨h, hhG⟩ :=
      Subtype.ext hlift_sec0
    rw [hsec_eq] at htwice
    rw [htwice]
    obtain ⟨m, hm⟩ := two_dvd_totalExpSum_of_mem_rigidVertexStabilizer_singleton_zero
      hlift_mem hlift_perm
    rw [hm]
    refine ⟨m, ?_⟩
    ring
  · intro g hg
    rw [mem_sahaModTreeSubgroup_iff] at hg
    obtain ⟨hgG, hgH1⟩ := hg
    rw [mem_sahaModSubgroup_iff] at hgH1
    let exp := sahaGroupExpSumHom (by omega) (by decide) ⟨g, hgG⟩
    let n₁ : ℤ := (exp 0).toAdd
    let n₂ : ℤ := (exp 1).toAdd
    let n₃ : ℤ := (exp 2).toAdd
    have hsum_eq : n₁ + n₂ + n₃ =
        (sahaGroupTotalExpSumHom (by omega) (by decide) ⟨g, hgG⟩).toAdd :=
      (Fin.sum_univ_three fun i : Fin 3 ↦ (exp i).toAdd).symm
    rw [← hsum_eq] at hgH1
    obtain ⟨t, ht⟩ := hgH1
    have hn₃ : n₃ = 4 * t - n₁ - n₂ := by omega
    let k₀ : TreeAut (Fin 3) :=
      (c⁻¹ * a) ^ (n₁ - 2 * t) * (b * c⁻¹) ^ (n₂ - 2 * t) * ((a * b) ^ 2) ^ t
    have hk₀_mem_K : k₀ ∈ K :=
      K.mul_mem
        (K.mul_mem (K.zpow_mem inv_c_mul_a_mem_rigidSectionSubgroup_singleton_zero _)
          (K.zpow_mem b_mul_inv_c_mem_rigidSectionSubgroup_singleton_zero _))
        (K.zpow_mem mul_sq_ab_mem_rigidSectionSubgroup_singleton_zero _)
    have hk₀_mem_G : k₀ ∈ sahaGroup 3 := hK_le_G hk₀_mem_K
    have hk₀_exp : ∀ i : Fin 3,
        (sahaGroupExpSumHom (by omega) (by decide) ⟨k₀, hk₀_mem_G⟩ i).toAdd = (exp i).toAdd := by
      let a' : sahaGroup 3 := ⟨sahaGen 3 0, sahaGen_mem_sahaGroup 3 0⟩
      let b' : sahaGroup 3 := ⟨sahaGen 3 1, sahaGen_mem_sahaGroup 3 1⟩
      let c' : sahaGroup 3 := ⟨sahaGen 3 2, sahaGen_mem_sahaGroup 3 2⟩
      have hk₀_sub : (⟨k₀, hk₀_mem_G⟩ : sahaGroup 3) =
          (c'⁻¹ * a') ^ (n₁ - 2 * t) * (b' * c'⁻¹) ^ (n₂ - 2 * t) * ((a' * b') ^ 2) ^ t := by
        ext1; rfl
      intro i
      rw [hk₀_sub, map_mul, map_mul, map_zpow, map_zpow, map_zpow, map_mul, map_inv, map_mul,
        map_inv, map_pow, map_mul]
      fin_cases i
      · simp [a', b', c', sahaGroupExpSumHom_apply_sahaGen, n₁]; ring
      · simp [a', b', c', sahaGroupExpSumHom_apply_sahaGen, n₂]; ring
      · simp [a', b', c', sahaGroupExpSumHom_apply_sahaGen, n₃, hn₃]; ring
    have hdiff_comm : (⟨g * k₀⁻¹, (sahaGroup 3).mul_mem hgG ((sahaGroup 3).inv_mem hk₀_mem_G)⟩ :
        sahaGroup 3) ∈ _root_.commutator (sahaGroup 3) := by
      rw [mem_commutator_sahaGroup_iff_expSumHom (by omega) (by decide)]
      intro i
      have hsub : (⟨g * k₀⁻¹, (sahaGroup 3).mul_mem hgG ((sahaGroup 3).inv_mem hk₀_mem_G)⟩ :
          sahaGroup 3) = ⟨g, hgG⟩ * ⟨k₀, hk₀_mem_G⟩⁻¹ := Subtype.ext rfl
      rw [hsub, map_mul, map_inv, Pi.mul_apply, Pi.inv_apply,
        ← ofAdd_toAdd (sahaGroupExpSumHom (by omega) (by decide) ⟨g, hgG⟩ i),
        ← ofAdd_toAdd (sahaGroupExpSumHom (by omega) (by decide) ⟨k₀, hk₀_mem_G⟩ i),
        hk₀_exp i, ← ofAdd_neg, ← ofAdd_add, add_neg_cancel, ofAdd_zero]
    have hdiff_K : g * k₀⁻¹ ∈ K :=
      commutator_le_rigidSectionSubgroup_singleton_zero
        (Subgroup.map_subtype_commutator (sahaGroup 3) ▸
          Subgroup.mem_map_of_mem (sahaGroup 3).subtype hdiff_comm)
    have hg_eq : g = (g * k₀⁻¹) * k₀ := by group
    exact hg_eq ▸ K.mul_mem hdiff_K hk₀_mem_K

/-- For every $k \ge 1$, the rigid section subgroup $S_{G_3}(0^k)$ equals $H_k$. -/
theorem rigidSectionSubgroup_replicate_zero_sahaGroup_three {k : ℕ} (hk : 1 ≤ k) :
    rigidSectionSubgroup (sahaGroup 3) (List.replicate k 0) = sahaModTreeSubgroup k := by
  induction k, hk using Nat.le_induction with
  | base => exact rigidSectionSubgroup_singleton_zero_sahaGroup_three
  | succ k hk ih =>
    have hrep : List.replicate (k + 1) (0 : Fin 3) = List.replicate k 0 ++ [0] := by
      rw [List.replicate_succ']
    rw [hrep, rigidSectionSubgroup_append, ih]
    ext h
    rw [rigidSectionSubgroup_eq_comap, Subgroup.mem_comap, mem_sahaModTreeSubgroup_iff,
      mem_sahaModTreeSubgroup_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨hliftG, hliftHk⟩
      have hhK : h ∈ rigidSectionSubgroup (sahaGroup 3) [0] := by
        rw [rigidSectionSubgroup_eq_comap, Subgroup.mem_comap]
        exact hliftG
      have hhH1 : h ∈ sahaModTreeSubgroup 1 :=
        rigidSectionSubgroup_singleton_zero_sahaGroup_three ▸ hhK
      obtain ⟨hhG, _⟩ := (mem_sahaModTreeSubgroup_iff 1).mp hhH1
      refine ⟨hhG, ?_⟩
      rw [mem_sahaModSubgroup_iff] at hliftHk ⊢
      have hsec1 : (rigidLift [0] h).restrictLetter 1 = 1 := by
        rw [restrictLetter_rigidLift_singleton]; split_ifs with h10
        · exact absurd h10 (by decide)
        · rfl
      have hsec2 : (rigidLift [0] h).restrictLetter 2 = 1 := by
        rw [restrictLetter_rigidLift_singleton]; split_ifs with h20
        · exact absurd h20 (by decide)
        · rfl
      have htwice := totalExpSum_restrictLetter_zero_of_trivial_sections hliftG hsec1 hsec2
      have hsec_eq : (⟨(rigidLift [0] h).restrictLetter 0,
          isSelfSimilar_sahaGroup 3 (rigidLift [0] h) hliftG [0]⟩ : sahaGroup 3) = ⟨h, hhG⟩ :=
        Subtype.ext (by simp only [restrictLetter_rigidLift_singleton, ↓reduceIte])
      rw [hsec_eq] at htwice
      rw [htwice]
      obtain ⟨m, hm⟩ := hliftHk
      rw [hm]
      refine ⟨m, ?_⟩
      ring
    · rintro ⟨hhG, hhHk1⟩
      have hhH1 : h ∈ sahaModTreeSubgroup 1 := by
        rw [mem_sahaModTreeSubgroup_iff]
        refine ⟨hhG, ?_⟩
        rw [mem_sahaModSubgroup_iff] at hhHk1 ⊢
        have hdvd : (2 ^ 2 : ℤ) ∣ 2 ^ (k + 1 + 1) :=
          pow_dvd_pow 2 (by omega)
        exact dvd_trans hdvd hhHk1
      have hhK : h ∈ rigidSectionSubgroup (sahaGroup 3) [0] :=
        rigidSectionSubgroup_singleton_zero_sahaGroup_three.symm ▸ hhH1
      have hliftG : rigidLift [0] h ∈ sahaGroup 3 := by
        rwa [rigidSectionSubgroup_eq_comap, Subgroup.mem_comap] at hhK
      refine ⟨hliftG, ?_⟩
      rw [mem_sahaModSubgroup_iff] at hhHk1 ⊢
      have hsec1 : (rigidLift [0] h).restrictLetter 1 = 1 := by
        rw [restrictLetter_rigidLift_singleton]; split_ifs with h10
        · exact absurd h10 (by decide)
        · rfl
      have hsec2 : (rigidLift [0] h).restrictLetter 2 = 1 := by
        rw [restrictLetter_rigidLift_singleton]; split_ifs with h20
        · exact absurd h20 (by decide)
        · rfl
      have htwice := totalExpSum_restrictLetter_zero_of_trivial_sections hliftG hsec1 hsec2
      have hsec_eq : (⟨(rigidLift [0] h).restrictLetter 0,
          isSelfSimilar_sahaGroup 3 (rigidLift [0] h) hliftG [0]⟩ : sahaGroup 3) = ⟨h, hhG⟩ :=
        Subtype.ext (by simp only [restrictLetter_rigidLift_singleton, ↓reduceIte])
      rw [hsec_eq] at htwice
      rw [htwice] at hhHk1
      obtain ⟨m, hm⟩ := hhHk1
      refine ⟨m, ?_⟩
      have hpow : (2 : ℤ) ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by ring
      rw [hpow] at hm
      linarith

/-- For every $k \ge 1$ and every vertex $v \in \{0, 1, 2\}^k$, the rigid section subgroup
$S_{G_3}(v)$ equals $H_k$. -/
theorem rigidSectionSubgroup_sahaGroup_three {k : ℕ} (hk : 1 ≤ k) (v : List.Vector (Fin 3) k) :
    rigidSectionSubgroup (sahaGroup 3) v.toList = sahaModTreeSubgroup k := by
  let v₀ : List.Vector (Fin 3) k := ⟨List.replicate k 0, List.length_replicate⟩
  obtain ⟨⟨h, hh⟩, hhv⟩ :=
    (isLevelTransitive_sahaGroup (by omega) (by decide) k).exists_smul_eq v₀ v
  have hlist : h v₀.toList = v.toList := congrArg List.Vector.toList hhv
  have hv₀ : rigidSectionSubgroup (sahaGroup 3) v₀.toList = sahaModTreeSubgroup k :=
    rigidSectionSubgroup_replicate_zero_sahaGroup_three hk
  have hNorm :
      ((rigidSectionSubgroup (sahaGroup 3) v₀.toList).subgroupOf (sahaGroup 3)).Normal := by
    rw [hv₀]
    exact instNormalSahaModTreeSubgroupSubgroupOf k
  rw [← hlist, (isSelfSimilar_sahaGroup 3).rigidSectionSubgroup_apply_eq_of_normal hNorm hh, hv₀]

/-- For every $k \ge 1$, the level-$k$ rigid stabilizer $\mathrm{Rist}_{G_3}(k)$ equals the
$3^k$-fold geometric product $(H_k)_{3^k}$ (Theorem 5.8). -/
theorem levelRigidStabilizer_sahaGroup_three {k : ℕ} (hk : 1 ≤ k) :
    levelRigidStabilizer (sahaGroup 3) k = geometricProduct (sahaModTreeSubgroup k) k :=
  levelRigidStabilizer_eq_geometricProduct (rigidSectionSubgroup_sahaGroup_three hk)

/-- For every $k \ge 1$, the level-$k$ rigid stabilizer $\mathrm{Rist}_{G_3}(k)$ is canonically
isomorphic to the $3^k$-fold direct product $H_k^{\{0, 1, 2\}^k}$ (Theorem 5.8). -/
noncomputable def levelRigidStabilizerMulEquiv_sahaModSubgroup {k : ℕ} (hk : 1 ≤ k) :
    levelRigidStabilizer (sahaGroup 3) k ≃* (List.Vector (Fin 3) k → sahaModSubgroup k) :=
  (levelRigidStabilizerMulEquiv (sahaGroup 3) k).trans
    (MulEquiv.piCongrRight fun v ↦
      (MulEquiv.subgroupCongr (rigidSectionSubgroup_sahaGroup_three hk v)).trans
        (Subgroup.equivMapOfInjective (sahaModSubgroup k) (sahaGroup 3).subtype
          Subtype.val_injective).symm)

end RigidSectionSubgroups

/-! ### 4. $G_3$ is a Branch Group (Theorem 5.9) -/

section BranchGroupThree

private theorem levelStabilizer_sahaGroup_three_le_geometricProduct (k : ℕ) :
    levelStabilizer (sahaGroup 3) k ≤ geometricProduct (sahaGroup 3) k := by
  intro g hg
  rw [levelStabilizer_eq_inf_top] at hg
  rw [mem_geometricProduct_iff]
  exact ⟨hg.2, fun v ↦ isSelfSimilar_sahaGroup 3 g hg.1 v.toList⟩

private noncomputable def geometricProductModHom (k : ℕ) :
    geometricProduct (sahaGroup 3) k →*
      (List.Vector (Fin 3) k → Multiplicative (ZMod (2 ^ (k + 1)))) where
  toFun g v := sahaModHom k (geometricProductMulEquiv (sahaGroup 3) k g v)
  map_one' := by ext v; simp
  map_mul' g₁ g₂ := by ext v; simp

private theorem surjective_geometricProductModHom (k : ℕ) :
    Function.Surjective (geometricProductModHom k) := by
  intro f
  choose pre hpre using fun v ↦ surjective_sahaModHom k (f v)
  refine ⟨(geometricProductMulEquiv (sahaGroup 3) k).symm pre, ?_⟩
  ext v
  simp [geometricProductModHom, hpre v]

private theorem ker_geometricProductModHom (k : ℕ) :
    (geometricProductModHom k).ker =
      (geometricProduct (sahaModTreeSubgroup k) k).subgroupOf
        (geometricProduct (sahaGroup 3) k) := by
  ext g
  rw [MonoidHom.mem_ker, funext_iff, Subgroup.mem_subgroupOf, mem_geometricProduct_iff]
  refine ⟨fun h ↦ ⟨g.2.1, fun v ↦ ?_⟩, fun ⟨_, hv⟩ v ↦ ?_⟩
  · have hv' : geometricProductMulEquiv (sahaGroup 3) k g v ∈ sahaModSubgroup k := h v
    exact (mem_sahaModTreeSubgroup_iff k).mpr ⟨g.2.2 v, hv'⟩
  · obtain ⟨_, hv'⟩ := (mem_sahaModTreeSubgroup_iff k).mp (hv v)
    exact hv'

private theorem relIndex_geometricProduct_sahaModTreeSubgroup (k : ℕ) :
    (geometricProduct (sahaModTreeSubgroup k) k).relIndex (geometricProduct (sahaGroup 3) k) =
      (2 ^ (k + 1)) ^ (3 ^ k) := by
  have : NeZero (2 ^ (k + 1)) := ⟨pow_ne_zero (k + 1) (by omega)⟩
  rw [Subgroup.relIndex, ← ker_geometricProductModHom k, Subgroup.index_eq_card,
    Nat.card_congr
      (QuotientGroup.quotientKerEquivOfSurjective (geometricProductModHom k)
        (surjective_geometricProductModHom k)).toEquiv,
    Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_multiplicative, ZMod.card,
    card_vector, Fintype.card_fin]

private theorem relIndex_levelRigidStabilizer_levelStabilizer_mul_eq {k : ℕ} (hk : 1 ≤ k) :
    (levelRigidStabilizer (sahaGroup 3) k).relIndex (levelStabilizer (sahaGroup 3) k) *
      ((levelStabilizer (sahaGroup 3) k).subgroupOf (geometricProduct (sahaGroup 3) k)).index =
      (2 ^ (k + 1)) ^ (3 ^ k) := by
  let A := levelRigidStabilizer (sahaGroup 3) k
  let B := levelStabilizer (sahaGroup 3) k
  let C := geometricProduct (sahaGroup 3) k
  have hAB : A ≤ B := levelRigidStabilizer_le_levelStabilizer (sahaGroup 3) k
  have hBC : B ≤ C := levelStabilizer_sahaGroup_three_le_geometricProduct k
  have h := Subgroup.relIndex_mul_index (Subgroup.subgroupOf_mono C hAB)
  have hidx_eq : ((A.subgroupOf C).subgroupOf (B.subgroupOf C)).index = (A.subgroupOf B).index := by
    let φ : ↥(B.subgroupOf C) ≃* ↥B :=
      { toFun := fun x ↦ ⟨x.1.1, x.2⟩
        invFun := fun y ↦ ⟨⟨y.1, hBC y.2⟩, y.2⟩
        left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ ↦ Subtype.ext rfl
        map_mul' := fun _ _ ↦ Subtype.ext rfl }
    rw [Subgroup.index_eq_card, Subgroup.index_eq_card]
    refine Nat.card_congr (Quotient.congr φ.toEquiv ?_)
    intro x y
    rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf,
      Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf]
    rfl
  rw [Subgroup.relIndex, hidx_eq, ← Subgroup.relIndex] at h
  rw [← relIndex_geometricProduct_sahaModTreeSubgroup k,
    ← levelRigidStabilizer_sahaGroup_three hk, Subgroup.relIndex]
  exact h

/-- For every $k \ge 1$, the index $[\mathrm{St}_{G_3}(k) : \mathrm{Rist}_{G_3}(k)]$ is bounded by
$(2^{k+1})^{3^k}$ (Theorem 5.9). -/
theorem relIndex_levelRigidStabilizer_levelStabilizer_sahaGroup_three_le {k : ℕ} (hk : 1 ≤ k) :
    (levelRigidStabilizer (sahaGroup 3) k).relIndex (levelStabilizer (sahaGroup 3) k) ≤
      (2 ^ (k + 1)) ^ (3 ^ k) := by
  have hpos : 0 < (2 ^ (k + 1)) ^ (3 ^ k) :=
    Nat.pow_pos (Nat.pow_pos (by omega))
  exact Nat.le_of_dvd hpos
    ⟨((levelStabilizer (sahaGroup 3) k).subgroupOf (geometricProduct (sahaGroup 3) k)).index,
      (relIndex_levelRigidStabilizer_levelStabilizer_mul_eq hk).symm⟩

/-- For every $k \in \mathbb{N}$, the index $[\mathrm{St}_{G_3}(k) : \mathrm{Rist}_{G_3}(k)]$ is
finite (`relIndex ≠ 0`). -/
theorem relIndex_levelRigidStabilizer_levelStabilizer_sahaGroup_three_ne_zero (k : ℕ) :
    (levelRigidStabilizer (sahaGroup 3) k).relIndex (levelStabilizer (sahaGroup 3) k) ≠ 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [levelRigidStabilizer_zero, levelStabilizer_zero, Subgroup.relIndex_self]
    exact one_ne_zero
  · have hne : (2 ^ (k + 1)) ^ (3 ^ k) ≠ 0 :=
      pow_ne_zero (3 ^ k) (pow_ne_zero (k + 1) (by omega))
    exact left_ne_zero_of_mul
      ((relIndex_levelRigidStabilizer_levelStabilizer_mul_eq hk).symm ▸ hne)

/-- Saha and Krishna's group $G_3$ is a branch group (Theorem 5.9). -/
theorem isBranch_sahaGroup_three : IsBranch (sahaGroup 3) :=
  isBranch_iff_relIndex_levelStabilizer.mpr
    ⟨isLevelTransitive_sahaGroup (by omega) (by decide),
      relIndex_levelRigidStabilizer_levelStabilizer_sahaGroup_three_ne_zero⟩

/-- $G_3$ is an explicit finitely generated branch and weakly regular branch group that is not
contracting. -/
theorem isBranch_and_isWeaklyRegularBranch_and_not_isContracting_sahaGroup_three :
    IsBranch (sahaGroup 3) ∧ IsWeaklyRegularBranch (sahaGroup 3) ∧
      ¬ IsContracting (sahaGroup 3) :=
  ⟨isBranch_sahaGroup_three,
    isWeaklyRegularBranch_sahaGroup (by omega) (by decide),
    not_isContracting_sahaGroup (by omega)⟩

end BranchGroupThree

end Papers.arxiv_2311_06393
