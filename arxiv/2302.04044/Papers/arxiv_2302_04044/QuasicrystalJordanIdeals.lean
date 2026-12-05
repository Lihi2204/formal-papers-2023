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

public import Papers.arxiv_2302_04044.QuasicrystalJordan

/-!
# Non-Unitality, Augmentation Ideal, and Non-Simplicity of the Quasicrystal Jordan Algebra

Formalization of Section 5.3, the line 688 sign of $n'$, and lines 759–762 non-ideal closure
of $\{L_0 \circ x\}$ from Daniele Corradetti, David Chester, Raymond Aschheim, and Klee Irwin,
*Three Fibonacci-Chain Aperiodic Algebras* (`arXiv:2302.04044`,
`Final-3.2-Aperiodic-Algebras.tex`, lines 688, 737–762). All
proofs rely exclusively on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Section 5.3 (Non-unitality)**: `not_exists_isLeftIdentity_explicitQuasicrystalJordan_of_param`,
  `not_exists_isLeftIdentity_explicitQuasicrystalJordan`,
  `not_exists_isLeftIdentity_quasicrystalJordan_Ioc_zero_one`.
- **Section 5.3 (Augmentation ideal and non-simplicity)**: `explicitAugmentation`,
  `explicitAugmentation_apply`, `explicitAugmentation_gen`, `augmentationIdeal`,
  `augmentationIdeal_def`, `mem_augmentationIdeal_iff`, `bot_lt_augmentationIdeal`,
  `augmentationIdeal_lt_top`, `not_isSimpleOrder_twoSidedIdeal_explicitQuasicrystalJordan`,
  `not_isSimpleOrder_twoSidedIdeal_quasicrystalJordan_Ioc_zero_one`.
- **Line 688 and lines 759–762 formalization notes**: `fibExplicit_one_zero_zero_re`,
  `goldenRatio_mul_zero_sub_fibExplicit_ne_re`, `dirichletToReal_fibExplicit_sub_goldenRatio_mul`,
  `gen_one_notMem_zeroMulRange`, `zeroMulRange_not_ideal_closed`.

## Source correspondence

Corresponds to `Final-3.2-Aperiodic-Algebras.tex`:
- Section 5.3 (lines 737–762): non-unitality of $\mathfrak{J}(\mathcal{F}_{\alpha,\beta})$ and
  $\mathfrak{J}(\mathcal{F}((0,1]))$; non-simplicity via the augmentation ideal $\ker(\varepsilon)$.
- Line 688: disproof of $0' = \tau \cdot 0 - \mathcal{F}_{1,0}(0)$ and verification of the exact
  formula $n' = \mathcal{F}_{\alpha,\beta}(n) - \tau n$.
- Lines 759–762: counterexample showing that $\mathfrak{k} = \{L_0 \circ x\}$ is not closed under
  multiplication by $L_1$, and $L_1 \notin \mathfrak{k}$.
-/

namespace Papers.arxiv_2302_04044

public section

/-!
## Section 5.3: Non-Unitality
-/

section NonUnitality

private lemma explicitJordanTable_ne_target_of_lt {R : Type*} [CommRing R] [Invertible (2 : R)]
    {α : ℝ} {β k n : ℤ} (hkn : k < n) : explicitJordanTable R α β k n n = 0 := by
  have hleft : explicitJordanLeftIdx α β k n ≠ n := fun heq ↦ by
    have hlt : 2 * k + (fibExplicit α β k).re < 2 * n + (fibExplicit α β n).re :=
      two_mul_add_fibExplicit_re_strictMono α β hkn
    rw [explicitJordanLeftIdx_def] at heq; omega
  have hright : explicitJordanRightIdx α β k n ≠ n := fun heq ↦ by
    have hlt : k + (fibExplicit α β k).re < n + (fibExplicit α β n).re :=
      add_fibExplicit_re_strictMono α β hkn
    rw [explicitJordanRightIdx_def, explicitJordanLeftIdx_def] at heq; omega
  simp [explicitJordanTable_def, hleft, hright]

/-- For arbitrary `α : ℝ` and `β : ℤ`, `ExplicitQuasicrystalJordan R α β` admits no left
identity over any nontrivial commutative ring `R` with `Invertible (2 : R)`. -/
theorem not_exists_isLeftIdentity_explicitQuasicrystalJordan_of_param (R : Type*) [CommRing R]
    [Invertible (2 : R)] [Nontrivial R] (α : ℝ) (β : ℤ) :
    ¬ ∃ u : ExplicitQuasicrystalJordan R α β, ∀ x, u * x = x := by
  rintro ⟨u, hu⟩
  let n : ℤ := if h : u.toFinsupp.support.Nonempty then u.toFinsupp.support.max' h + 1 else 0
  have hm : ∀ k ∈ u.toFinsupp.support, k < n := fun k hk ↦ by
    have hne : u.toFinsupp.support.Nonempty := ⟨k, hk⟩
    simp only [n, hne, ↓reduceDIte]
    exact Int.lt_add_one_iff.mpr (u.toFinsupp.support.le_max' k hk)
  have hsum : (u * ExplicitQuasicrystalJordan.gen n).toFinsupp =
      u.toFinsupp.sum fun k c ↦ c • explicitJordanTable R α β k n := by
    rw [ExplicitQuasicrystalJordan.toFinsupp_mul, Finsupp.basisTableMul_apply,
      ExplicitQuasicrystalJordan.toFinsupp_gen]
    refine Finsupp.sum_congr fun k _ ↦ ?_
    rw [Finsupp.sum_single_index (by simp)]; simp
  have hmul : (u * ExplicitQuasicrystalJordan.gen n).toFinsupp n = 0 := by
    rw [hsum, Finsupp.sum_apply, Finsupp.sum]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      explicitJordanTable_ne_target_of_lt (hm k hk), mul_zero]
  have hgen := congr_arg (fun z : ExplicitQuasicrystalJordan R α β ↦ z.toFinsupp n)
    (hu (ExplicitQuasicrystalJordan.gen n))
  rw [hmul, ExplicitQuasicrystalJordan.toFinsupp_gen, Finsupp.single_eq_same] at hgen
  exact zero_ne_one hgen

/-- Over any nontrivial commutative ring `R` with `Invertible (2 : R)`,
$\mathfrak{J}(\mathcal{F}_{1,0})$ (`ExplicitQuasicrystalJordan R 1 0`) admits no left identity. -/
theorem not_exists_isLeftIdentity_explicitQuasicrystalJordan (R : Type*) [CommRing R]
    [Invertible (2 : R)] [Nontrivial R] :
    ¬ ∃ u : ExplicitQuasicrystalJordan R 1 0, ∀ x, u * x = x :=
  not_exists_isLeftIdentity_explicitQuasicrystalJordan_of_param R 1 0

/-- Over any nontrivial commutative ring `R` with `Invertible (2 : R)`,
$\mathfrak{J}(\mathcal{F}((0,1]))$ (`QuasicrystalJordan R (convex_Ioc 0 1)`) admits no left
identity. -/
theorem not_exists_isLeftIdentity_quasicrystalJordan_Ioc_zero_one (R : Type*) [CommRing R]
    [Invertible (2 : R)] [Nontrivial R] :
    ¬ ∃ u : QuasicrystalJordan R (convex_Ioc (0 : ℝ) 1), ∀ x, u * x = x := by
  have hmain : ∀ {Ω : Set ℝ} (hΩ : Convex ℝ Ω),
      Ω = Set.Ioc (-1 + (1 : ℝ) + ((0 : ℤ) : ℝ)) ((1 : ℝ) + ((0 : ℤ) : ℝ)) →
      ¬ ∃ u : QuasicrystalJordan R hΩ, ∀ x, u * x = x := by
    rintro Ω hΩ rfl ⟨u, hu⟩
    apply not_exists_isLeftIdentity_explicitQuasicrystalJordan R
    refine ⟨quasicrystalJordanToExplicitHom R 1 0 u, fun y ↦ ?_⟩
    have hy := congr_arg (quasicrystalJordanToExplicitHom R 1 0)
      (hu (explicitToQuasicrystalJordanHom R 1 0 y))
    rwa [map_mul, quasicrystalJordanToExplicitHom_right_inv] at hy
  exact hmain (convex_Ioc 0 1) (by norm_num)

end NonUnitality

/-!
## Section 5.3: Augmentation Ideal and Non-Simplicity
-/

section AugmentationIdeal

variable {R : Type*} [CommRing R] [Invertible (2 : R)]

/-- Augmentation homomorphism $\varepsilon : \mathfrak{J}(\mathcal{F}_{\alpha,\beta}) \to R$
summing all coordinates. -/
@[expose] noncomputable def explicitAugmentation (α : ℝ) (β : ℤ) :
    ExplicitQuasicrystalJordan R α β →ₙₐ[R] R where
  toFun x := x.toFinsupp.sum fun _ c ↦ c
  map_zero' := Finsupp.sum_zero_index
  map_add' _ _ := Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
  map_smul' r x := by
    rw [ExplicitQuasicrystalJordan.toFinsupp_smul, MonoidHom.id_apply,
      Finsupp.sum_smul_index' (fun _ ↦ rfl)]
    simp only [smul_eq_mul, ← Finsupp.mul_sum]
  map_mul' x y := by
    let ε : ExplicitQuasicrystalJordan R α β →ₗ[R] R :=
      { toFun := fun z ↦ z.toFinsupp.sum fun _ c ↦ c
        map_add' := fun _ _ ↦ Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
        map_smul' := fun r a ↦ by
          rw [ExplicitQuasicrystalJordan.toFinsupp_smul, RingHom.id_apply,
            Finsupp.sum_smul_index' (fun _ ↦ rfl)]
          simp only [smul_eq_mul, ← Finsupp.mul_sum] }
    set φ := (ExplicitQuasicrystalJordan.ofFinsuppLinearEquiv R α β).toLinearMap
    let lhs := (((LinearMap.mul R _).compr₂ ε).comp φ).compl₂ φ
    let rhs := ((LinearMap.mul R R).comp (ε.comp φ)).compl₂ (ε.comp φ)
    have heq : lhs = rhs := by
      refine Finsupp.lhom_ext' fun n ↦ LinearMap.ext_ring <|
        Finsupp.lhom_ext' fun m ↦ LinearMap.ext_ring ?_
      simp only [lhs, rhs, φ, LinearMap.compr₂_apply, LinearMap.compl₂_apply, LinearMap.comp_apply,
        LinearEquiv.coe_coe, ExplicitQuasicrystalJordan.ofFinsuppLinearEquiv_apply,
        Finsupp.lsingle_apply, LinearMap.mul_apply']
      change ε (ExplicitQuasicrystalJordan.gen n * ExplicitQuasicrystalJordan.gen m) =
        ε (ExplicitQuasicrystalJordan.gen n) * ε (ExplicitQuasicrystalJordan.gen m)
      have hgen : ∀ k : ℤ, ε (ExplicitQuasicrystalJordan.gen k) = 1 := fun k ↦ by
        change (ExplicitQuasicrystalJordan.gen k :
          ExplicitQuasicrystalJordan R α β).toFinsupp.sum (fun _ c ↦ c) = 1
        simp
      rw [ExplicitQuasicrystalJordan.gen_mul_gen, map_smul, map_add, hgen, hgen, hgen, hgen,
        one_mul, smul_eq_mul, (show (1 : R) + 1 = 2 from one_add_one_eq_two), invOf_mul_self]
    exact DFunLike.congr_fun (DFunLike.congr_fun heq x.toFinsupp) y.toFinsupp

/-- Application formula for `explicitAugmentation`. -/
@[simp, grind =] theorem explicitAugmentation_apply (α : ℝ) (β : ℤ)
    (x : ExplicitQuasicrystalJordan R α β) :
    explicitAugmentation (R := R) α β x = x.toFinsupp.sum fun _ c ↦ c :=
  rfl

/-- The augmentation homomorphism evaluates to `1` on every generator `gen n`. -/
@[grind =] theorem explicitAugmentation_gen (α : ℝ) (β n : ℤ) :
    explicitAugmentation (R := R) α β (ExplicitQuasicrystalJordan.gen n) = 1 := by
  simp

variable (R) in
/-- The augmentation ideal $\ker(\varepsilon)$ of `ExplicitQuasicrystalJordan R α β`. -/
@[expose] noncomputable def augmentationIdeal (α : ℝ) (β : ℤ) :
    TwoSidedIdeal (ExplicitQuasicrystalJordan R α β) :=
  TwoSidedIdeal.ker (explicitAugmentation (R := R) α β)

/-- Definitional unfolding of `augmentationIdeal`. -/
theorem augmentationIdeal_def (α : ℝ) (β : ℤ) :
    augmentationIdeal R α β = TwoSidedIdeal.ker (explicitAugmentation (R := R) α β) :=
  rfl

/-- Membership in `augmentationIdeal R α β` characterizes elements of augmentation zero. -/
@[simp, grind =] theorem mem_augmentationIdeal_iff (α : ℝ) (β : ℤ)
    (x : ExplicitQuasicrystalJordan R α β) :
    x ∈ augmentationIdeal R α β ↔ explicitAugmentation (R := R) α β x = 0 := by
  rw [augmentationIdeal_def]; exact TwoSidedIdeal.mem_ker _

/-- Over any nontrivial commutative ring `R` with `Invertible (2 : R)`, `augmentationIdeal R α β`
is nonzero (`⊥ < augmentationIdeal R α β`), witnessed by `gen 0 - gen 1`. -/
theorem bot_lt_augmentationIdeal [Nontrivial R] (α : ℝ) (β : ℤ) :
    ⊥ < augmentationIdeal R α β := by
  rw [bot_lt_iff_ne_bot]; intro hbot
  have hmem : (ExplicitQuasicrystalJordan.gen 0 - ExplicitQuasicrystalJordan.gen 1 :
      ExplicitQuasicrystalJordan R α β) ∈ augmentationIdeal R α β := by
    simp [mem_augmentationIdeal_iff, map_sub]
  rw [hbot, TwoSidedIdeal.mem_bot, sub_eq_zero] at hmem
  have h0 := congr_arg (fun z : ExplicitQuasicrystalJordan R α β ↦ z.toFinsupp 0) hmem
  simp at h0

/-- Over any nontrivial commutative ring `R` with `Invertible (2 : R)`, `augmentationIdeal R α β`
is proper (`augmentationIdeal R α β < ⊤`), witnessed by `gen 0`. -/
theorem augmentationIdeal_lt_top [Nontrivial R] (α : ℝ) (β : ℤ) :
    augmentationIdeal R α β < ⊤ := by
  rw [lt_top_iff_ne_top]; intro htop
  have hmem : (ExplicitQuasicrystalJordan.gen 0 : ExplicitQuasicrystalJordan R α β) ∈
      augmentationIdeal R α β := by
    rw [htop]; simp
  rw [mem_augmentationIdeal_iff, explicitAugmentation_gen] at hmem
  exact one_ne_zero hmem

/-- Over any nontrivial commutative ring `R` with `Invertible (2 : R)`,
`ExplicitQuasicrystalJordan R α β` is not simple: `TwoSidedIdeal` does not satisfy
`IsSimpleOrder`. -/
theorem not_isSimpleOrder_twoSidedIdeal_explicitQuasicrystalJordan [Nontrivial R]
    (α : ℝ) (β : ℤ) :
    ¬ IsSimpleOrder (TwoSidedIdeal (ExplicitQuasicrystalJordan R α β)) := by
  intro hsimple
  rcases eq_bot_or_eq_top (augmentationIdeal R α β) with hbot | htop
  · exact (bot_lt_augmentationIdeal (R := R) α β).ne' hbot
  · exact (augmentationIdeal_lt_top (R := R) α β).ne htop

variable (R) in
/-- Over any nontrivial commutative ring `R` with `Invertible (2 : R)`,
$\mathfrak{J}(\mathcal{F}((0,1]))$ (`QuasicrystalJordan R (convex_Ioc 0 1)`) is not simple:
`TwoSidedIdeal` does not satisfy `IsSimpleOrder`. -/
theorem not_isSimpleOrder_twoSidedIdeal_quasicrystalJordan_Ioc_zero_one [Nontrivial R] :
    ¬ IsSimpleOrder (TwoSidedIdeal (QuasicrystalJordan R (convex_Ioc (0 : ℝ) 1))) := by
  have hmain : ∀ {Ω : Set ℝ} (hΩ : Convex ℝ Ω),
      Ω = Set.Ioc (-1 + (1 : ℝ) + ((0 : ℤ) : ℝ)) ((1 : ℝ) + ((0 : ℤ) : ℝ)) →
      ¬ IsSimpleOrder (TwoSidedIdeal (QuasicrystalJordan R hΩ)) := by
    rintro Ω hΩ rfl hsimple
    let φ : QuasicrystalJordan R hΩ →ₙₐ[R] R :=
      (explicitAugmentation (R := R) 1 0).comp (quasicrystalJordanToExplicitHom R 1 0)
    let I : TwoSidedIdeal (QuasicrystalJordan R hΩ) := TwoSidedIdeal.ker φ
    have hbot : ⊥ < I := by
      rw [bot_lt_iff_ne_bot]; intro hI
      let w : QuasicrystalJordan R hΩ :=
        explicitToQuasicrystalJordanHom R 1 0
          (ExplicitQuasicrystalJordan.gen 0 - ExplicitQuasicrystalJordan.gen 1)
      have hw_mem : w ∈ I := by
        rw [TwoSidedIdeal.mem_ker]
        dsimp only [φ, w]
        rw [NonUnitalAlgHom.comp_apply, quasicrystalJordanToExplicitHom_right_inv, map_sub,
          explicitAugmentation_gen, explicitAugmentation_gen, sub_self]
      rw [hI, TwoSidedIdeal.mem_bot] at hw_mem
      have hdiff := congr_arg (quasicrystalJordanToExplicitHom R 1 0) hw_mem
      rw [map_zero, quasicrystalJordanToExplicitHom_right_inv, sub_eq_zero] at hdiff
      have h0 := congr_arg (fun z : ExplicitQuasicrystalJordan R 1 0 ↦ z.toFinsupp 0) hdiff
      simp at h0
    have htop : I < ⊤ := by
      rw [lt_top_iff_ne_top]; intro hI
      let u : QuasicrystalJordan R hΩ :=
        explicitToQuasicrystalJordanHom R 1 0 (ExplicitQuasicrystalJordan.gen 0)
      have hu_mem : u ∈ I := by rw [hI]; simp
      rw [TwoSidedIdeal.mem_ker] at hu_mem
      dsimp only [φ, u] at hu_mem
      rw [NonUnitalAlgHom.comp_apply, quasicrystalJordanToExplicitHom_right_inv,
        explicitAugmentation_gen] at hu_mem
      exact one_ne_zero hu_mem
    rcases eq_bot_or_eq_top I with hIbot | hItop
    · exact hbot.ne' hIbot
    · exact htop.ne hItop
  exact hmain (convex_Ioc 0 1) (by norm_num)

end AugmentationIdeal

/-!
## Line 688 Sign of $n'$ and Lines 759–762 Non-Ideal Closure of $\{L_0 \circ x\}$
-/

section SourceNotesAndCounterexamples

/-- Exact value `(fibExplicit 1 0 0).re = 1` for the integer part $0'$ of $\mathcal{F}_{1,0}(0)$. -/
theorem fibExplicit_one_zero_zero_re : (fibExplicit 1 0 0).re = 1 :=
  fibExplicit_one_zero_re_values.2.2.2.2.1

/-- Disproof of $\tau \cdot 0 - \mathcal{F}_{1,0}(0) = 0'$ from line 688: `-1 ≠ 1`. -/
theorem goldenRatio_mul_zero_sub_fibExplicit_ne_re :
    Real.goldenRatio * 0 - dirichletToReal (fibExplicit 1 0 0) = -1 ∧
      Real.goldenRatio * 0 - dirichletToReal (fibExplicit 1 0 0) ≠
        ((fibExplicit 1 0 0).re : ℝ) := by
  have hre : (fibExplicit 1 0 0).re = 1 := fibExplicit_one_zero_zero_re
  have hval : dirichletToReal (fibExplicit 1 0 0) = 1 := by
    rw [dirichletToReal_apply, hre, fibExplicit_im]; norm_num
  rw [hval, hre]; norm_num

/-- Formula for the integer part `n' = (fibExplicit α β n).re` as
`dirichletToReal (fibExplicit α β n) - Real.goldenRatio * n`. -/
theorem dirichletToReal_fibExplicit_sub_goldenRatio_mul (α : ℝ) (β n : ℤ) :
    dirichletToReal (fibExplicit α β n) - Real.goldenRatio * n = (fibExplicit α β n).re := by
  rw [dirichletToReal_apply, fibExplicit_im]; ring

private lemma explicitJordanLeftIdx_one_zero_strictAnti :
    StrictAnti (explicitJordanLeftIdx 1 0 0) := fun k₁ k₂ hk ↦ by
  rw [explicitJordanLeftIdx_def, explicitJordanLeftIdx_def]
  have hmono : (fibExplicit 1 0 k₁).re ≤ (fibExplicit 1 0 k₂).re := fibExplicit_re_mono 1 0 hk.le
  omega

private lemma explicitJordanRightIdx_one_zero_strictMono :
    StrictMono (explicitJordanRightIdx 1 0 0) := fun k₁ k₂ hk ↦ by
  rw [explicitJordanRightIdx_def, explicitJordanRightIdx_def,
    explicitJordanLeftIdx_def, explicitJordanLeftIdx_def]
  have hmono : (fibExplicit 1 0 k₁).re ≤ (fibExplicit 1 0 k₂).re := fibExplicit_re_mono 1 0 hk.le
  omega

private lemma explicitJordanLeftIdx_one_zero_ne_one (k : ℤ) :
    explicitJordanLeftIdx 1 0 0 k ≠ 1 := by
  have hm1 : explicitJordanLeftIdx 1 0 0 (-1) = 2 := by
    rw [explicitJordanLeftIdx_def, fibExplicit_one_zero_zero_re,
      fibExplicit_one_zero_re_values.2.2.2.1]
    norm_num
  have h0 : explicitJordanLeftIdx 1 0 0 0 = 0 := explicitJordanLeftIdx_self 1 0 0
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have hge : 2 ≤ explicitJordanLeftIdx 1 0 0 k := by
      rcases eq_or_lt_of_le (show k ≤ -1 by omega) with rfl | hlt
      · omega
      · exact hm1 ▸ (explicitJordanLeftIdx_one_zero_strictAnti hlt).le
    omega
  · omega
  · have := explicitJordanLeftIdx_one_zero_strictAnti hk; omega

private lemma explicitJordanRightIdx_one_zero_ne_one (k : ℤ) :
    explicitJordanRightIdx 1 0 0 k ≠ 1 := by
  have h1 : explicitJordanRightIdx 1 0 0 1 = 2 := by
    rw [explicitJordanRightIdx_def, explicitJordanLeftIdx_def, fibExplicit_one_zero_zero_re,
      fibExplicit_one_zero_re_values.2.2.2.2.2.1]
    norm_num
  have h0 : explicitJordanRightIdx 1 0 0 0 = 0 := explicitJordanRightIdx_self 1 0 0
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have := explicitJordanRightIdx_one_zero_strictMono hk; omega
  · omega
  · have hge : 2 ≤ explicitJordanRightIdx 1 0 0 k := by
      rcases eq_or_lt_of_le (show 1 ≤ k by omega) with rfl | hlt
      · omega
      · exact h1 ▸ (explicitJordanRightIdx_one_zero_strictMono hlt).le
    omega

private lemma zero_mul_coeff_eq (z : ExplicitQuasicrystalJordan ℝ 1 0) (j : ℤ) :
    (ExplicitQuasicrystalJordan.gen 0 * z : ExplicitQuasicrystalJordan ℝ 1 0).toFinsupp j =
      z.toFinsupp.sum fun k c ↦ c * explicitJordanTable ℝ 1 0 0 k j := by
  have hsum : (ExplicitQuasicrystalJordan.gen 0 * z :
      ExplicitQuasicrystalJordan ℝ 1 0).toFinsupp =
      z.toFinsupp.sum fun k c ↦ c • explicitJordanTable ℝ 1 0 0 k := by
    rw [ExplicitQuasicrystalJordan.toFinsupp_mul, Finsupp.basisTableMul_apply,
      ExplicitQuasicrystalJordan.toFinsupp_gen, Finsupp.sum_single_index (by simp)]
    exact Finsupp.sum_congr fun k _ ↦ by simp
  rw [hsum, Finsupp.sum_apply]; exact Finsupp.sum_congr fun k _ ↦ by simp

/-- Generator `gen 1` does not belong to `Set.range (fun z ↦ gen 0 * z)` in
$\mathfrak{J}(\mathcal{F}_{1,0})$. -/
theorem gen_one_notMem_zeroMulRange :
    (ExplicitQuasicrystalJordan.gen 1 : ExplicitQuasicrystalJordan ℝ 1 0) ∉
      Set.range (fun z : ExplicitQuasicrystalJordan ℝ 1 0 ↦
        (ExplicitQuasicrystalJordan.gen 0 : ExplicitQuasicrystalJordan ℝ 1 0) * z) := by
  rintro ⟨z, hz⟩
  have h1 := congr_arg (fun w : ExplicitQuasicrystalJordan ℝ 1 0 ↦ w.toFinsupp 1) hz
  have hzero : (ExplicitQuasicrystalJordan.gen 0 * z :
      ExplicitQuasicrystalJordan ℝ 1 0).toFinsupp 1 = 0 := by
    rw [zero_mul_coeff_eq, Finsupp.sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp [explicitJordanTable_def, explicitJordanLeftIdx_one_zero_ne_one k,
      explicitJordanRightIdx_one_zero_ne_one k]
  rw [hzero, ExplicitQuasicrystalJordan.toFinsupp_gen, Finsupp.single_eq_same] at h1
  exact zero_ne_one h1

private lemma explicitJordan_one_zero_zero_abs_lt {k : ℤ} (hk : k ≠ 0) :
    |explicitJordanLeftIdx 1 0 0 k| < |explicitJordanRightIdx 1 0 0 k| := by
  have hsum : explicitJordanLeftIdx 1 0 0 k + explicitJordanRightIdx 1 0 0 k = k := by
    simpa using explicitJordanLeftIdx_add_right 1 0 0 k
  rcases lt_or_gt_of_ne hk with hneg | hpos
  · have hre_le : (fibExplicit 1 0 k).re ≤ 0 := by
      rw [fibExplicit_re, add_zero, Int.floor_le_iff]
      have hdiv := div_neg_of_neg_of_pos (show (k : ℝ) < 0 by exact_mod_cast hneg)
        Real.goldenRatio_pos
      linarith
    have hp : 0 < explicitJordanLeftIdx 1 0 0 k := by
      rw [explicitJordanLeftIdx_def, fibExplicit_one_zero_zero_re]; omega
    have hq : explicitJordanRightIdx 1 0 0 k < 0 := by
      rw [explicitJordanRightIdx_def, explicitJordanLeftIdx_def, fibExplicit_one_zero_zero_re]
      omega
    rw [abs_of_pos hp, abs_of_neg hq]; omega
  · have hre_ge : 1 ≤ (fibExplicit 1 0 k).re := by
      rw [fibExplicit_re, add_zero, Int.le_floor]
      linarith [div_pos (show (0 : ℝ) < k by exact_mod_cast hpos) Real.goldenRatio_pos]
    have hp : explicitJordanLeftIdx 1 0 0 k < 0 := by
      rw [explicitJordanLeftIdx_def, fibExplicit_one_zero_zero_re]; omega
    have hq : 0 < explicitJordanRightIdx 1 0 0 k := by
      rw [explicitJordanRightIdx_def, explicitJordanLeftIdx_def, fibExplicit_one_zero_zero_re]
      omega
    rw [abs_of_neg hp, abs_of_pos hq]; omega

/-- The range `Set.range (fun z ↦ gen 0 * z)` in $\mathfrak{J}(\mathcal{F}_{1,0})$ is not an
ideal: `gen 0 * gen 1` lies in it, whereas `gen 1 * (gen 0 * gen 1)` does not. -/
theorem zeroMulRange_not_ideal_closed :
    ∃ x ∈ Set.range (fun z : ExplicitQuasicrystalJordan ℝ 1 0 ↦
        (ExplicitQuasicrystalJordan.gen 0 : ExplicitQuasicrystalJordan ℝ 1 0) * z),
      (ExplicitQuasicrystalJordan.gen 1 : ExplicitQuasicrystalJordan ℝ 1 0) * x ∉
        Set.range (fun z : ExplicitQuasicrystalJordan ℝ 1 0 ↦
          (ExplicitQuasicrystalJordan.gen 0 : ExplicitQuasicrystalJordan ℝ 1 0) * z) := by
  refine ⟨ExplicitQuasicrystalJordan.gen 0 * ExplicitQuasicrystalJordan.gen 1, ⟨_, rfl⟩, ?_⟩
  rintro ⟨z, hz⟩; dsimp only at hz
  have hm1 : (fibExplicit 1 0 (-1)).re = 0 := fibExplicit_one_zero_re_values.2.2.2.1
  have h0 : (fibExplicit 1 0 0).re = 1 := fibExplicit_one_zero_re_values.2.2.2.2.1
  have h1 : (fibExplicit 1 0 1).re = 1 := fibExplicit_one_zero_re_values.2.2.2.2.2.1
  have h2 : (fibExplicit 1 0 2).re = 2 := fibExplicit_one_zero_re_values.2.2.2.2.2.2.1
  let g : ℤ → ExplicitQuasicrystalJordan ℝ 1 0 := ExplicitQuasicrystalJordan.gen
  have p01 : g 0 * g 1 = (1 / 2 : ℝ) • (g (-1) + g 2) := explicit_mul_eq h0 h1 rfl rfl
  have p1m1 : g 1 * g (-1) = (1 / 2 : ℝ) • (g 4 + g (-4)) := explicit_mul_eq h1 hm1 rfl rfl
  have p12 : g 1 * g 2 = (1 / 2 : ℝ) • (g (-1) + g 4) := explicit_mul_eq h1 h2 rfl rfl
  have hx_eq : g 1 * (g 0 * g 1) =
      (1 / 4 : ℝ) • g (-4) + (1 / 4 : ℝ) • g (-1) + (1 / 2 : ℝ) • g 4 := by
    rw [p01, mul_smul_comm, mul_add, p1m1, p12]; module
  have h4_eq : (g 0 * z).toFinsupp 4 = 1 / 2 := by rw [hz, hx_eq]; simp [g]
  have hsupp_m2 : (-2 : ℤ) ∈ z.toFinsupp.support := by
    by_contra hm2_not
    have hzm2 : z.toFinsupp (-2) = 0 := Finsupp.notMem_support_iff.mp hm2_not
    have hm2_val : explicitJordanLeftIdx 1 0 0 (-2) = 4 := by
      rw [explicitJordanLeftIdx_def, h0, fibExplicit_one_zero_re_values.2.2.1]; norm_num
    have h1_val : explicitJordanRightIdx 1 0 0 1 = 2 := by
      rw [explicitJordanRightIdx_def, explicitJordanLeftIdx_def, h0, h1]; norm_num
    have h2_val : explicitJordanRightIdx 1 0 0 2 = 5 := by
      rw [explicitJordanRightIdx_def, explicitJordanLeftIdx_def, h0, h2]; norm_num
    have hzero4 : (g 0 * z).toFinsupp 4 = 0 := by
      rw [zero_mul_coeff_eq, Finsupp.sum]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk2 : k = -2
      · subst hk2; simp [hzm2]
      · have hnl : explicitJordanLeftIdx 1 0 0 k ≠ 4 := fun h ↦
          hk2 (explicitJordanLeftIdx_one_zero_strictAnti.injective (h.trans hm2_val.symm))
        have hnr : explicitJordanRightIdx 1 0 0 k ≠ 4 := by
          rcases le_or_gt k 1 with hle | hgt
          · have : explicitJordanRightIdx 1 0 0 k ≤ 2 := h1_val ▸ (eq_or_lt_of_le hle).elim
              (· ▸ le_rfl) (fun h ↦ (explicitJordanRightIdx_one_zero_strictMono h).le)
            omega
          · have : 5 ≤ explicitJordanRightIdx 1 0 0 k := h2_val ▸
              (eq_or_lt_of_le (show (2 : ℤ) ≤ k by omega)).elim (· ▸ le_rfl)
              (fun h ↦ (explicitJordanRightIdx_one_zero_strictMono h).le)
            omega
        simp [explicitJordanTable_def, hnl, hnr]
    linarith
  obtain ⟨k₀, hk₀_mem, hk₀_max⟩ := z.toFinsupp.support.exists_max_image
    (fun k ↦ |explicitJordanRightIdx 1 0 0 k|) ⟨-2, hsupp_m2⟩
  have hqm2 : |explicitJordanRightIdx 1 0 0 (-2)| = 6 := by
    rw [explicitJordanRightIdx_def, explicitJordanLeftIdx_def, h0,
      fibExplicit_one_zero_re_values.2.2.1]
    norm_num
  have hq_ge : 6 ≤ |explicitJordanRightIdx 1 0 0 k₀| := by
    simpa [hqm2] using hk₀_max (-2) hsupp_m2
  have hk₀_ne : k₀ ≠ 0 := fun h0_eq ↦ by
    rw [h0_eq, explicitJordanRightIdx_self] at hq_ge; norm_num at hq_ge
  have hcoeff_q : (g 0 * z).toFinsupp (explicitJordanRightIdx 1 0 0 k₀) =
      (1 / 2 : ℝ) * z.toFinsupp k₀ := by
    rw [zero_mul_coeff_eq, Finsupp.sum]
    have hk₀_sum : (∑ k ∈ z.toFinsupp.support, z.toFinsupp k * explicitJordanTable ℝ 1 0 0 k
        (explicitJordanRightIdx 1 0 0 k₀)) =
        z.toFinsupp k₀ * explicitJordanTable ℝ 1 0 0 k₀ (explicitJordanRightIdx 1 0 0 k₀) := by
      refine Finset.sum_eq_single k₀ (fun k hk_mem hkne ↦ ?_) (fun h ↦ False.elim (h hk₀_mem))
      have hnl : explicitJordanLeftIdx 1 0 0 k ≠ explicitJordanRightIdx 1 0 0 k₀ := fun heq ↦ by
        rcases eq_or_ne k 0 with rfl | hk_ne0
        · rw [explicitJordanLeftIdx_self] at heq; rw [← heq] at hq_ge; norm_num at hq_ge
        · have hlt := explicitJordan_one_zero_zero_abs_lt hk_ne0
          have hle := hk₀_max k hk_mem; rw [heq] at hlt; omega
      simp [explicitJordanTable_def, hnl,
        explicitJordanRightIdx_one_zero_strictMono.injective.ne hkne]
    rw [hk₀_sum]
    have hnl0 : explicitJordanLeftIdx 1 0 0 k₀ ≠ explicitJordanRightIdx 1 0 0 k₀ := fun heq ↦ by
      have hlt := explicitJordan_one_zero_zero_abs_lt hk₀_ne; rw [heq] at hlt; omega
    simp [explicitJordanTable_def, hnl0, invOf_eq_inv]; ring
  have hzero_outside : (g 0 * z).toFinsupp (explicitJordanRightIdx 1 0 0 k₀) = 0 := by
    rw [hz, hx_eq]
    have hne : ∀ m : ℤ, |m| ≤ 4 → m ≠ explicitJordanRightIdx 1 0 0 k₀ := fun m hm heq ↦ by
      rw [← heq] at hq_ge; exact absurd hq_ge (by omega)
    simp [g, hne (-4) (by norm_num), hne (-1) (by norm_num), hne 4 (by norm_num)]
  exact Finsupp.mem_support_iff.mp hk₀_mem (by linarith [hcoeff_q, hzero_outside])

end SourceNotesAndCounterexamples

end

end Papers.arxiv_2302_04044
