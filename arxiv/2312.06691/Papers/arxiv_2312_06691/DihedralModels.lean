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

public import Papers.arxiv_2312_06691.FrobeniusAction
public import Papers.arxiv_2312_06691.CycleSetYBE
public import TauCeti.GroupTheory.SpecificGroups.Dihedral.Frobenius
public import TauCeti.RepresentationTheory.FrobeniusGroup.Dihedral

/-!
# Odd Dihedral Frobenius Actions, Equivariant Reflection Models, and Dihedral Cycle Sets

This module formalizes in Lean with standard Lean axioms the dihedral Frobenius group properties,
explicit equivariant isomorphism with conjugation on reflections, even-degree counterexample, and
regular dihedral cycle set family from Section 3 of Arpan Kanrar and Wolfgang Rump,
*Involutive Yang-Baxter groups never act as Frobenius groups* (`arXiv:2312.06691v1`).

## Main declarations

- `Papers.«arxiv-2312.06691».isFrobeniusGroup_dihedralGroup`,
  `Papers.«arxiv-2312.06691».frobeniusKernelSubgroup_dihedralSr`,
  `Papers.«arxiv-2312.06691».DihedralReflections`,
  `Papers.«arxiv-2312.06691».isFrobeniusAction_dihedralReflections`: odd dihedral groups $D_{2n}$
  ($n \ge 3$ odd) are Frobenius groups with rotation kernel $\langle r \rangle$ and reflection
  complements $\langle s \rangle$, acting as Frobenius groups on `DihedralReflections n` by
  conjugation.
- `Papers.«arxiv-2312.06691».normalizer_zpowers_dihedralSr`,
  `Papers.«arxiv-2312.06691».reflConjEquivOfStabilizer`,
  `Papers.«arxiv-2312.06691».reflConjEquivOfCardNeTwoMul`,
  `Papers.«arxiv-2312.06691».natCard_eq_two_mul_or_isFrobeniusAction_of_mulEquiv_dihedralGroup`:
  self-normalization of reflection subgroups in $D_{2n}$ ($n$ odd), explicit equivariant
  bijection $g H g^{-1} \mapsto g \cdot x$ between reflections under conjugation and any faithful
  transitive $D_{2n}$-set with stabilizer of order $2$, and the $|X| \in \{2n, n\}$ dichotomy.
- `Papers.«arxiv-2312.06691».Example2Carrier`,
  `Papers.«arxiv-2312.06691».example2PermGroupMulEquiv`: $4$-element irretractable indecomposable
  non-degenerate cycle set with permutation group isomorphic to $D_8$ (even-$n$ counterexample to
  Ramírez's conjecture).
- `Papers.«arxiv-2312.06691».DihedralRegularCycleSet`,
  `Papers.«arxiv-2312.06691».dihedralRegularPermGroupMulEquiv`: $2n$-element indecomposable
  non-degenerate cycle set on $D_{2n}$ with regular permutation group $D_{2n}$.

## Source correspondence

- Proposition 4 (`main.tex` lines 542–554, `\label{p4}`): `isFrobeniusGroup_dihedralGroup`,
  `frobeniusKernelSubgroup_dihedralSr`, `normalizer_zpowers_dihedralSr`,
  `exists_conj_dihedralSr_eq`.
- Theorem 2 (`main.tex` lines 557–571, `\label{t2}`, stabilizer dichotomy and equivariant
  isomorphism with conjugation on reflections): `DihedralReflections`,
  `isFrobeniusAction_dihedralReflections`, `stabilizer_inf_dihedralRotations_eq_bot`,
  `stabilizer_eq_bot_or_exists_zpowers_sr`, `reflConjEquivOfStabilizer`,
  `reflConjEquivOfStabilizer_smul`, `reflConjEquivOfCardNeTwoMul`,
  `isFrobeniusAction_of_natCard_ne_two_mul_of_mulEquiv_dihedralGroup`,
  `natCard_eq_two_mul_or_isFrobeniusAction_dihedralGroup`,
  `natCard_eq_two_mul_or_isFrobeniusAction_of_mulEquiv_dihedralGroup`.
- Example 2 (`main.tex` lines 533–537): `example2Sigma`, `example2CycleSet`, `Example2Carrier`,
  `instIsNondegenerateExample2Carrier`, `isIndecomposable_example2Carrier`,
  `injective_sigma_example2Carrier`, `sigma_mk_zero_self_example2Carrier`,
  `sigma_ne_one_example2Carrier`, `example2PermGroupMulEquiv`,
  `natCard_permGroup_example2Carrier`.
- Regular dihedral cycle set family (`main.tex` lines 521–531 and 557–560):
  `DihedralRegularCycleSet`, `instIsNondegenerateDihedralRegularCycleSet`,
  `isIndecomposable_dihedralRegularCycleSet`, `dihedralRegularPermGroupMulEquiv`,
  `natCard_permGroup_dihedralRegularCycleSet`.
-/

@[expose] public section

namespace Papers.arxiv_2312_06691

/-! ### 1. Odd Dihedral Groups as Frobenius Groups and Reflection Conjugation -/

section OddDihedralFrobenius

/-- For odd $n \ge 3$, the dihedral group $D_{2n}$ of order $2n$ is a Frobenius group. -/
theorem isFrobeniusGroup_dihedralGroup {n : ℕ} (hn : Odd n) (hn3 : 3 ≤ n) :
    IsFrobeniusGroup (DihedralGroup n) := by
  let _ : NeZero n := ⟨by omega⟩
  exact ⟨inferInstance, Subgroup.zpowers (DihedralGroup.sr 0),
    TauCeti.isFrobeniusComplement_zpowers_dihedralSr hn (by omega) 0⟩

/-- For odd $n$, the Frobenius kernel subgroup of any reflection subgroup in $D_{2n}$ is the
rotation subgroup. -/
theorem frobeniusKernelSubgroup_dihedralSr {n : ℕ} (hn : Odd n) (i : ZMod n) :
    let _ : NeZero n := ⟨hn.pos.ne'⟩
    TauCeti.frobeniusKernelSubgroup (TauCeti.isTISubgroup_zpowers_dihedralSr hn i) =
      TauCeti.dihedralRotations n := by
  let _ : NeZero n := ⟨hn.pos.ne'⟩
  exact TauCeti.frobeniusKernelSubgroup_zpowers_dihedralSr hn i

/-- The set of reflections in `DihedralGroup n`, defined as the complement of the rotation
subgroup. -/
def DihedralReflections (n : ℕ) : Set (DihedralGroup n) := {g | g ∉ TauCeti.dihedralRotations n}

/-- Definitional equality for `DihedralReflections`. -/
lemma dihedralReflections_def (n : ℕ) :
    DihedralReflections n = {g | g ∉ TauCeti.dihedralRotations n} := rfl

/-- Membership characterization for `DihedralReflections`. -/
@[simp, grind =] lemma mem_dihedralReflections_iff {n : ℕ} {g : DihedralGroup n} :
    g ∈ DihedralReflections n ↔ g ∉ TauCeti.dihedralRotations n := Iff.rfl

/-- An element of `DihedralGroup n` lies in `DihedralReflections n` if and only if it has the form
`DihedralGroup.sr i`. -/
theorem mem_dihedralReflections_iff_exists_sr {n : ℕ} {g : DihedralGroup n} :
    g ∈ DihedralReflections n ↔ ∃ i : ZMod n, g = DihedralGroup.sr i := by
  cases g <;> simp [mem_dihedralReflections_iff]

/-- Every reflection `DihedralGroup.sr i` belongs to `DihedralReflections n`. -/
lemma sr_mem_dihedralReflections {n : ℕ} (i : ZMod n) :
    DihedralGroup.sr i ∈ DihedralReflections n := TauCeti.sr_notMem_dihedralRotations i

/-- No rotation `DihedralGroup.r i` belongs to `DihedralReflections n`. -/
lemma r_notMem_dihedralReflections {n : ℕ} (i : ZMod n) :
    DihedralGroup.r i ∉ DihedralReflections n := not_not.mpr (TauCeti.r_mem_dihedralRotations i)

/-- Canonical bijection between `DihedralReflections n` and `ZMod n` sending `sr i` to `i`. -/
def dihedralReflectionsEquiv (n : ℕ) : ↥(DihedralReflections n) ≃ ZMod n where
  toFun s := match s.1 with | DihedralGroup.r _ => 0 | DihedralGroup.sr i => i
  invFun i := ⟨DihedralGroup.sr i, sr_mem_dihedralReflections i⟩
  left_inv := by
    rintro ⟨g, hg⟩
    obtain ⟨i, rfl⟩ := mem_dihedralReflections_iff_exists_sr.mp hg
    rfl
  right_inv := by intro _; rfl

/-- Evaluation of `dihedralReflectionsEquiv` on `DihedralGroup.sr i`. -/
@[simp, grind =] lemma dihedralReflectionsEquiv_sr {n : ℕ} (i : ZMod n) :
    dihedralReflectionsEquiv n ⟨DihedralGroup.sr i, sr_mem_dihedralReflections i⟩ = i := rfl

/-- Evaluation of `(dihedralReflectionsEquiv n).symm` on `i : ZMod n`. -/
@[simp, grind =] lemma dihedralReflectionsEquiv_symm_apply {n : ℕ} (i : ZMod n) :
    (dihedralReflectionsEquiv n).symm i = ⟨DihedralGroup.sr i, sr_mem_dihedralReflections i⟩ := rfl

/-- The set of reflections in `DihedralGroup n` has cardinality $n$. -/
theorem natCard_dihedralReflections (n : ℕ) :
    Nat.card ↥(DihedralReflections n) = n :=
  (Nat.card_congr (dihedralReflectionsEquiv n)).trans (Nat.card_zmod n)

private lemma conj_mem_dihedralReflections {n : ℕ} (g : DihedralGroup n)
    {s : DihedralGroup n} (hs : s ∈ DihedralReflections n) :
    g * s * g⁻¹ ∈ DihedralReflections n := fun hrot ↦ by
  have hback := (TauCeti.dihedralRotations_normal n).conj_mem _ hrot g⁻¹
  have hcancel : g⁻¹ * (g * s * g⁻¹) * (g⁻¹)⁻¹ = s := by group
  exact hs (hcancel ▸ hback)

/-- Conjugation scalar action of `DihedralGroup n` on its set of reflections. -/
instance instSMulDihedralReflections (n : ℕ) :
    SMul (DihedralGroup n) ↥(DihedralReflections n) where
  smul g s := ⟨g * s.1 * g⁻¹, by exact conj_mem_dihedralReflections g s.2⟩

/-- Coercion of `g • s` for the conjugation action on `DihedralReflections n`. -/
@[simp, grind =] lemma coe_smul_dihedralReflections {n : ℕ} (g : DihedralGroup n)
    (s : ↥(DihedralReflections n)) :
    ((g • s : ↥(DihedralReflections n)) : DihedralGroup n) = g * (s : DihedralGroup n) * g⁻¹ := rfl

/-- Conjugation `MulAction` of `DihedralGroup n` on its set of reflections. -/
instance instMulActionDihedralReflections (n : ℕ) :
    MulAction (DihedralGroup n) ↥(DihedralReflections n) where
  one_smul s := by exact Subtype.ext (by simp)
  mul_smul g₁ g₂ s := by
    exact Subtype.ext (by simp only [coe_smul_dihedralReflections, mul_inv_rev]; group)

private lemma two_mul_eq_zero_iff_of_odd {n : ℕ} (hn : Odd n) {x : ZMod n} :
    (2 : ZMod n) * x = 0 ↔ x = 0 :=
  let hu : IsUnit (2 : ZMod n) := (ZMod.isUnit_iff_coprime 2 n).mpr (Nat.coprime_two_left.mpr hn)
  ⟨fun h ↦ hu.mul_right_eq_zero.mp h, fun h ↦ by rw [h, mul_zero]⟩

private lemma sr_conj_sr_eq_iff_of_odd {n : ℕ} (hn : Odd n) {k i : ZMod n} :
    DihedralGroup.sr k * DihedralGroup.sr i * (DihedralGroup.sr k)⁻¹ = DihedralGroup.sr i ↔
      i = k := by
  simp only [DihedralGroup.sr_mul_sr, DihedralGroup.inv_sr, DihedralGroup.r_mul_sr,
    DihedralGroup.sr.injEq]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; ring⟩
  have h2 : (2 : ZMod n) * (k - i) = 0 := by linear_combination h
  exact (sub_eq_zero.mp ((two_mul_eq_zero_iff_of_odd hn).mp h2)).symm

/-- The cyclic subgroup generated by `DihedralGroup.sr i` consists solely of `1` and
`DihedralGroup.sr i`. -/
theorem mem_zpowers_dihedralSr_iff {n : ℕ} (i : ZMod n) (g : DihedralGroup n) :
    g ∈ Subgroup.zpowers (DihedralGroup.sr i) ↔ g = 1 ∨ g = DihedralGroup.sr i := by
  rw [Subgroup.mem_zpowers_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨m, rfl⟩
    rcases Int.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · left
      rw [← two_mul, zpow_mul, zpow_ofNat, sq, DihedralGroup.sr_mul_self, one_zpow]
    · right
      rw [zpow_add, zpow_mul, zpow_ofNat, sq, DihedralGroup.sr_mul_self, one_zpow, one_mul,
        zpow_one]
  · rintro (rfl | rfl)
    · exact ⟨0, zpow_zero _⟩
    · exact ⟨1, zpow_one _⟩

/-- For odd $n$, an element $g \in D_{2n}$ fixes the reflection `DihedralGroup.sr i` under
conjugation if and only if $g \in \langle \mathrm{sr}(i) \rangle$. -/
theorem conj_sr_eq_self_iff_mem_zpowers {n : ℕ} (hn : Odd n) (i : ZMod n) (g : DihedralGroup n) :
    g * DihedralGroup.sr i * g⁻¹ = DihedralGroup.sr i ↔
      g ∈ Subgroup.zpowers (DihedralGroup.sr i) := by
  refine ⟨fun h ↦ ?_, fun hg ↦ ?_⟩
  · rcases g with k | k
    · simp only [DihedralGroup.r_mul_sr, DihedralGroup.inv_r, DihedralGroup.sr_mul_r,
        DihedralGroup.sr.injEq] at h
      have h2k : (2 : ZMod n) * k = 0 := by linear_combination -h
      rw [(two_mul_eq_zero_iff_of_odd hn).mp h2k, DihedralGroup.r_zero]
      exact one_mem _
    · exact (sr_conj_sr_eq_iff_of_odd hn).mp h ▸ Subgroup.mem_zpowers (DihedralGroup.sr i)
  · rcases (mem_zpowers_dihedralSr_iff i g).mp hg with rfl | rfl <;> simp

/-- For odd $n$, every reflection subgroup $\langle \mathrm{sr}(i) \rangle \le D_{2n}$ coincides
with its own normalizer in $D_{2n}$. -/
theorem normalizer_zpowers_dihedralSr {n : ℕ} (hn : Odd n) (i : ZMod n) :
    Subgroup.normalizer (Subgroup.zpowers (DihedralGroup.sr i)) =
      Subgroup.zpowers (DihedralGroup.sr i) := by
  refine le_antisymm (fun g hg ↦ ?_) Subgroup.le_normalizer
  have hconj : g * DihedralGroup.sr i * g⁻¹ ∈ Subgroup.zpowers (DihedralGroup.sr i) :=
    (Subgroup.mem_normalizer_iff.mp hg (DihedralGroup.sr i)).mp (Subgroup.mem_zpowers _)
  rcases (mem_zpowers_dihedralSr_iff i _).mp hconj with h1 | hself
  · exact absurd (conj_eq_one_iff.mp h1) (TauCeti.dihedralSr_ne_one i)
  · exact (conj_sr_eq_self_iff_mem_zpowers hn i g).mp hself

/-- For odd $n$, the conjugation stabilizer in $D_{2n}$ of `DihedralGroup.sr i` is
`Subgroup.zpowers (DihedralGroup.sr i)`. -/
theorem stabilizer_dihedralReflection_sr {n : ℕ} (hn : Odd n) (i : ZMod n) :
    MulAction.stabilizer (DihedralGroup n)
        (⟨DihedralGroup.sr i, sr_mem_dihedralReflections i⟩ : ↥(DihedralReflections n)) =
      Subgroup.zpowers (DihedralGroup.sr i) := by
  ext g
  rw [MulAction.mem_stabilizer_iff, Subtype.ext_iff, coe_smul_dihedralReflections]
  exact conj_sr_eq_self_iff_mem_zpowers hn i g

/-- For odd $n$, every reflection `DihedralGroup.sr j` in $D_{2n}$ is conjugate to
`DihedralGroup.sr i`. -/
theorem exists_conj_dihedralSr_eq {n : ℕ} (hn : Odd n) (i j : ZMod n) :
    ∃ g : DihedralGroup n, g * DihedralGroup.sr i * g⁻¹ = DihedralGroup.sr j := by
  obtain ⟨u, hu_coe⟩ : IsUnit (2 : ZMod n) :=
    (ZMod.isUnit_iff_coprime 2 n).mpr (Nat.coprime_two_left.mpr hn)
  let k : ZMod n := (↑u⁻¹ : ZMod n) * (i - j)
  refine ⟨DihedralGroup.r k, ?_⟩
  rw [DihedralGroup.r_mul_sr, DihedralGroup.inv_r, DihedralGroup.sr_mul_r, DihedralGroup.sr.injEq]
  have h2k : (2 : ZMod n) * k = i - j := by rw [← hu_coe, ← mul_assoc, Units.mul_inv, one_mul]
  linear_combination -h2k

/-- For odd $n$, conjugation of `DihedralGroup n` on `DihedralReflections n` is pretransitive. -/
theorem isPretransitive_dihedralReflections {n : ℕ} (hn : Odd n) :
    MulAction.IsPretransitive (DihedralGroup n) ↥(DihedralReflections n) where
  exists_smul_eq s₁ s₂ := by
    obtain ⟨i, hi⟩ := mem_dihedralReflections_iff_exists_sr.mp s₁.2
    obtain ⟨j, hj⟩ := mem_dihedralReflections_iff_exists_sr.mp s₂.2
    obtain ⟨g, hg⟩ := exists_conj_dihedralSr_eq hn i j
    exact ⟨g, Subtype.ext (by rw [coe_smul_dihedralReflections, hi, hj, hg])⟩

/-- For odd $n \ge 3$, conjugation of `DihedralGroup n` on `DihedralReflections n` is faithful. -/
theorem faithfulSMul_dihedralReflections {n : ℕ} (hn : Odd n) (hn3 : 3 ≤ n) :
    FaithfulSMul (DihedralGroup n) ↥(DihedralReflections n) := by
  refine ⟨fun {g₁ g₂} hall ↦ ?_⟩
  suffices h1 : ∀ g : DihedralGroup n,
      (∀ s : ↥(DihedralReflections n), g • s = s) → g = 1 by
    exact (inv_mul_eq_one.mp (h1 (g₂⁻¹ * g₁) fun s ↦ by rw [mul_smul, hall s, inv_smul_smul])).symm
  rintro (k | k) hg
  · have h0 := congrArg Subtype.val (hg ⟨DihedralGroup.sr 0, sr_mem_dihedralReflections 0⟩)
    simp only [coe_smul_dihedralReflections, DihedralGroup.r_mul_sr, DihedralGroup.inv_r,
      DihedralGroup.sr_mul_r, DihedralGroup.sr.injEq] at h0
    have h2k : (2 : ZMod n) * k = 0 := by linear_combination -h0
    rw [(two_mul_eq_zero_iff_of_odd hn).mp h2k, DihedralGroup.r_zero]
  · exfalso
    have hk1 := (sr_conj_sr_eq_iff_of_odd hn).mp
      (congrArg Subtype.val (hg ⟨DihedralGroup.sr (k + 1), sr_mem_dihedralReflections _⟩))
    have h10 : (1 : ZMod n) = 0 := by linear_combination hk1
    have : Fact (1 < n) := ⟨by omega⟩
    exact one_ne_zero h10

/-- For odd $n \ge 3$, conjugation of `DihedralGroup n` on `DihedralReflections n` is a Frobenius
action. -/
theorem isFrobeniusAction_dihedralReflections {n : ℕ} (hn : Odd n) (hn3 : 3 ≤ n) :
    IsFrobeniusAction (DihedralGroup n) ↥(DihedralReflections n) := by
  have : 0 < n := by omega
  refine ⟨isPretransitive_dihedralReflections hn, fun g hg s₁ s₂ hs₁ hs₂ ↦ ?_,
    ⟨DihedralGroup.sr 0, TauCeti.dihedralSr_ne_one 0,
      ⟨DihedralGroup.sr 0, sr_mem_dihedralReflections 0⟩, Subtype.ext (by simp)⟩⟩
  obtain ⟨i, hi⟩ := mem_dihedralReflections_iff_exists_sr.mp s₁.2
  obtain ⟨j, hj⟩ := mem_dihedralReflections_iff_exists_sr.mp s₂.2
  have h₁ := congrArg Subtype.val hs₁
  have h₂ := congrArg Subtype.val hs₂
  rcases g with k | k
  · exfalso
    rw [coe_smul_dihedralReflections, hi, DihedralGroup.r_mul_sr, DihedralGroup.inv_r,
      DihedralGroup.sr_mul_r, DihedralGroup.sr.injEq] at h₁
    have h2k : (2 : ZMod n) * k = 0 := by linear_combination -h₁
    exact hg (by rw [(two_mul_eq_zero_iff_of_odd hn).mp h2k, DihedralGroup.r_zero])
  · rw [coe_smul_dihedralReflections, hi] at h₁
    rw [coe_smul_dihedralReflections, hj] at h₂
    exact Subtype.ext (by
      rw [hi, hj, (sr_conj_sr_eq_iff_of_odd hn).mp h₁, (sr_conj_sr_eq_iff_of_odd hn).mp h₂])

end OddDihedralFrobenius

/-! ### 2. Stabilizer Dichotomy and Equivariant Reflection Isomorphism -/

section DihedralStabilizerDichotomy

/-- Any nonempty pretransitive carrier of a finite dihedral group `DihedralGroup n` ($n \neq 0$)
is finite. -/
theorem finite_of_isPretransitive_dihedralGroup {n : ℕ} {X : Type*} [NeZero n]
    [MulAction (DihedralGroup n) X] [Nonempty X] [MulAction.IsPretransitive (DihedralGroup n) X] :
    Finite X :=
  let ⟨x₀⟩ := ‹Nonempty X›; Finite.of_surjective _ (MulAction.surjective_smul (DihedralGroup n) x₀)

/-- In any faithful pretransitive action of `DihedralGroup n` on $X$, every point stabilizer
intersects the rotation subgroup trivially. -/
theorem stabilizer_inf_dihedralRotations_eq_bot {n : ℕ} {X : Type*}
    [MulAction (DihedralGroup n) X] [FaithfulSMul (DihedralGroup n) X]
    [MulAction.IsPretransitive (DihedralGroup n) X] (x : X) :
    MulAction.stabilizer (DihedralGroup n) x ⊓ TauCeti.dihedralRotations n = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).mpr fun g hg ↦ ?_
  obtain ⟨hgx, hrot⟩ := Subgroup.mem_inf.mp hg
  obtain ⟨i, rfl⟩ := TauCeti.mem_dihedralRotations_iff.mp hrot
  refine eq_of_smul_eq_smul (α := X) fun y ↦ ?_
  rw [one_smul]
  obtain ⟨a, rfl⟩ := MulAction.exists_smul_eq (DihedralGroup n) x y
  have hconj_mem : a⁻¹ * DihedralGroup.r i * a ∈ MulAction.stabilizer (DihedralGroup n) x := by
    cases a with
    | r k =>
      have hcomm : (DihedralGroup.r k)⁻¹ * DihedralGroup.r i * DihedralGroup.r k =
          DihedralGroup.r i := by
        simp only [DihedralGroup.inv_r, DihedralGroup.r_mul_r]; congr 1; ring
      rwa [hcomm]
    | sr k =>
      have hinv : (DihedralGroup.sr k)⁻¹ * DihedralGroup.r i * (DihedralGroup.sr k) =
          (DihedralGroup.r i)⁻¹ := by
        rw [DihedralGroup.inv_sr]
        exact (DihedralGroup.inv_sr k) ▸ TauCeti.conj_eq_inv_of_notMem_dihedralRotations
          (TauCeti.sr_notMem_dihedralRotations k) (TauCeti.r_mem_dihedralRotations i)
      exact hinv ▸ (MulAction.stabilizer (DihedralGroup n) x).inv_mem hgx
  calc DihedralGroup.r i • (a • x)
      = a • ((a⁻¹ * DihedralGroup.r i * a) • x) := by rw [mul_smul, mul_smul, smul_inv_smul]
    _ = a • x := by rw [MulAction.mem_stabilizer_iff.mp hconj_mem]

/-- In any faithful pretransitive action of `DihedralGroup n` on $X$, every point stabilizer is
either trivial or generated by a single reflection `DihedralGroup.sr i`. -/
theorem stabilizer_eq_bot_or_exists_zpowers_sr {n : ℕ} {X : Type*}
    [MulAction (DihedralGroup n) X] [FaithfulSMul (DihedralGroup n) X]
    [MulAction.IsPretransitive (DihedralGroup n) X] (x : X) :
    MulAction.stabilizer (DihedralGroup n) x = ⊥ ∨
      ∃ i : ZMod n,
        MulAction.stabilizer (DihedralGroup n) x = Subgroup.zpowers (DihedralGroup.sr i) := by
  let H := MulAction.stabilizer (DihedralGroup n) x
  have hinf : H ⊓ TauCeti.dihedralRotations n = ⊥ :=
    stabilizer_inf_dihedralRotations_eq_bot (X := X) x
  by_cases hbot : H = ⊥
  · exact Or.inl hbot
  · right
    obtain ⟨⟨g, hgH⟩, hg1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hbot
    have hg_not_rot : g ∉ TauCeti.dihedralRotations n := fun hrot ↦
      hg1 (Subtype.ext
        ((Subgroup.eq_bot_iff_forall _).mp hinf g (Subgroup.mem_inf.mpr ⟨hgH, hrot⟩)))
    obtain ⟨i, rfl⟩ := mem_dihedralReflections_iff_exists_sr.mp hg_not_rot
    refine ⟨i, le_antisymm (fun h hh ↦ ?_) (Subgroup.zpowers_le.mpr hgH)⟩
    rcases h with j | j
    · have hj1 : DihedralGroup.r j = 1 := (Subgroup.eq_bot_iff_forall _).mp hinf _
        (Subgroup.mem_inf.mpr ⟨hh, TauCeti.r_mem_dihedralRotations j⟩)
      exact hj1 ▸ one_mem _
    · have hprod_one : DihedralGroup.sr j * DihedralGroup.sr i = 1 :=
        (Subgroup.eq_bot_iff_forall _).mp hinf _
          (Subgroup.mem_inf.mpr ⟨H.mul_mem hh hgH,
            DihedralGroup.sr_mul_sr j i ▸ TauCeti.r_mem_dihedralRotations (i - j)⟩)
      rw [DihedralGroup.sr_mul_sr, DihedralGroup.one_def, DihedralGroup.r.injEq, sub_eq_zero]
        at hprod_one
      exact hprod_one ▸ Subgroup.mem_zpowers (DihedralGroup.sr i)

/-- Explicit bijection $g \cdot \mathrm{sr}(i) \mapsto g \cdot x$ between the reflections of
`DihedralGroup n` (under conjugation) and any pretransitive `DihedralGroup n`-set $X$ whose
stabilizer at $x$ is $\langle \mathrm{sr}(i) \rangle$ ($n$ odd). -/
noncomputable def reflConjEquivOfStabilizer {n : ℕ} {X : Type*}
    [MulAction (DihedralGroup n) X] [MulAction.IsPretransitive (DihedralGroup n) X]
    (hn : Odd n) {x : X} {i : ZMod n}
    (hx : MulAction.stabilizer (DihedralGroup n) x = Subgroup.zpowers (DihedralGroup.sr i)) :
    ↥(DihedralReflections n) ≃ X :=
  let _ := isPretransitive_dihedralReflections hn
  let s₀ : ↥(DihedralReflections n) := ⟨DihedralGroup.sr i, sr_mem_dihedralReflections i⟩
  let eS : DihedralGroup n ⧸ MulAction.stabilizer (DihedralGroup n) s₀ ≃
      ↥(DihedralReflections n) :=
    Equiv.ofBijective (MulAction.ofQuotientStabilizer (DihedralGroup n) s₀)
      ⟨MulAction.injective_ofQuotientStabilizer _ s₀, fun s ↦
        let ⟨g, hg⟩ := MulAction.exists_smul_eq (DihedralGroup n) s₀ s; ⟨QuotientGroup.mk g, hg⟩⟩
  let eX : DihedralGroup n ⧸ MulAction.stabilizer (DihedralGroup n) x ≃ X :=
    Equiv.ofBijective (MulAction.ofQuotientStabilizer (DihedralGroup n) x)
      ⟨MulAction.injective_ofQuotientStabilizer _ x, fun y ↦
        let ⟨g, hg⟩ := MulAction.exists_smul_eq (DihedralGroup n) x y; ⟨QuotientGroup.mk g, hg⟩⟩
  have hstab : MulAction.stabilizer (DihedralGroup n) s₀ =
      MulAction.stabilizer (DihedralGroup n) x :=
    (stabilizer_dihedralReflection_sr hn i).trans hx.symm
  let eQ : DihedralGroup n ⧸ MulAction.stabilizer (DihedralGroup n) s₀ ≃
      DihedralGroup n ⧸ MulAction.stabilizer (DihedralGroup n) x :=
    { toFun := fun q ↦ Quotient.liftOn' q (fun g ↦ QuotientGroup.mk g) fun _ _ hab ↦
        QuotientGroup.eq.mpr (hstab ▸ QuotientGroup.leftRel_apply.mp hab)
      invFun := fun q ↦ Quotient.liftOn' q (fun g ↦ QuotientGroup.mk g) fun _ _ hab ↦
        QuotientGroup.eq.mpr (hstab.symm ▸ QuotientGroup.leftRel_apply.mp hab)
      left_inv := fun q ↦ Quotient.inductionOn' q fun _ ↦ rfl
      right_inv := fun q ↦ Quotient.inductionOn' q fun _ ↦ rfl }
  eS.symm.trans (eQ.trans eX)

/-- `reflConjEquivOfStabilizer` sends `g • ⟨DihedralGroup.sr i, _⟩` to `g • x`. -/
@[simp, grind =] theorem reflConjEquivOfStabilizer_smul_sr {n : ℕ} {X : Type*}
    [MulAction (DihedralGroup n) X] [MulAction.IsPretransitive (DihedralGroup n) X]
    (hn : Odd n) {x : X} {i : ZMod n}
    (hx : MulAction.stabilizer (DihedralGroup n) x = Subgroup.zpowers (DihedralGroup.sr i))
    (g : DihedralGroup n) :
    reflConjEquivOfStabilizer hn hx
      (g • (⟨DihedralGroup.sr i, sr_mem_dihedralReflections i⟩ : ↥(DihedralReflections n))) =
      g • x := by
  let _ := isPretransitive_dihedralReflections hn
  let s₀ : ↥(DihedralReflections n) := ⟨DihedralGroup.sr i, sr_mem_dihedralReflections i⟩
  let eS : DihedralGroup n ⧸ MulAction.stabilizer (DihedralGroup n) s₀ ≃
      ↥(DihedralReflections n) :=
    Equiv.ofBijective (MulAction.ofQuotientStabilizer (DihedralGroup n) s₀)
      ⟨MulAction.injective_ofQuotientStabilizer _ s₀, fun s ↦
        let ⟨a, ha⟩ := MulAction.exists_smul_eq (DihedralGroup n) s₀ s; ⟨QuotientGroup.mk a, ha⟩⟩
  let eX : DihedralGroup n ⧸ MulAction.stabilizer (DihedralGroup n) x ≃ X :=
    Equiv.ofBijective (MulAction.ofQuotientStabilizer (DihedralGroup n) x)
      ⟨MulAction.injective_ofQuotientStabilizer _ x, fun y ↦
        let ⟨a, ha⟩ := MulAction.exists_smul_eq (DihedralGroup n) x y; ⟨QuotientGroup.mk a, ha⟩⟩
  have hstab : MulAction.stabilizer (DihedralGroup n) s₀ =
      MulAction.stabilizer (DihedralGroup n) x :=
    (stabilizer_dihedralReflection_sr hn i).trans hx.symm
  let eQ : DihedralGroup n ⧸ MulAction.stabilizer (DihedralGroup n) s₀ ≃
      DihedralGroup n ⧸ MulAction.stabilizer (DihedralGroup n) x :=
    { toFun := fun q ↦ Quotient.liftOn' q (fun a ↦ QuotientGroup.mk a) fun _ _ hab ↦
        QuotientGroup.eq.mpr (hstab ▸ QuotientGroup.leftRel_apply.mp hab)
      invFun := fun q ↦ Quotient.liftOn' q (fun a ↦ QuotientGroup.mk a) fun _ _ hab ↦
        QuotientGroup.eq.mpr (hstab.symm ▸ QuotientGroup.leftRel_apply.mp hab)
      left_inv := fun q ↦ Quotient.inductionOn' q fun _ ↦ rfl
      right_inv := fun q ↦ Quotient.inductionOn' q fun _ ↦ rfl }
  have hsymm : eS.symm (g • s₀) = QuotientGroup.mk g := (Equiv.symm_apply_eq eS).mpr rfl
  change eX (eQ (eS.symm (g • s₀))) = g • x
  rw [hsymm]
  rfl

/-- `reflConjEquivOfStabilizer` is `DihedralGroup n`-equivariant. -/
theorem reflConjEquivOfStabilizer_smul {n : ℕ} {X : Type*}
    [MulAction (DihedralGroup n) X] [MulAction.IsPretransitive (DihedralGroup n) X]
    (hn : Odd n) {x : X} {i : ZMod n}
    (hx : MulAction.stabilizer (DihedralGroup n) x = Subgroup.zpowers (DihedralGroup.sr i))
    (g : DihedralGroup n) (s : ↥(DihedralReflections n)) :
    reflConjEquivOfStabilizer hn hx (g • s) = g • reflConjEquivOfStabilizer hn hx s := by
  let _ := isPretransitive_dihedralReflections hn
  let s₀ : ↥(DihedralReflections n) := ⟨DihedralGroup.sr i, sr_mem_dihedralReflections i⟩
  obtain ⟨h, rfl⟩ := MulAction.exists_smul_eq (DihedralGroup n) s₀ s
  rw [← mul_smul, reflConjEquivOfStabilizer_smul_sr, reflConjEquivOfStabilizer_smul_sr, mul_smul]

/-- For odd $n \ge 3$, any nonempty faithful pretransitive action of `DihedralGroup n` on $X$
either has cardinality $|X| = 2n$ (regular action) or has cardinality $|X| = n$ and is a Frobenius
action. -/
theorem natCard_eq_two_mul_or_isFrobeniusAction_dihedralGroup {n : ℕ} {X : Type*}
    (hn : Odd n) (hn3 : 3 ≤ n) [MulAction (DihedralGroup n) X] [FaithfulSMul (DihedralGroup n) X]
    [Nonempty X] [MulAction.IsPretransitive (DihedralGroup n) X] :
    Nat.card X = 2 * n ∨ (Nat.card X = n ∧ IsFrobeniusAction (DihedralGroup n) X) := by
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨x⟩ := ‹Nonempty X›
  have hbij : Function.Bijective (MulAction.ofQuotientStabilizer (DihedralGroup n) x) :=
    ⟨MulAction.injective_ofQuotientStabilizer (DihedralGroup n) x, fun y ↦
      let ⟨g, hg⟩ := MulAction.exists_smul_eq (DihedralGroup n) x y; ⟨QuotientGroup.mk g, hg⟩⟩
  let eQX := Equiv.ofBijective _ hbij
  have hcardX : Nat.card X = (MulAction.stabilizer (DihedralGroup n) x).index := by
    rw [Subgroup.index_eq_card]; exact Nat.card_congr eQX.symm
  have hmul : (MulAction.stabilizer (DihedralGroup n) x).index *
      Nat.card (MulAction.stabilizer (DihedralGroup n) x) = 2 * n := by
    rw [Subgroup.index_mul_card, DihedralGroup.nat_card]
  rcases stabilizer_eq_bot_or_exists_zpowers_sr (n := n) (X := X) x with hbot | ⟨i, hi⟩
  · left
    have hcardH : Nat.card (MulAction.stabilizer (DihedralGroup n) x) = 1 := by
      rw [hbot, Subgroup.card_bot]
    rw [hcardH, mul_one] at hmul
    exact hcardX.trans hmul
  · right
    let f := reflConjEquivOfStabilizer hn hi
    refine ⟨(Nat.card_congr f.symm).trans (natCard_dihedralReflections n),
      (isFrobeniusAction_dihedralReflections hn hn3).map
        (MulEquiv.refl (DihedralGroup n)) f fun g s ↦ reflConjEquivOfStabilizer_smul hn hi g s⟩

/-- In a faithful pretransitive action of `DihedralGroup n` on a type $X$ with $|X| \neq 2n$,
every point stabilizer is generated by a reflection `DihedralGroup.sr i`. -/
theorem exists_stabilizer_eq_zpowers_sr_of_natCard_ne_two_mul {n : ℕ} {X : Type*}
    [MulAction (DihedralGroup n) X] [FaithfulSMul (DihedralGroup n) X]
    [MulAction.IsPretransitive (DihedralGroup n) X]
    (hne : Nat.card X ≠ 2 * n) (x : X) :
    ∃ i : ZMod n,
      MulAction.stabilizer (DihedralGroup n) x = Subgroup.zpowers (DihedralGroup.sr i) := by
  rcases stabilizer_eq_bot_or_exists_zpowers_sr (n := n) (X := X) x with hbot | hex
  · exfalso
    apply hne
    have hbij : Function.Bijective (MulAction.ofQuotientStabilizer (DihedralGroup n) x) :=
      ⟨MulAction.injective_ofQuotientStabilizer (DihedralGroup n) x, fun y ↦
        let ⟨g, hg⟩ := MulAction.exists_smul_eq (DihedralGroup n) x y; ⟨QuotientGroup.mk g, hg⟩⟩
    have hcardX : Nat.card X = (MulAction.stabilizer (DihedralGroup n) x).index := by
      rw [Subgroup.index_eq_card]; exact Nat.card_congr (Equiv.ofBijective _ hbij).symm
    have hmul : (MulAction.stabilizer (DihedralGroup n) x).index *
        Nat.card (MulAction.stabilizer (DihedralGroup n) x) = 2 * n := by
      rw [Subgroup.index_mul_card, DihedralGroup.nat_card]
    have hcardH : Nat.card (MulAction.stabilizer (DihedralGroup n) x) = 1 := by
      rw [hbot, Subgroup.card_bot]
    rw [hcardH, mul_one] at hmul
    exact hcardX.trans hmul
  · exact hex

/-- For odd $n \ge 3$, if a group $G$ isomorphic to `DihedralGroup n` via $e : G \simeq^* D_{2n}$
acts faithfully and pretransitively on a nonempty set $X$ with $|X| \neq 2n$, then $X$ is
$G$-equivariantly equivalent to the reflections of $D_{2n}$ acting by conjugation via $e$. -/
noncomputable def reflConjEquivOfCardNeTwoMul {n : ℕ} {G X : Type*} [Group G]
    [MulAction G X] [FaithfulSMul G X] [Nonempty X] [MulAction.IsPretransitive G X]
    (hn : Odd n) (e : G ≃* DihedralGroup n) (hne : Nat.card X ≠ 2 * n) :
    ↥(DihedralReflections n) ≃ X :=
  let actD : MulAction (DihedralGroup n) X := MulAction.compHom X e.symm.toMonoidHom
  have hfaithD : @FaithfulSMul (DihedralGroup n) X actD.toSMul :=
    { eq_of_smul_eq_smul := fun h ↦ e.symm.injective (eq_of_smul_eq_smul fun x ↦ h x) }
  have htransD : @MulAction.IsPretransitive (DihedralGroup n) X actD.toSMul :=
    { exists_smul_eq := fun x y ↦ by
        obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G x y
        exact ⟨e g, by change e.symm (e g) • x = y; rw [e.symm_apply_apply, hg]⟩ }
  let x₀ : X := Classical.arbitrary X
  have hex : ∃ i : ZMod n,
      @MulAction.stabilizer (DihedralGroup n) X _ actD x₀ =
        Subgroup.zpowers (DihedralGroup.sr i) :=
    @exists_stabilizer_eq_zpowers_sr_of_natCard_ne_two_mul n X actD hfaithD htransD hne x₀
  @reflConjEquivOfStabilizer n X actD htransD hn x₀ (Classical.choose hex)
    (Classical.choose_spec hex)

/-- `reflConjEquivOfCardNeTwoMul` intertwines the conjugation action of $e(g) \in D_{2n}$ on
reflections with the $G$-action of $g$ on $X$. -/
theorem reflConjEquivOfCardNeTwoMul_smul {n : ℕ} {G X : Type*} [Group G]
    [MulAction G X] [FaithfulSMul G X] [Nonempty X] [MulAction.IsPretransitive G X]
    (hn : Odd n) (e : G ≃* DihedralGroup n) (hne : Nat.card X ≠ 2 * n)
    (g : G) (s : ↥(DihedralReflections n)) :
    reflConjEquivOfCardNeTwoMul hn e hne (e g • s) =
      g • reflConjEquivOfCardNeTwoMul hn e hne s := by
  let actD : MulAction (DihedralGroup n) X := MulAction.compHom X e.symm.toMonoidHom
  have hfaithD : @FaithfulSMul (DihedralGroup n) X actD.toSMul :=
    { eq_of_smul_eq_smul := fun h ↦ e.symm.injective (eq_of_smul_eq_smul fun x ↦ h x) }
  have htransD : @MulAction.IsPretransitive (DihedralGroup n) X actD.toSMul :=
    { exists_smul_eq := fun x y ↦ by
        obtain ⟨g', hg'⟩ := MulAction.exists_smul_eq G x y
        exact ⟨e g', by change e.symm (e g') • x = y; rw [e.symm_apply_apply, hg']⟩ }
  let x₀ : X := Classical.arbitrary X
  have hex : ∃ i : ZMod n,
      @MulAction.stabilizer (DihedralGroup n) X _ actD x₀ =
        Subgroup.zpowers (DihedralGroup.sr i) :=
    @exists_stabilizer_eq_zpowers_sr_of_natCard_ne_two_mul n X actD hfaithD htransD hne x₀
  have hsmulD := @reflConjEquivOfStabilizer_smul n X actD htransD hn x₀
    (Classical.choose hex) (Classical.choose_spec hex) (e g) s
  change reflConjEquivOfCardNeTwoMul hn e hne (e g • s) =
    e.symm (e g) • reflConjEquivOfCardNeTwoMul hn e hne s at hsmulD
  rwa [e.symm_apply_apply] at hsmulD

/-- For odd $n \ge 3$, if a group $G$ isomorphic to `DihedralGroup n` acts faithfully and
pretransitively on a nonempty type $X$ with $|X| \neq 2n$, then $|X| = n$ and $G$ acts as a
Frobenius group on $X$. -/
theorem isFrobeniusAction_of_natCard_ne_two_mul_of_mulEquiv_dihedralGroup {n : ℕ} {G X : Type*}
    [Group G] [MulAction G X] [FaithfulSMul G X] [Nonempty X] [MulAction.IsPretransitive G X]
    (hn : Odd n) (hn3 : 3 ≤ n) (e : G ≃* DihedralGroup n) (hne : Nat.card X ≠ 2 * n) :
    Nat.card X = n ∧ IsFrobeniusAction G X := by
  let f := reflConjEquivOfCardNeTwoMul hn e hne
  refine ⟨(Nat.card_congr f.symm).trans (natCard_dihedralReflections n),
    (isFrobeniusAction_dihedralReflections hn hn3).map e.symm f fun d s ↦ ?_⟩
  simpa [e.apply_symm_apply] using reflConjEquivOfCardNeTwoMul_smul hn e hne (e.symm d) s

/-- For odd $n \ge 3$, if a group $G$ isomorphic to `DihedralGroup n` acts faithfully and
pretransitively on a nonempty type $X$, then $X$ is finite and either $|X| = 2n$ or $|X| = n$ with
`IsFrobeniusAction G X`. -/
theorem natCard_eq_two_mul_or_isFrobeniusAction_of_mulEquiv_dihedralGroup {n : ℕ} {G X : Type*}
    [Group G] [MulAction G X] [FaithfulSMul G X] [Nonempty X] [MulAction.IsPretransitive G X]
    (hn : Odd n) (hn3 : 3 ≤ n) (e : G ≃* DihedralGroup n) :
    Finite X ∧ (Nat.card X = 2 * n ∨ (Nat.card X = n ∧ IsFrobeniusAction G X)) := by
  let _ : NeZero n := ⟨by omega⟩
  let actD : MulAction (DihedralGroup n) X := MulAction.compHom X e.symm.toMonoidHom
  have htransD : @MulAction.IsPretransitive (DihedralGroup n) X actD.toSMul :=
    { exists_smul_eq := fun x y ↦ by
        obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G x y
        exact ⟨e g, by change e.symm (e g) • x = y; rw [e.symm_apply_apply, hg]⟩ }
  refine ⟨@finite_of_isPretransitive_dihedralGroup n X _ actD _ htransD, ?_⟩
  by_cases h2n : Nat.card X = 2 * n
  · exact Or.inl h2n
  · exact Or.inr (isFrobeniusAction_of_natCard_ne_two_mul_of_mulEquiv_dihedralGroup hn hn3 e h2n)

end DihedralStabilizerDichotomy

/-! ### 3. Even-Degree Counterexample to Ramírez's Conjecture -/

section Example2Counterexample

/-- Left multiplication permutations on `Fin 4` corresponding to $1 \mapsto (2, 4)$,
$2 \mapsto (1, 2, 3, 4)$, $3 \mapsto (1, 4, 3, 2)$, and $4 \mapsto (1, 3)$ in $1$-indexed cycle
notation. -/
def example2Sigma : Fin 4 → Equiv.Perm (Fin 4)
  | 0 => Equiv.swap 1 3
  | 1 => Equiv.addRight 1
  | 2 => (Equiv.addRight 1).symm
  | 3 => Equiv.swap 0 2

/-- Definitional case decomposition of `example2Sigma`. -/
lemma example2Sigma_def (x : Fin 4) :
    example2Sigma x = match x with
      | 0 => Equiv.swap 1 3 | 1 => Equiv.addRight 1
      | 2 => (Equiv.addRight 1).symm | 3 => Equiv.swap 0 2 := by cases x using Fin.cases <;> rfl

/-- Explicit `YangBaxter.CycleSet` structure on `Fin 4` determined by `example2Sigma`. -/
@[instance_reducible] def example2CycleSet : YangBaxter.CycleSet (Fin 4) where
  sigma := example2Sigma
  cycle_eq := by decide

/-- Dedicated $4$-element wrapper carrier for the even-degree dihedral counterexample, avoiding
typeclass diamond collisions with other cycle set structures on `Fin 4`. -/
@[ext] structure Example2Carrier where
  /-- Underlying index in `Fin 4`. -/
  mk ::
  /-- Underlying `Fin 4` coordinate. -/
  val : Fin 4
  deriving DecidableEq

/-- Canonical equivalence between `Example2Carrier` and `Fin 4`. -/
def Example2Carrier.equivFin4 : Example2Carrier ≃ Fin 4 :=
  ⟨Example2Carrier.val, Example2Carrier.mk, by intro _; rfl, by intro _; rfl⟩

/-- `Example2Carrier` is finite with $4$ elements. -/
instance instFintypeExample2Carrier : Fintype Example2Carrier :=
  Fintype.ofEquiv (Fin 4) Example2Carrier.equivFin4.symm

/-- `Example2Carrier` has cardinality $4$. -/
theorem natCard_example2Carrier : Nat.card Example2Carrier = 4 := by
  rw [Nat.card_congr Example2Carrier.equivFin4, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The cardinality of `Example2Carrier` is distinct from $2 \cdot 4 = 8$. -/
theorem natCard_example2Carrier_ne_two_mul_four : Nat.card Example2Carrier ≠ 2 * 4 := by
  rw [natCard_example2Carrier]; decide

/-- Canonical `YangBaxter.CycleSet` instance on `Example2Carrier` transported from
`example2Sigma`. -/
instance instCycleSetExample2Carrier : YangBaxter.CycleSet Example2Carrier where
  sigma x := ⟨fun y ↦ ⟨example2Sigma x.val y.val⟩, fun y ↦ ⟨(example2Sigma x.val).symm y.val⟩,
    by intro y; exact Example2Carrier.ext ((example2Sigma x.val).symm_apply_apply _),
    by intro y; exact Example2Carrier.ext ((example2Sigma x.val).apply_symm_apply _)⟩
  cycle_eq x y z := by
    exact Example2Carrier.ext <| (by decide : ∀ a b c : Fin 4,
      example2Sigma (example2Sigma a b) (example2Sigma a c) =
        example2Sigma (example2Sigma b a) (example2Sigma b c)) x.val y.val z.val

/-- Cycle set multiplication on `Example2Carrier.mk` elements. -/
@[simp, grind =] lemma example2Carrier_sigma_mk (x y : Fin 4) :
    YangBaxter.CycleSet.sigma (Example2Carrier.mk x) (Example2Carrier.mk y) =
      Example2Carrier.mk (example2Sigma x y) := rfl

/-- Underlying `Fin 4` coordinate of `YangBaxter.CycleSet.sigma x y` in `Example2Carrier`. -/
@[simp, grind =] lemma example2Carrier_val_sigma (x y : Example2Carrier) :
    (YangBaxter.CycleSet.sigma x y).val = example2Sigma x.val y.val := rfl

/-- `Example2Carrier` is a non-degenerate cycle set. -/
instance instIsNondegenerateExample2Carrier :
    YangBaxter.CycleSet.IsNondegenerate Example2Carrier :=
  YangBaxter.CycleSet.isNondegenerate_iff_injective.mpr fun x y hxy ↦ Example2Carrier.ext <|
    (by decide : ∀ a b : Fin 4, example2Sigma a a = example2Sigma b b → a = b) x.val y.val
      (congrArg Example2Carrier.val hxy)

/-- `Example2Carrier` is an indecomposable cycle set. -/
theorem isIndecomposable_example2Carrier :
    YangBaxter.CycleSet.IsIndecomposable Example2Carrier := by
  refine ⟨⟨Example2Carrier.mk 0⟩, ⟨fun x y ↦ ?_⟩⟩
  obtain ⟨k, hk⟩ := (by decide : ∀ a b : Fin 4, ∃ k : Fin 4, (example2Sigma 1 ^ k.val) a = b)
    x.val y.val
  refine ⟨⟨YangBaxter.CycleSet.sigma (Example2Carrier.mk 1),
    YangBaxter.CycleSet.sigma_mem_permGroup _⟩ ^ k.val, Example2Carrier.ext ?_⟩
  have hpow : ∀ n : ℕ, ∀ z : Fin 4,
      (((YangBaxter.CycleSet.sigma (Example2Carrier.mk 1)) ^ n : Equiv.Perm Example2Carrier)
        (Example2Carrier.mk z)).val = (example2Sigma 1 ^ n) z := fun n ↦ by
    induction n with
    | zero => exact fun _ ↦ rfl
    | succ n ih =>
      intro z; rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
        example2Carrier_val_sigma, ih]
  exact (hpow k.val x.val).trans hk

/-- `Example2Carrier` is irretractable: its left-multiplication map $\sigma$ is injective. -/
theorem injective_sigma_example2Carrier :
    Function.Injective
      (YangBaxter.CycleSet.sigma : Example2Carrier → Equiv.Perm Example2Carrier) := fun x y hxy ↦
  Example2Carrier.ext <|
    (by decide : ∀ a b : Fin 4, example2Sigma a 0 = example2Sigma b 0 → a = b) x.val y.val
      (congrArg Example2Carrier.val (Equiv.congr_fun hxy (Example2Carrier.mk 0)))

/-- In `Example2Carrier`, the element `mk 0` satisfies $0 \cdot 0 = 0$. -/
theorem sigma_mk_zero_self_example2Carrier :
    YangBaxter.CycleSet.sigma (Example2Carrier.mk 0) (Example2Carrier.mk 0) =
      Example2Carrier.mk 0 := by ext; decide

/-- Every left multiplication $\sigma(y)$ on `Example2Carrier` is distinct from the identity
permutation. -/
theorem sigma_ne_one_example2Carrier (y : Example2Carrier) :
    YangBaxter.CycleSet.sigma y ≠ 1 := fun hy ↦ by
  obtain ⟨z, hz⟩ := (by decide : ∀ a : Fin 4, ∃ z : Fin 4, example2Sigma a z ≠ z) y.val
  exact hz (congrArg Example2Carrier.val (Equiv.congr_fun hy (Example2Carrier.mk z)))

/-- Explicit group isomorphism between the permutation group of `Example2Carrier` and the dihedral
group `DihedralGroup 4` of order $8$. -/
noncomputable def example2PermGroupMulEquiv :
    YangBaxter.CycleSet.permGroup Example2Carrier ≃* DihedralGroup 4 := by
  let G := YangBaxter.CycleSet.permGroup Example2Carrier
  let s : G := ⟨YangBaxter.CycleSet.sigma (Example2Carrier.mk 0),
    YangBaxter.CycleSet.sigma_mem_permGroup _⟩
  let c : G := ⟨YangBaxter.CycleSet.sigma (Example2Carrier.mk 1),
    YangBaxter.CycleSet.sigma_mem_permGroup _⟩
  let t : G := s * c
  have hs : s * s = 1 := Subtype.ext (Equiv.ext fun z ↦ Example2Carrier.ext <|
    (by decide : ∀ a : Fin 4, (example2Sigma 0 * example2Sigma 0) a = a) z.val)
  have ht : t * t = 1 := Subtype.ext (Equiv.ext fun z ↦ Example2Carrier.ext <|
    (by decide : ∀ a : Fin 4,
      (example2Sigma 0 * example2Sigma 1 * (example2Sigma 0 * example2Sigma 1)) a = a) z.val)
  have hs1 : s ≠ 1 := fun h ↦ sigma_ne_one_example2Carrier (Example2Carrier.mk 0)
    (congrArg Subtype.val h)
  have ht1 : t ≠ 1 := fun h ↦ absurd (congrArg Example2Carrier.val
    (Equiv.congr_fun (congrArg Subtype.val h) (Example2Carrier.mk 0))) (by decide)
  have hst : s * t = c := by change s * (s * c) = c; rw [← mul_assoc, hs, one_mul]
  have hord : orderOf (s * t) = 4 := by
    rw [hst]
    have hc4 : c ^ 4 = 1 := Subtype.ext (Equiv.ext fun z ↦ Example2Carrier.ext <|
      (by decide : ∀ a : Fin 4, (example2Sigma 1 ^ 4) a = a) z.val)
    have hdvd : orderOf c ∣ 4 := orderOf_dvd_of_pow_eq_one hc4
    have hle := Nat.le_of_dvd (by decide) hdvd; have hpos := orderOf_pos c
    have hc2 : c ^ 2 ≠ 1 := fun h ↦ absurd (congrArg Example2Carrier.val
      (Equiv.congr_fun (congrArg Subtype.val h) (Example2Carrier.mk 0))) (by decide)
    have ho1 : orderOf c ≠ 1 := fun ho ↦ hc2 (by rw [sq, ← pow_one c, ← ho, pow_orderOf_eq_one,
      mul_one])
    have ho2 : orderOf c ≠ 2 := fun ho ↦ hc2 (by rw [← ho, pow_orderOf_eq_one])
    have ho3 : orderOf c ≠ 3 := fun ho ↦ absurd (ho ▸ hdvd) (by decide)
    omega
  have hgen : Subgroup.closure ({s, t} : Set G) = ⊤ := by
    refine top_unique fun g _ ↦ ?_
    have hs_mem : s ∈ Subgroup.closure ({s, t} : Set G) := Subgroup.subset_closure (by simp)
    have ht_mem : t ∈ Subgroup.closure ({s, t} : Set G) := Subgroup.subset_closure (by simp)
    have hc_mem : c ∈ Subgroup.closure ({s, t} : Set G) := hst ▸ mul_mem hs_mem ht_mem
    have hsub : Set.range (YangBaxter.CycleSet.sigma : Example2Carrier → Equiv.Perm Example2Carrier)
        ⊆ Subtype.val '' (Subgroup.closure ({s, t} : Set G) : Set G) := by
      rintro _ ⟨⟨i, hi⟩, rfl⟩
      match i, hi with
      | 0, _ => exact ⟨s, hs_mem, rfl⟩
      | 1, _ => exact ⟨c, hc_mem, rfl⟩
      | 2, _ => exact ⟨c⁻¹, inv_mem hc_mem, Equiv.ext fun z ↦ Example2Carrier.ext
          (((by decide : ∀ a : Fin 4, (example2Sigma 1)⁻¹ a = example2Sigma 2 a) z.val).symm)⟩
      | 3, _ =>
        refine ⟨s * c ^ 2, mul_mem hs_mem (pow_mem hc_mem 2),
          Equiv.ext fun z ↦ Example2Carrier.ext ?_⟩
        rw [sq, Subgroup.coe_mul, Subgroup.coe_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
          example2Carrier_val_sigma, example2Carrier_val_sigma, example2Carrier_val_sigma,
          example2Carrier_val_sigma]
        exact (by decide : ∀ a : Fin 4,
          example2Sigma 0 (example2Sigma 1 (example2Sigma 1 a)) = example2Sigma 3 a) z.val
    have hcl : YangBaxter.CycleSet.permGroup Example2Carrier ≤
        (Subgroup.closure ({s, t} : Set G)).map G.subtype :=
      (Subgroup.closure_le _).mpr (by simpa using hsub)
    obtain ⟨u, hu, hval⟩ := hcl g.2; exact Subtype.ext hval ▸ hu
  exact (TauCeti.dihedralGroupMulEquiv hs ht hs1 ht1 hord hgen).symm

/-- The permutation group of `Example2Carrier` has order $8$. -/
@[simp, grind =] theorem natCard_permGroup_example2Carrier :
    Nat.card (YangBaxter.CycleSet.permGroup Example2Carrier) = 8 := by
  rw [Nat.card_congr example2PermGroupMulEquiv.toEquiv, DihedralGroup.nat_card]

end Example2Counterexample

/-! ### 4. Regular Dihedral Cycle Set Family (`DihedralRegularCycleSet n`) -/

section DihedralRegularFamily

/-- Wrapper carrier on `DihedralGroup n` equipped with the $2n$-element regular dihedral cycle set
structure in which rotations act on the left by `sr 0` and reflections act on the left by `sr 1`. -/
@[ext] structure DihedralRegularCycleSet (n : ℕ) where
  /-- Wrap an element of `DihedralGroup n` into `DihedralRegularCycleSet n`. -/
  ofDihedral ::
  /-- Underlying element of `DihedralGroup n`. -/
  toDihedral : DihedralGroup n
  deriving DecidableEq

/-- Canonical equivalence between `DihedralRegularCycleSet n` and `DihedralGroup n`. -/
def DihedralRegularCycleSet.equivDihedral (n : ℕ) :
    DihedralRegularCycleSet n ≃ DihedralGroup n :=
  ⟨DihedralRegularCycleSet.toDihedral, DihedralRegularCycleSet.ofDihedral,
    by intro _; rfl, by intro _; rfl⟩

/-- For $n \neq 0$, `DihedralRegularCycleSet n` is finite. -/
instance instFintypeDihedralRegularCycleSet (n : ℕ) [NeZero n] :
    Fintype (DihedralRegularCycleSet n) :=
  Fintype.ofEquiv (DihedralGroup n) (DihedralRegularCycleSet.equivDihedral n).symm

/-- `DihedralRegularCycleSet n` is nontrivial for every $n \in \mathbb{N}$. -/
instance instNontrivialDihedralRegularCycleSet (n : ℕ) : Nontrivial (DihedralRegularCycleSet n) :=
  ⟨⟨⟨DihedralGroup.r 0⟩, ⟨DihedralGroup.sr 0⟩, fun h ↦ by injection h with h'; injection h'⟩⟩

/-- `DihedralRegularCycleSet n` has cardinality $2n$. -/
@[simp, grind =] theorem natCard_dihedralRegularCycleSet (n : ℕ) :
    Nat.card (DihedralRegularCycleSet n) = 2 * n :=
  (Nat.card_congr (DihedralRegularCycleSet.equivDihedral n)).trans DihedralGroup.nat_card

/-- Left regular action of `DihedralGroup n` on `DihedralRegularCycleSet n` as a group
homomorphism into `Equiv.Perm (DihedralRegularCycleSet n)`. -/
def dihedralRegularLeftHom (n : ℕ) :
    DihedralGroup n →* Equiv.Perm (DihedralRegularCycleSet n) where
  toFun g := ⟨fun z ↦ ⟨g * z.toDihedral⟩, fun z ↦ ⟨g⁻¹ * z.toDihedral⟩,
    by intro z; exact DihedralRegularCycleSet.ext (inv_mul_cancel_left g z.toDihedral),
    by intro z; exact DihedralRegularCycleSet.ext (mul_inv_cancel_left g z.toDihedral)⟩
  map_one' := by exact Equiv.ext fun z ↦ DihedralRegularCycleSet.ext (one_mul z.toDihedral)
  map_mul' g₁ g₂ := by
    exact Equiv.ext fun z ↦ DihedralRegularCycleSet.ext (mul_assoc g₁ g₂ z.toDihedral)

/-- Left regular representation `dihedralRegularLeftHom n` is injective. -/
theorem dihedralRegularLeftHom_injective (n : ℕ) :
    Function.Injective (dihedralRegularLeftHom n) := fun g₁ g₂ h ↦ by
  simpa only [dihedralRegularLeftHom, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.coe_fn_mk, mul_one]
    using congrArg DihedralRegularCycleSet.toDihedral (Equiv.congr_fun h ⟨1⟩)

/-- Generator map assigning `sr 0` to rotations and `sr 1` to reflections. -/
def dihedralRegularGenerator {n : ℕ} : DihedralRegularCycleSet n → DihedralGroup n
  | ⟨DihedralGroup.r _⟩ => DihedralGroup.sr 0 | ⟨DihedralGroup.sr _⟩ => DihedralGroup.sr 1

/-- Canonical `YangBaxter.CycleSet` structure on `DihedralRegularCycleSet n`: rotations act by left
multiplication by `sr 0`, and reflections act by left multiplication by `sr 1`. -/
instance instCycleSetDihedralRegularCycleSet (n : ℕ) :
    YangBaxter.CycleSet (DihedralRegularCycleSet n) where
  sigma x := dihedralRegularLeftHom n (dihedralRegularGenerator x)
  cycle_eq := by
    rintro ⟨i | i⟩ ⟨j | j⟩ ⟨z⟩ <;> apply DihedralRegularCycleSet.ext <;>
      simp [dihedralRegularGenerator, dihedralRegularLeftHom, ← mul_assoc]

/-- Left cycle set multiplication by a rotation `DihedralGroup.r i` in
`DihedralRegularCycleSet n`. -/
@[simp, grind =] lemma dihedralRegularCycleSet_sigma_r {n : ℕ} (i : ZMod n)
    (z : DihedralRegularCycleSet n) :
    YangBaxter.CycleSet.sigma (DihedralRegularCycleSet.ofDihedral (DihedralGroup.r i)) z =
      DihedralRegularCycleSet.ofDihedral (DihedralGroup.sr 0 * z.toDihedral) := rfl

/-- Left cycle set multiplication by a reflection `DihedralGroup.sr i` in
`DihedralRegularCycleSet n`. -/
@[simp, grind =] lemma dihedralRegularCycleSet_sigma_sr {n : ℕ} (i : ZMod n)
    (z : DihedralRegularCycleSet n) :
    YangBaxter.CycleSet.sigma (DihedralRegularCycleSet.ofDihedral (DihedralGroup.sr i)) z =
      DihedralRegularCycleSet.ofDihedral (DihedralGroup.sr 1 * z.toDihedral) := rfl

private def dihedralRegularSqInv {n : ℕ} :
    DihedralRegularCycleSet n → DihedralRegularCycleSet n
  | ⟨DihedralGroup.r i⟩ => ⟨DihedralGroup.sr (i + 1)⟩ | ⟨DihedralGroup.sr i⟩ => ⟨DihedralGroup.r i⟩

/-- `DihedralRegularCycleSet n` is a non-degenerate cycle set for every $n \in \mathbb{N}$. -/
instance instIsNondegenerateDihedralRegularCycleSet (n : ℕ) :
    YangBaxter.CycleSet.IsNondegenerate (DihedralRegularCycleSet n) where
  bijective_sqMap := Function.bijective_iff_has_inverse.mpr
    ⟨dihedralRegularSqInv,
      by rintro ⟨i | i⟩ <;> simp [YangBaxter.CycleSet.sqMap_apply, dihedralRegularSqInv],
      by rintro ⟨i | i⟩ <;> simp [YangBaxter.CycleSet.sqMap_apply, dihedralRegularSqInv]⟩

private lemma closure_sr_zero_sr_one_eq_top (n : ℕ) :
    Subgroup.closure ({DihedralGroup.sr 0, DihedralGroup.sr 1} : Set (DihedralGroup n)) = ⊤ := by
  let S := Subgroup.closure ({DihedralGroup.sr 0, DihedralGroup.sr 1} : Set (DihedralGroup n))
  have h0 : DihedralGroup.sr (0 : ZMod n) ∈ S := Subgroup.subset_closure (by simp)
  have h1 : DihedralGroup.sr (1 : ZMod n) ∈ S := Subgroup.subset_closure (by simp)
  have hr1 : DihedralGroup.r (1 : ZMod n) ∈ S := by
    have hmul : DihedralGroup.sr (0 : ZMod n) * DihedralGroup.sr 1 = DihedralGroup.r 1 := by simp
    exact hmul ▸ mul_mem h0 h1
  have hr : ∀ i : ZMod n, DihedralGroup.r i ∈ S := fun i ↦ by
    have hz : (DihedralGroup.r 1 : DihedralGroup n) ^ (ZMod.cast i : ℤ) = DihedralGroup.r i := by
      rw [DihedralGroup.r_one_zpow, ZMod.intCast_zmod_cast]
    exact hz ▸ zpow_mem hr1 (ZMod.cast i : ℤ)
  refine top_unique fun g _ ↦ ?_
  rcases g with i | i
  · exact hr i
  · have hsr : DihedralGroup.sr (0 : ZMod n) * DihedralGroup.r i = DihedralGroup.sr i := by simp
    exact hsr ▸ mul_mem h0 (hr i)

/-- The image of the left regular representation on `DihedralRegularCycleSet n` coincides with its
cycle set permutation group. -/
theorem range_dihedralRegularLeftHom_eq_permGroup (n : ℕ) :
    (dihedralRegularLeftHom n).range =
      YangBaxter.CycleSet.permGroup (DihedralRegularCycleSet n) := by
  refine le_antisymm ?_ ((Subgroup.closure_le _).mpr fun _ ⟨x, hx⟩ ↦
    hx ▸ ⟨dihedralRegularGenerator x, rfl⟩)
  rintro _ ⟨g, rfl⟩
  have hg : g ∈ Subgroup.closure
      ({DihedralGroup.sr 0, DihedralGroup.sr 1} : Set (DihedralGroup n)) := by
    rw [closure_sr_zero_sr_one_eq_top n]; exact Subgroup.mem_top g
  refine Subgroup.closure_induction ?_ (by rw [map_one]; exact one_mem _)
    (fun _ _ _ _ ha hb ↦ by rw [map_mul]; exact mul_mem ha hb)
    (fun _ _ ha ↦ by rw [map_inv]; exact inv_mem ha) hg
  rintro _ (rfl | rfl)
  · exact YangBaxter.CycleSet.sigma_mem_permGroup
      (DihedralRegularCycleSet.ofDihedral (DihedralGroup.r 0))
  · exact YangBaxter.CycleSet.sigma_mem_permGroup
      (DihedralRegularCycleSet.ofDihedral (DihedralGroup.sr 0))

/-- `DihedralRegularCycleSet n` is an indecomposable cycle set for every $n \in \mathbb{N}$. -/
theorem isIndecomposable_dihedralRegularCycleSet (n : ℕ) :
    YangBaxter.CycleSet.IsIndecomposable (DihedralRegularCycleSet n) := by
  refine ⟨⟨⟨1⟩⟩, ⟨fun x y ↦ ?_⟩⟩
  have hmem : dihedralRegularLeftHom n (y.toDihedral * x.toDihedral⁻¹) ∈
      YangBaxter.CycleSet.permGroup (DihedralRegularCycleSet n) :=
    (range_dihedralRegularLeftHom_eq_permGroup n) ▸ ⟨y.toDihedral * x.toDihedral⁻¹, rfl⟩
  exact ⟨⟨_, hmem⟩, DihedralRegularCycleSet.ext (inv_mul_cancel_right y.toDihedral x.toDihedral)⟩

/-- Explicit group isomorphism between the permutation group of `DihedralRegularCycleSet n` and
`DihedralGroup n`, for every $n \in \mathbb{N}$. -/
noncomputable def dihedralRegularPermGroupMulEquiv (n : ℕ) :
    YangBaxter.CycleSet.permGroup (DihedralRegularCycleSet n) ≃* DihedralGroup n :=
  ((MulEquiv.ofBijective (dihedralRegularLeftHom n).rangeRestrict
      ⟨by intro a b h; exact dihedralRegularLeftHom_injective n (congrArg Subtype.val h),
       by rintro ⟨_, g, rfl⟩; exact ⟨g, rfl⟩⟩).trans
    (MulEquiv.subgroupCongr (range_dihedralRegularLeftHom_eq_permGroup n))).symm

/-- The permutation group of `DihedralRegularCycleSet n` has order $2n$. -/
@[simp, grind =] theorem natCard_permGroup_dihedralRegularCycleSet (n : ℕ) :
    Nat.card (YangBaxter.CycleSet.permGroup (DihedralRegularCycleSet n)) = 2 * n :=
  (Nat.card_congr (dihedralRegularPermGroupMulEquiv n).toEquiv).trans DihedralGroup.nat_card

end DihedralRegularFamily

end Papers.arxiv_2312_06691
