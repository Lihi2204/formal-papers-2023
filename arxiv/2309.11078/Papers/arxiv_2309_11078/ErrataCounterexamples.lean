module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulderico Dardano, Bruno Dinis, Giuseppina
   Terzo, "Assemblies as Semigroups", arXiv:2309.11078, https://arxiv.org/abs/2309.11078.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Fin
public import Papers.arxiv_2309_11078.Examples

/-!
# Counterexamples for Statement Discrepancies in *Assemblies as Semigroups*

Compiling Lean 4 counterexamples on genuine semigroup and assembly carriers for the unamended
statements documented in `README.md#formalization-notes` for *Assemblies as Semigroups*
(`arXiv:2309.11078v1`, Ulderico Dardano, Bruno Dinis, Giuseppina Terzo):

1. **Section 1 strong-assembly order remark** (`leftZeroBool_isStrongAssembly_not_totalOrder`):
   `LeftZeroSemigroup Bool` is a strong assembly whose idempotents are not totally ordered under
   `x ≤ y ↔ x * y = y`.
2. **Lemma 2.3 (`(A₁) ↔ (A₁')`)** (`infSemigroupBool_hasA1_not_hasA1Prime`,
   `a1PrimeNotA1_hasA1Prime`, `a1PrimeNotA1_not_hasA1`): neither implication holds in general
   (`InfSemigroup Bool` satisfies `(A₁)` while failing `(A₁')`, and `A1PrimeNotA1Semigroup`
   (`ℤ ⊕ ℕ`) satisfies `(A₁')` while failing `(A₁)`).
3. **Lemma 2.5 (`(A₂) ↔ (A₂')`) & Proposition 2.6(1)**
   (`infSemigroupBool_hasA2_not_hasA2Prime`): `InfSemigroup Bool` is an assembly (and union of
   disjoint groups) that fails `(A₂')`.
4. **Formulas `(F)` (`(xy)⁻¹ = y⁻¹x⁻¹`)** (`leftZeroBool_s_mul_ne`): in
   `LeftZeroSemigroup Bool`, `s (x * y) ≠ s y * s x`.
5. **Theorem 2.12 (band of groups $\implies$ assembly)**
   (`nonOrthodoxRees2x2_isBandOfGroups`, `nonOrthodoxRees2x2_not_isAssembly`): the `8`-element
   non-orthodox Rees matrix semigroup `NonOrthodoxRees2x2` over `ℤ/2` is a band of groups that is
   not an assembly.
6. **Section 3 Example 3.2(7) ($\mathcal{A}(H) \subseteq \mathcal{A}(G)$)**
   (`permFin3_subgroup_not_normalCoset`): for a non-normal subgroup `H ≤ Equiv.Perm (Fin 3)`,
   `(H : Set _)` lies in `NormalCosetSemigroup H` but is not a normal coset of `G`.
7. **Section 3 Proposition 3.5 (center subassembly)**
   (`leftZeroBool_center_empty_not_isSubassembly`): `center (LeftZeroSemigroup Bool)` is empty and
   hence not a subassembly.
8. **Section 4 Proposition 4.5 (componentwise injectivity and surjectivity)**
   (`toUnitHom_components_bijective_and_kernel_not_injective`,
   `fromUnitHom_components_bijective_not_surjective`): assembly homomorphisms whose component
   homomorphisms are all bijective yet fail global injectivity or surjectivity.
9. **Section 4 Corollary 4.6 & Example 4.7**
   (`toUnitHom_components_bijective_and_kernel_not_injective`, `idHom_zmod2_top_idem_nontrivial`):
   non-injective assembly homomorphism with `homKernel φ = E(A)`, and nontrivial endomorphism of
   `Multiplicative (ZMod 2)` despite `E(A)` having top element `1`.
-/

public section

namespace Papers.arxiv_2309_11078

open Semigroup

section Section1And2Counterexamples

/-- Erratum 1 (Section 1 strong-assembly order remark): `LeftZeroSemigroup Bool` is a strong
assembly (`e(x * y) = e(x)` for all `x, y`), yet its idempotents `⟨false⟩` and `⟨true⟩` are
incomparable under `x ≤ y ↔ x * y = y`. -/
theorem leftZeroBool_isStrongAssembly_not_totalOrder :
    Assembly.IsStrongAssembly (LeftZeroSemigroup Bool) ∧
      (⟨false⟩ : LeftZeroSemigroup Bool) * ⟨true⟩ ≠ ⟨true⟩ ∧
      (⟨true⟩ : LeftZeroSemigroup Bool) * ⟨false⟩ ≠ ⟨false⟩ := by
  refine ⟨fun x y ↦ Or.inl (by simp [leftZeroSemigroup_e]), ?_, ?_⟩ <;> decide

/-- Carrier for Erratum 2 (Lemma 2.3): `ℤ ⊕ ℕ` equipped with
`inl k₁ * inl k₂ = inl (k₁ + k₂)`, `inl k * inr n = inr n = inr n * inl k`, and
`inr m * inr n = inr (m + n + 1)`. -/
inductive A1PrimeNotA1Semigroup : Type
  | inl (k : ℤ)
  | inr (n : ℕ)
  deriving DecidableEq

namespace A1PrimeNotA1Semigroup

instance : Semigroup A1PrimeNotA1Semigroup where
  mul
    | inl k₁, inl k₂ => inl (k₁ + k₂)
    | inl _, inr n => inr n
    | inr n, inl _ => inr n
    | inr m, inr n => inr (m + n + 1)
  mul_assoc a b c := by
    cases a <;> cases b <;> cases c
    · exact congrArg inl (add_assoc _ _ _)
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact congrArg inr (by omega)

@[simp]
theorem mul_inl_inl (k₁ k₂ : ℤ) : inl k₁ * inl k₂ = inl (k₁ + k₂) := rfl

@[simp]
theorem mul_inl_inr (k : ℤ) (n : ℕ) : inl k * inr n = inr n := rfl

@[simp]
theorem mul_inr_inl (n : ℕ) (k : ℤ) : inr n * inl k = inr n := rfl

@[simp]
theorem mul_inr_inr (m n : ℕ) : inr m * inr n = inr (m + n + 1) := rfl

instance : Nonempty A1PrimeNotA1Semigroup := ⟨inl 0⟩

/-- `inl 0` is the unique idempotent of `A1PrimeNotA1Semigroup`. -/
theorem eq_inl_zero_of_idem {e : A1PrimeNotA1Semigroup} (he : e * e = e) : e = inl 0 := by
  cases e with
  | inl k =>
    rw [mul_inl_inl] at he
    have hk : k + k = k := inl.inj he
    have hk0 : k = 0 := by omega
    subst hk0; rfl
  | inr n =>
    rw [mul_inr_inr] at he
    have hn : n + n + 1 = n := inr.inj he
    omega

/-- Erratum 2 (part 1): `A1PrimeNotA1Semigroup` satisfies `(A₁')` (`HasAssemblyA1Prime`). -/
theorem hasAssemblyA1Prime : HasAssemblyA1Prime A1PrimeNotA1Semigroup := by
  intro x
  refine ⟨inl 0, ⟨⟨?_, ?_⟩, rfl⟩, fun f ⟨_, hidem⟩ ↦ eq_inl_zero_of_idem hidem⟩
  · cases x <;> simp
  · cases x <;> simp

/-- Erratum 2 (part 2): `A1PrimeNotA1Semigroup` fails `(A₁)` (`¬ HasAssemblyA1`) at `inr 0`,
because every `inl k` is a two-sided local identity of `inr 0`. -/
theorem not_hasAssemblyA1 : ¬ HasAssemblyA1 A1PrimeNotA1Semigroup := by
  intro h1
  obtain ⟨e, he_mul, _, hab⟩ := h1 (inr 0)
  have h1' := (hab (inl 1) rfl rfl).1
  cases e with
  | inl m =>
    rw [mul_inl_inl] at h1'
    have hm : m + 1 = m := inl.inj h1'
    omega
  | inr n =>
    rw [mul_inr_inr] at he_mul
    have hn : 0 + n + 1 = 0 := inr.inj he_mul
    omega

end A1PrimeNotA1Semigroup

/-- Erratum 2b (Lemma 2.3, `(A₁) ⇏ (A₁')`): `InfSemigroup Bool` is an assembly
(hence satisfies `HasAssemblyA1`), yet fails `HasAssemblyA1Prime` at `⟨false⟩` because both
`⟨false⟩` and `⟨true⟩` are idempotent two-sided local identities of `⟨false⟩`. -/
theorem infSemigroupBool_hasA1_not_hasA1Prime :
    IsAssembly (InfSemigroup Bool) ∧ ¬ HasAssemblyA1Prime (InfSemigroup Bool) := by
  refine ⟨inferInstance, fun h1p ↦ ?_⟩
  obtain ⟨e, _, huniq⟩ := h1p (⟨false⟩ : InfSemigroup Bool)
  have hf : (⟨false⟩ : InfSemigroup Bool) = e :=
    huniq ⟨false⟩ ⟨⟨rfl, rfl⟩, rfl⟩
  have ht : (⟨true⟩ : InfSemigroup Bool) = e :=
    huniq ⟨true⟩ ⟨⟨rfl, rfl⟩, rfl⟩
  have hft : (⟨false⟩ : InfSemigroup Bool) = ⟨true⟩ := hf.trans ht.symm
  exact Bool.noConfusion (congrArg InfSemigroup.val hft)

/-- Erratum 3 (Lemma 2.5 and Proposition 2.6(1)): `InfSemigroup Bool`
is an assembly (and a union of disjoint groups), hence satisfies `HasAssemblyA1` and
`HasAssemblyA2`, yet fails `HasAssemblyA2Prime` at `⟨false⟩`. -/
theorem infSemigroupBool_hasA2_not_hasA2Prime :
    IsAssembly (InfSemigroup Bool) ∧
      IsUnionOfGroups (InfSemigroup Bool) ∧
      ¬ HasAssemblyA2Prime (IsAssembly.a1' (S := InfSemigroup Bool)) := by
  refine ⟨inferInstance, hasAssemblyA1_and_a2_iff_isUnionOfGroups.mp
    ⟨IsAssembly.a1', IsAssembly.a2'⟩, fun h2p ↦ ?_⟩
  obtain ⟨_, _, huniq⟩ := h2p ⟨false⟩
  have he : a1Id IsAssembly.a1' (⟨false⟩ : InfSemigroup Bool) = ⟨false⟩ :=
    InfSemigroup.e_eq ⟨false⟩
  have hfalse : (⟨false⟩ : InfSemigroup Bool) * ⟨false⟩ =
      a1Id IsAssembly.a1' (⟨false⟩ : InfSemigroup Bool) ∧
      (⟨false⟩ : InfSemigroup Bool) * ⟨false⟩ =
      a1Id IsAssembly.a1' (⟨false⟩ : InfSemigroup Bool) := by
    rw [he]; exact ⟨rfl, rfl⟩
  have htrue : (⟨false⟩ : InfSemigroup Bool) * ⟨true⟩ =
      a1Id IsAssembly.a1' (⟨false⟩ : InfSemigroup Bool) ∧
      (⟨true⟩ : InfSemigroup Bool) * ⟨false⟩ =
      a1Id IsAssembly.a1' (⟨false⟩ : InfSemigroup Bool) := by
    rw [he]; exact ⟨rfl, rfl⟩
  have heq : (⟨true⟩ : InfSemigroup Bool) = ⟨false⟩ :=
    (huniq ⟨true⟩ htrue).trans (huniq ⟨false⟩ hfalse).symm
  exact Bool.noConfusion (congrArg InfSemigroup.val heq)

/-- Erratum 4 (Formulas `(F)`): in the assembly `LeftZeroSemigroup Bool`,
the antiautomorphism law `s (x * y) = s y * s x` fails on `x = ⟨false⟩, y = ⟨true⟩`. -/
theorem leftZeroBool_s_mul_ne :
    Assembly.s ((⟨false⟩ : LeftZeroSemigroup Bool) * ⟨true⟩) ≠
      Assembly.s (⟨true⟩ : LeftZeroSemigroup Bool) * Assembly.s ⟨false⟩ := by
  have hs : ∀ x : LeftZeroSemigroup Bool, Assembly.s x = x := fun x ↦
    (Assembly.s_unique (by simp [leftZeroSemigroup_e, LeftZeroSemigroup.mul_eq])
      (by simp [leftZeroSemigroup_e, LeftZeroSemigroup.mul_eq])
      (by simp [leftZeroSemigroup_e])).symm
  rw [hs, hs, hs]
  decide

/-- Carrier for Erratum 5 (Theorem 2.12 converse): the `8`-element Rees matrix
semigroup `Fin 2 × Multiplicative (ZMod 2) × Fin 2` over `ℤ/2` with sandwich matrix
`P = !![1, 1; 1, -1]` (so `P 1 1 = Multiplicative.ofAdd 1` and `1` elsewhere). -/
@[ext]
structure NonOrthodoxRees2x2 where
  /-- Row index in `Fin 2`. -/
  row : Fin 2
  /-- Group entry in `Multiplicative (ZMod 2)`. -/
  val : Multiplicative (ZMod 2)
  /-- Column index in `Fin 2`. -/
  col : Fin 2
  deriving DecidableEq

namespace NonOrthodoxRees2x2

/-- Sandwich entry `P_{col, row} ∈ Multiplicative (ZMod 2)`: `ofAdd 1` iff `col = 1 ∧ row = 1`. -/
def sandwich (c r : Fin 2) : Multiplicative (ZMod 2) :=
  if c = 1 ∧ r = 1 then Multiplicative.ofAdd 1 else 1

instance : Semigroup NonOrthodoxRees2x2 where
  mul x y := ⟨x.row, x.val * sandwich x.col y.row * y.val, y.col⟩
  mul_assoc x y z := by
    refine NonOrthodoxRees2x2.ext rfl ?_ rfl
    change (x.val * sandwich x.col y.row * y.val) * sandwich y.col z.row * z.val =
      x.val * sandwich x.col y.row * (y.val * sandwich y.col z.row * z.val)
    simp only [mul_assoc]

instance : Nonempty NonOrthodoxRees2x2 := ⟨⟨0, 1, 0⟩⟩

/-- Rectangular band `Fin 2 × Fin 2` with multiplication `(i, λ) * (j, μ) = (i, μ)`. -/
@[ext]
structure RectBand2x2 where
  /-- Row index in `Fin 2`. -/
  row : Fin 2
  /-- Column index in `Fin 2`. -/
  col : Fin 2
  deriving DecidableEq

instance : Semigroup RectBand2x2 where
  mul a b := ⟨a.row, b.col⟩
  mul_assoc _ _ _ := rfl

theorem rectBand2x2_isBand : IsBand RectBand2x2 := fun _ ↦ rfl

/-- Projection `NonOrthodoxRees2x2 →ₙ* RectBand2x2` forgetting the group coordinate. -/
def projHom : NonOrthodoxRees2x2 →ₙ* RectBand2x2 where
  toFun x := ⟨x.row, x.col⟩
  map_mul' _ _ := rfl

/-- Erratum 5 (part 1): `NonOrthodoxRees2x2` is a band of groups (`IsBandOfGroups`). -/
theorem isBandOfGroups : IsBandOfGroups NonOrthodoxRees2x2 := by
  refine ⟨RectBand2x2, inferInstance, projHom, rectBand2x2_isBand, fun b ↦ ?_⟩
  rcases b with ⟨r, c⟩
  let e : NonOrthodoxRees2x2 := ⟨r, sandwich c r, c⟩
  have he_idem : e * e = e := by
    fin_cases r <;> fin_cases c <;> decide
  refine ⟨e, rfl, he_idem, fun g hg ↦ ?_, fun x hx y hy ↦ ?_, fun g hg ↦ ?_⟩
  · rcases g with ⟨gr, gv, gc⟩
    have hr : gr = r := congrArg RectBand2x2.row hg
    have hc : gc = c := congrArg RectBand2x2.col hg
    subst hr; subst hc
    fin_cases gr <;> fin_cases gc <;> fin_cases gv <;> decide
  · have hxr : x.row = r := congrArg RectBand2x2.row hx
    have hyc : y.col = c := congrArg RectBand2x2.col hy
    exact RectBand2x2.ext hxr hyc
  · rcases g with ⟨gr, gv, gc⟩
    have hr : gr = r := congrArg RectBand2x2.row hg
    have hc : gc = c := congrArg RectBand2x2.col hg
    subst hr; subst hc
    refine ⟨⟨gr, gv, gc⟩, rfl, ?_, ?_⟩
    · fin_cases gr <;> fin_cases gc <;> fin_cases gv <;> decide
    · fin_cases gr <;> fin_cases gc <;> fin_cases gv <;> decide

/-- Erratum 5 (part 2): `NonOrthodoxRees2x2` is NOT an assembly, because the idempotents
`⟨0, 1, 1⟩` and `⟨1, 1, 0⟩` multiply to `⟨0, Multiplicative.ofAdd 1, 0⟩`, which is not
idempotent. -/
theorem not_isAssembly : ¬ IsAssembly NonOrthodoxRees2x2 := by
  intro hA
  let f₁ : NonOrthodoxRees2x2 := ⟨0, 1, 1⟩
  let f₂ : NonOrthodoxRees2x2 := ⟨1, 1, 0⟩
  have hf₁ : f₁ ∈ idempotents NonOrthodoxRees2x2 := by rw [mem_idempotents_iff]; decide
  have hf₂ : f₂ ∈ idempotents NonOrthodoxRees2x2 := by rw [mem_idempotents_iff]; decide
  have hprod : f₁ * f₂ ∈ idempotents NonOrthodoxRees2x2 :=
    @Assembly.mul_mem_idempotents NonOrthodoxRees2x2 _ hA f₁ f₂ hf₁ hf₂
  rw [mem_idempotents_iff] at hprod
  revert hprod
  decide

end NonOrthodoxRees2x2

end Section1And2Counterexamples

section Section3And4Counterexamples

open scoped Pointwise

private lemma swap01_pow_cases (n : ℕ) :
    (Equiv.swap (0 : Fin 3) 1) ^ n = 1 ∨
      (Equiv.swap (0 : Fin 3) 1) ^ n = Equiv.swap 0 1 := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    rcases ih with h | h
    · right; rw [pow_succ, h, one_mul]
    · left; rw [pow_succ, h]; decide

/-- Erratum 6 (Section 3, Example 3.2(7)): for `G = Equiv.Perm (Fin 3)` and the non-normal
subgroup `H = Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)`, `(H : Set _)` belongs to
`NormalCosetSemigroup H` (`mkCoset 1 ⊤`) yet does NOT belong to `NormalCosetSemigroup G`
(`¬ IsNormalCoset`). -/
theorem permFin3_subgroup_not_normalCoset :
    let H : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)
    ¬ IsNormalCoset (⟨(H : Set (Equiv.Perm (Fin 3))), ⟨1, H.one_mem⟩⟩ :
      PowerSemigroup (Equiv.Perm (Fin 3))) := by
  intro H ⟨g, N, hN, hset⟩
  change (H : Set (Equiv.Perm (Fin 3))) = g • (N : Set (Equiv.Perm (Fin 3))) at hset
  have hH_eq : H = N := by
    have h1 : (H : Set (Equiv.Perm (Fin 3))) = (1 : Equiv.Perm (Fin 3)) • (H : Set _) := by
      simp
    exact NormalCosetSemigroup.subgroup_eq_of_smul_eq (h1.symm.trans hset)
  subst hH_eq
  have hmem : Equiv.swap (0 : Fin 3) 1 ∈ H := Subgroup.mem_zpowers _
  have hconj : Equiv.swap (0 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1 *
      (Equiv.swap (0 : Fin 3) 2)⁻¹ ∈ H :=
    hN.conj_mem _ hmem (Equiv.swap (0 : Fin 3) 2)
  rcases Subgroup.mem_zpowers_iff.mp hconj with ⟨k, hk⟩
  have hcases : (Equiv.swap (0 : Fin 3) 1) ^ k = 1 ∨
      (Equiv.swap (0 : Fin 3) 1) ^ k = Equiv.swap 0 1 := by
    cases k with
    | ofNat n => simpa using swap01_pow_cases n
    | negSucc n =>
      rw [zpow_negSucc]
      rcases swap01_pow_cases (n + 1) with h | h
      · left; rw [h, inv_one]
      · right; rw [h]; decide
  rcases hcases with h1 | h2
  · rw [h1] at hk; revert hk; decide
  · rw [h2] at hk; revert hk; decide

/-- Erratum 7 (Section 3, Proposition 3.5): `center (LeftZeroSemigroup Bool)` is empty and hence
not a subassembly. -/
theorem leftZeroBool_center_empty_not_isSubassembly :
    center (LeftZeroSemigroup Bool) = ∅ ∧
      ¬ IsSubassembly (center (LeftZeroSemigroup Bool)) := by
  have hemp : center (LeftZeroSemigroup Bool) = ∅ := by
    ext z
    simp only [mem_center_iff, Set.mem_empty_iff_false, iff_false, not_forall]
    refine ⟨⟨!z.val⟩, ?_⟩
    cases z with
    | mk b => cases b <;> decide
  exact ⟨hemp, fun hsub ↦ by rw [hemp] at hsub; exact Set.not_nonempty_empty hsub.1⟩

/-- The unique semigroup homomorphism `InfSemigroup Bool →ₙ* Unit`. -/
def toUnitHom : InfSemigroup Bool →ₙ* Unit where
  toFun _ := ()
  map_mul' _ _ := rfl

/-- The semigroup homomorphism `Unit →ₙ* InfSemigroup Bool` sending `()` to `⟨false⟩`. -/
def fromUnitHom : Unit →ₙ* InfSemigroup Bool where
  toFun _ := ⟨false⟩
  map_mul' _ _ := rfl

/-- Erratum 8a & Erratum 9a (Section 4, Proposition 4.5 injectivity & Corollary 4.6):
`toUnitHom : InfSemigroup Bool →ₙ* Unit` has bijective component homomorphisms on every
Clifford component and `homKernel toUnitHom = idempotents (InfSemigroup Bool)`, yet `toUnitHom`
is not injective. -/
theorem toUnitHom_components_bijective_and_kernel_not_injective :
    (∀ (f : InfSemigroup Bool) (hf : f ∈ idempotents (InfSemigroup Bool)),
      Function.Bijective (componentHom toUnitHom hf)) ∧
      homKernel toUnitHom = idempotents (InfSemigroup Bool) ∧
      ¬ Function.Injective toUnitHom := by
  refine ⟨fun f hf ↦ ⟨fun x y _ ↦ ?_, fun ⟨(), _⟩ ↦ ⟨⟨f, Assembly.e_eq_self_of_idem hf⟩, rfl⟩⟩,
    ?_, fun hinj ↦ ?_⟩
  · apply Subtype.ext
    have hx : Assembly.e x.1 = f := x.2
    have hy : Assembly.e y.1 = f := y.2
    rw [InfSemigroup.e_eq] at hx hy
    exact hx.trans hy.symm
  · ext x
    simp only [mem_homKernel_iff, toUnitHom, MulHom.coe_mk, mem_idempotents_iff]
    exact ⟨fun _ ↦ InfSemigroup.isBand x, fun hx ↦ ⟨x, hx, trivial⟩⟩
  · have h := hinj (a₁ := ⟨false⟩) (a₂ := ⟨true⟩) rfl
    exact Bool.noConfusion (congrArg InfSemigroup.val h)

/-- Erratum 8b (Section 4, Proposition 4.5 surjectivity): `fromUnitHom : Unit →ₙ* InfSemigroup Bool`
has a bijective component homomorphism on its sole Clifford component, yet `fromUnitHom` is not
surjective (`⟨true⟩ ∉ Set.range fromUnitHom`). -/
theorem fromUnitHom_components_bijective_not_surjective :
    (∀ (f : Unit) (hf : f ∈ idempotents Unit),
      Function.Bijective (componentHom fromUnitHom hf)) ∧
      ¬ Function.Surjective fromUnitHom := by
  refine ⟨fun _ _ ↦ ⟨fun _ _ _ ↦ Subtype.ext rfl, fun ⟨y, hy⟩ ↦ ?_⟩, fun hsurj ↦ ?_⟩
  · have hy' : Assembly.e y = ⟨false⟩ := hy
    rw [InfSemigroup.e_eq] at hy'
    exact ⟨⟨(), rfl⟩, Subtype.ext hy'.symm⟩
  · obtain ⟨u, hu⟩ := hsurj ⟨true⟩
    cases u
    exact Bool.noConfusion (congrArg InfSemigroup.val hu)

/-- Erratum 9b (Section 4, Example 4.7): on the nontrivial group `G = Multiplicative (ZMod 2)`,
`1` is the unique (hence maximum) idempotent of `G`, yet `MulHom.id G : G →ₙ* G` is nontrivial. -/
theorem idHom_zmod2_top_idem_nontrivial :
    (∀ e ∈ idempotents (Multiplicative (ZMod 2)),
      e * (1 : Multiplicative (ZMod 2)) = 1 ∧ (1 : Multiplicative (ZMod 2)) * e = 1) ∧
      MulHom.id (Multiplicative (ZMod 2)) (Multiplicative.ofAdd 1) ≠ 1 := by
  refine ⟨fun e he ↦ ?_, by decide⟩
  rw [mem_idempotents_iff] at he
  have he1 : e = 1 := by
    simpa using congrArg (· * e⁻¹) he
  subst he1
  exact ⟨mul_one 1, one_mul 1⟩

end Section3And4Counterexamples

end Papers.arxiv_2309_11078
