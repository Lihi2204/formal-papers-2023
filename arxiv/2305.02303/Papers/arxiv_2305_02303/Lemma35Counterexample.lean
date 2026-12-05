module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liran Ron-George, Ariel Yadin, "Groups with
   finitely many Busemann points", arXiv:2305.02303 (v1), https://arxiv.org/abs/2305.02303.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_02303.CayleyAction

/-!
# Counterexample to Lemma 3.5 at Word Length `1` on `ℤ × (ℤ / 3ℤ)`

Formalization of the genuine-carrier Case-1 counterexample to Lemma 3.5
(`\label{lemma:at least ker(h) busemann}`) at word length `1` on the infinite virtually `ℤ` group
`IntProdZMod3 = Multiplicative ℤ × Multiplicative (ZMod 3)` from Liran Ron-George and Ariel Yadin,
*Groups with finitely many Busemann points* (`arXiv:2305.02303v1`,
`finite_Buseman_boundary-arxiv.tex`).

## Main declarations

- `Papers.«arxiv-2305.02303».IntProdZMod3`: direct product group `ℤ × (ℤ / 3ℤ)` written
  multiplicatively.
- `Papers.«arxiv-2305.02303».intProdZMod3GenSet`: finite symmetric generating set
  `(({-1, 0, 1} × univ) \ {1})` on `IntProdZMod3`.
- `Papers.«arxiv-2305.02303».isVirtuallyZ_intProdZMod3`: proof that `IntProdZMod3` is virtually `ℤ`.
- `Papers.«arxiv-2305.02303».wordLength_intProdZMod3GenSet_of_ne_one`,
  `Papers.«arxiv-2305.02303».dist_mulCayley_intProdZMod3GenSet_of_ne`: exact word-length and Cayley
  distance formulas `max |p₁ - q₁| 1` for distinct elements.
- `Papers.«arxiv-2305.02303».intProdZMod3Proj`,
  `Papers.«arxiv-2305.02303».intProdZMod3Proj_mem_cayleyBusemannPoints`,
  `Papers.«arxiv-2305.02303».cayleyHoroboundary_and_cayleyBusemannBoundary_intProdZMod3GenSet`:
  first-coordinate projection `p ↦ (p.1.toAdd : ℝ)` and exact identification of both the
  horoboundary and the Busemann boundary as `{intProdZMod3Proj, -intProdZMod3Proj}`.
- `Papers.«arxiv-2305.02303».lemma35_counterexample_intProdZMod3`: full counterexample at word
  length `1` (`|ker(h|_K)| = 3 > 2 = |∂_b Γ(G, S ∪ {x, x⁻¹})|`), proved under standard Lean
  axioms inside `namespace Papers.«arxiv-2305.02303»`.
-/

public section

namespace Papers.arxiv_2305_02303

open Filter Function Group Set
open scoped Pointwise Topology

/-! ### 1. Group Carrier, Symmetric Generating Set, and Virtually `ℤ` Structure -/

/-- Direct product group `ℤ × (ℤ / 3ℤ)` written multiplicatively. -/
abbrev IntProdZMod3 : Type := Multiplicative ℤ × Multiplicative (ZMod 3)

/-- Finite symmetric generating set `(({-1, 0, 1} × univ) \ {1})` on `IntProdZMod3`. -/
def intProdZMod3GenSet : Set IntProdZMod3 :=
  (({Multiplicative.ofAdd (-1 : ℤ), Multiplicative.ofAdd (0 : ℤ),
      Multiplicative.ofAdd (1 : ℤ)} : Set (Multiplicative ℤ)) ×ˢ
    (Set.univ : Set (Multiplicative (ZMod 3)))) \ {1}

/-- Definitional unfolding of `intProdZMod3GenSet`. -/
theorem intProdZMod3GenSet_def :
    intProdZMod3GenSet =
      (({Multiplicative.ofAdd (-1 : ℤ), Multiplicative.ofAdd (0 : ℤ),
          Multiplicative.ofAdd (1 : ℤ)} : Set (Multiplicative ℤ)) ×ˢ
        (Set.univ : Set (Multiplicative (ZMod 3)))) \ {1} := by exact rfl

@[simp, grind =]
theorem mem_intProdZMod3GenSet_iff {p : IntProdZMod3} :
    p ∈ intProdZMod3GenSet ↔ p.1.toAdd.natAbs ≤ 1 ∧ p ≠ 1 := by
  rcases p with ⟨a, b⟩
  rw [intProdZMod3GenSet_def, Set.mem_sdiff, Set.mem_prod]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, and_true]
  refine and_congr_left fun _ ↦ ⟨by rintro (rfl | rfl | rfl) <;> simp, fun hle ↦ ?_⟩
  have hcases : a.toAdd = -1 ∨ a.toAdd = 0 ∨ a.toAdd = 1 := by omega
  rcases hcases with h1 | h0 | h1
  · exact Or.inl (Multiplicative.toAdd.injective h1)
  · exact Or.inr (Or.inl (Multiplicative.toAdd.injective h0))
  · exact Or.inr (Or.inr (Multiplicative.toAdd.injective h1))

/-- The identity element does not belong to `intProdZMod3GenSet`. -/
theorem one_notMem_intProdZMod3GenSet : (1 : IntProdZMod3) ∉ intProdZMod3GenSet := by
  simp

/-- `intProdZMod3GenSet` is finite. -/
theorem finite_intProdZMod3GenSet : intProdZMod3GenSet.Finite := by
  rw [intProdZMod3GenSet_def]
  exact (((Set.finite_singleton _).insert _ |>.insert _).prod Set.finite_univ).sdiff

/-- `intProdZMod3GenSet` is a symmetric generating set of `IntProdZMod3`. -/
theorem isSymmetricGeneratingSet_intProdZMod3GenSet :
    IsSymmetricGeneratingSet intProdZMod3GenSet := by
  rw [isSymmetricGeneratingSet_iff]
  refine ⟨?_, eq_top_iff.mpr fun ⟨a, b⟩ _ ↦ ?_⟩
  · ext p; simp
  · have hx0 : (Multiplicative.ofAdd (1 : ℤ), (1 : Multiplicative (ZMod 3))) ∈
        Subgroup.closure intProdZMod3GenSet :=
      Subgroup.subset_closure (mem_intProdZMod3GenSet_iff.mpr ⟨by simp, fun h ↦ by
        have := congrArg (fun q : IntProdZMod3 ↦ q.1.toAdd) h; simp at this⟩)
    have ha_mem : (a, (1 : Multiplicative (ZMod 3))) ∈ Subgroup.closure intProdZMod3GenSet := by
      have hzpow : (Multiplicative.ofAdd (1 : ℤ), (1 : Multiplicative (ZMod 3))) ^ a.toAdd =
          (a, 1) := by
        ext
        · change (Multiplicative.ofAdd (1 : ℤ) ^ a.toAdd).toAdd = a.toAdd; simp
        · simp
      exact hzpow ▸ Subgroup.zpow_mem _ hx0 a.toAdd
    have hb_mem : ((1 : Multiplicative ℤ), b) ∈ Subgroup.closure intProdZMod3GenSet := by
      by_cases hb1 : b = 1
      · subst hb1; exact Subgroup.one_mem _
      · exact Subgroup.subset_closure (mem_intProdZMod3GenSet_iff.mpr
          ⟨by simp, fun h ↦ hb1 (Prod.ext_iff.mp h).2⟩)
    simpa only [Prod.mk_mul_mk, mul_one, one_mul] using Subgroup.mul_mem _ ha_mem hb_mem

/-- `IntProdZMod3` is virtually `ℤ`. -/
theorem isVirtuallyZ_intProdZMod3 : IsVirtuallyZ IntProdZMod3 := by
  rw [isVirtuallyZ_iff]
  exact ⟨(MonoidHom.snd (Multiplicative ℤ) (Multiplicative (ZMod 3))).ker,
    Subgroup.finiteIndex_ker _,
    ⟨{ toFun := fun p ↦ p.1.1
       invFun := fun a ↦ ⟨(a, 1), rfl⟩
       left_inv := fun ⟨⟨_, _⟩, hb⟩ ↦ Subtype.ext (Prod.ext rfl hb.symm)
       right_inv := fun _ ↦ rfl
       map_mul' := fun _ _ ↦ rfl }⟩⟩

/-! ### 2. Exact Word Length and Cayley Graph Distance -/

private lemma one_le_wordLength_of_ne_one {G : Type*} [Group G] {S : Set G}
    (hgen : Subgroup.closure S = ⊤) {x : G} (hx1 : x ≠ 1) : 1 ≤ wordLength S x :=
  Nat.one_le_iff_ne_zero.mpr ((wordLength_eq_zero_iff (hgen ▸ Subgroup.mem_top x)).not.mpr hx1)

private lemma mem_submonoid_closure_of_symm {G : Type*} [Group G] {S : Set G}
    (hS : IsSymmetricGeneratingSet S) (z : G) : z ∈ Submonoid.closure S := by
  have hcl_sub : (Submonoid.closure S : Set G) = (Subgroup.closure S : Set G) := by
    rw [← Subgroup.coe_toSubmonoid, Subgroup.closure_toSubmonoid, hS.inv_eq, Set.union_self]
  rw [← SetLike.mem_coe, hcl_sub, SetLike.mem_coe, hS.closure_eq_top]
  trivial

private lemma natAbs_prod_le_length_intProdZMod3 :
    ∀ {w : List IntProdZMod3}, (∀ u ∈ w, u ∈ intProdZMod3GenSet) →
      w.prod.1.toAdd.natAbs ≤ w.length
  | [], _ => by simp
  | u :: ws, hw => by
    have hu := (mem_intProdZMod3GenSet_iff.mp (hw u List.mem_cons_self)).1
    have hws := natAbs_prod_le_length_intProdZMod3 (fun v hv ↦ hw v (List.mem_cons_of_mem u hv))
    rw [List.prod_cons, Prod.fst_mul, toAdd_mul, List.length_cons]
    have htri := Int.natAbs_add_le u.1.toAdd ws.prod.1.toAdd; omega

private lemma wordLength_intProdZMod3GenSet_le_of_pos {r : IntProdZMod3} (hpos : 0 < r.1.toAdd) :
    wordLength intProdZMod3GenSet r ≤ r.1.toAdd.natAbs := by
  have hS := isSymmetricGeneratingSet_intProdZMod3GenSet
  rcases r with ⟨a, b⟩
  change 0 < a.toAdd at hpos
  let m : ℕ := a.toAdd.natAbs - 1
  let s₁ : IntProdZMod3 := (Multiplicative.ofAdd (1 : ℤ), 1)
  let s₂ : IntProdZMod3 := (Multiplicative.ofAdd (1 : ℤ), b)
  have hs₁ : wordLength intProdZMod3GenSet s₁ ≤ 1 := wordLength_le_one_of_mem
    (mem_intProdZMod3GenSet_iff.mpr ⟨by simp [s₁], fun h ↦ by
      have := congrArg (fun q : IntProdZMod3 ↦ q.1.toAdd) h; simp [s₁] at this⟩)
  have hs₂ : wordLength intProdZMod3GenSet s₂ ≤ 1 := wordLength_le_one_of_mem
    (mem_intProdZMod3GenSet_iff.mpr ⟨by simp [s₂], fun h ↦ by
      have := congrArg (fun q : IntProdZMod3 ↦ q.1.toAdd) h; simp [s₂] at this⟩)
  have hpow : wordLength intProdZMod3GenSet (s₁ ^ m) ≤ m := by
    induction m with
    | zero => simp
    | succ d ih =>
      rw [pow_succ', add_comm d 1]
      exact (wordLength_mul_le hS.closure_eq_top s₁ (s₁ ^ d)).trans (Nat.add_le_add hs₁ ih)
  have hprod : s₁ ^ m * s₂ = (a, b) := by
    ext
    · change (Multiplicative.ofAdd (1 : ℤ) ^ m * Multiplicative.ofAdd (1 : ℤ)).toAdd = a.toAdd
      simp only [toAdd_mul, toAdd_pow, toAdd_ofAdd, Nat.smul_one_eq_cast]; omega
    · simp [s₁, s₂]
  have htot := hprod ▸ (wordLength_mul_le hS.closure_eq_top (s₁ ^ m) s₂).trans
    (Nat.add_le_add hpow hs₂)
  exact htot.trans_eq (by dsimp only [m]; omega)

/-- Exact word-length formula on `IntProdZMod3` over `intProdZMod3GenSet`: for every
`r ≠ 1`, `wordLength intProdZMod3GenSet r = max r.1.toAdd.natAbs 1`. -/
theorem wordLength_intProdZMod3GenSet_of_ne_one {r : IntProdZMod3} (hr : r ≠ 1) :
    wordLength intProdZMod3GenSet r = max r.1.toAdd.natAbs 1 := by
  have hS := isSymmetricGeneratingSet_intProdZMod3GenSet
  apply le_antisymm
  · rcases lt_trichotomy r.1.toAdd 0 with hk_neg | hk0 | hk_pos
    · have hpos' : 0 < (r⁻¹).1.toAdd := by
        simp only [Prod.fst_inv, toAdd_inv]; omega
      have hle := wordLength_intProdZMod3GenSet_le_of_pos hpos'
      rw [wordLength_inv, Prod.fst_inv, toAdd_inv, Int.natAbs_neg] at hle
      exact hle.trans (le_max_left _ _)
    · rcases r with ⟨a, b⟩
      have ha1 : a = 1 := Multiplicative.toAdd.injective hk0; subst ha1
      simpa using wordLength_le_one_of_mem (mem_intProdZMod3GenSet_iff.mpr ⟨by simp, hr⟩)
    · exact (wordLength_intProdZMod3GenSet_le_of_pos hk_pos).trans (le_max_left _ _)
  · obtain ⟨w, hw, hlen⟩ :=
      Monoid.exists_isWordOver_length_eq_setWordLength (mem_submonoid_closure_of_symm hS r)
    rw [Monoid.isWordOver_iff] at hw
    rw [← wordLength_eq_setWordLength_of_symm hS.inv_eq] at hlen
    have habs : r.1.toAdd.natAbs ≤ wordLength intProdZMod3GenSet r := by
      calc r.1.toAdd.natAbs = w.prod.1.toAdd.natAbs := by rw [hw.2]
        _ ≤ w.length := natAbs_prod_le_length_intProdZMod3 hw.1
        _ = wordLength intProdZMod3GenSet r := hlen
    exact max_le habs (one_le_wordLength_of_ne_one hS.closure_eq_top hr)

/-- Exact Cayley graph distance formula on `IntProdZMod3` over `intProdZMod3GenSet`:
for `p ≠ q`, `dist p q = max (p.1.toAdd - q.1.toAdd).natAbs 1`. -/
theorem dist_mulCayley_intProdZMod3GenSet_of_ne {p q : IntProdZMod3} (hpq : p ≠ q) :
    (SimpleGraph.mulCayley intProdZMod3GenSet).dist p q =
      max (p.1.toAdd - q.1.toAdd).natAbs 1 := by
  rw [dist_mulCayley_eq_wordLength isSymmetricGeneratingSet_intProdZMod3GenSet.closure_eq_top,
    wordLength_intProdZMod3GenSet_of_ne_one (fun h ↦ hpq (inv_mul_eq_one.mp h))]
  have habs : (p⁻¹ * q).1.toAdd.natAbs = (p.1.toAdd - q.1.toAdd).natAbs := by
    simp only [Prod.fst_mul, Prod.fst_inv, toAdd_mul, toAdd_inv]; omega
  rw [habs]

/-! ### 3. Horoboundary and Busemann Boundary of `(IntProdZMod3, intProdZMod3GenSet)` -/

/-- First-coordinate projection `p ↦ (p.1.toAdd : ℝ)` on `IntProdZMod3`. -/
def intProdZMod3Proj (p : IntProdZMod3) : ℝ := (p.1.toAdd : ℝ)

/-- Definitional unfolding of `intProdZMod3Proj`. -/
theorem intProdZMod3Proj_def (p : IntProdZMod3) :
    intProdZMod3Proj p = (p.1.toAdd : ℝ) := by exact rfl

@[simp, grind =]
theorem intProdZMod3Proj_apply (p : IntProdZMod3) :
    intProdZMod3Proj p = (p.1.toAdd : ℝ) := by exact rfl

private lemma cayleyBusemannFun_intProdZMod3GenSet_of_le_neg {z y : IntProdZMod3}
    (hz : z.1.toAdd ≤ -((y.1.toAdd.natAbs : ℤ) + 2)) :
    cayleyBusemannFun intProdZMod3GenSet z y = intProdZMod3Proj y := by
  have hz_ne1 : z ≠ 1 := fun h ↦ by subst h; change (0 : ℤ) ≤ _ at hz; omega
  have hzy_ne : z ≠ y := fun h ↦ by subst h; omega
  rw [cayleyBusemannFun_apply, dist_mulCayley_intProdZMod3GenSet_of_ne hzy_ne,
    dist_mulCayley_intProdZMod3GenSet_of_ne hz_ne1]
  have h1 : max (z.1.toAdd - y.1.toAdd).natAbs 1 = (z.1.toAdd - y.1.toAdd).natAbs := by omega
  have h2 : max (z.1.toAdd - (1 : IntProdZMod3).1.toAdd).natAbs 1 = z.1.toAdd.natAbs := by
    change max (z.1.toAdd - 0).natAbs 1 = z.1.toAdd.natAbs; omega
  rw [h1, h2]
  have hc1 : ((z.1.toAdd - y.1.toAdd).natAbs : ℤ) = -(z.1.toAdd - y.1.toAdd) := by omega
  have hc2 : (z.1.toAdd.natAbs : ℤ) = -z.1.toAdd := by omega
  have hdiff : (((z.1.toAdd - y.1.toAdd).natAbs : ℤ) : ℝ) - ((z.1.toAdd.natAbs : ℤ) : ℝ) =
      (y.1.toAdd : ℝ) := by rw [hc1, hc2]; push_cast; ring
  simpa only [Int.cast_natCast, intProdZMod3Proj_apply] using hdiff

private lemma cayleyBusemannFun_intProdZMod3GenSet_of_ge_pos {z y : IntProdZMod3}
    (hz : (y.1.toAdd.natAbs : ℤ) + 2 ≤ z.1.toAdd) :
    cayleyBusemannFun intProdZMod3GenSet z y = (-intProdZMod3Proj) y := by
  have hz_ne1 : z ≠ 1 := fun h ↦ by subst h; change _ ≤ (0 : ℤ) at hz; omega
  have hzy_ne : z ≠ y := fun h ↦ by subst h; omega
  rw [cayleyBusemannFun_apply, dist_mulCayley_intProdZMod3GenSet_of_ne hzy_ne,
    dist_mulCayley_intProdZMod3GenSet_of_ne hz_ne1]
  have h1 : max (z.1.toAdd - y.1.toAdd).natAbs 1 = (z.1.toAdd - y.1.toAdd).natAbs := by omega
  have h2 : max (z.1.toAdd - (1 : IntProdZMod3).1.toAdd).natAbs 1 = z.1.toAdd.natAbs := by
    change max (z.1.toAdd - 0).natAbs 1 = z.1.toAdd.natAbs; omega
  rw [h1, h2]
  have hc1 : ((z.1.toAdd - y.1.toAdd).natAbs : ℤ) = z.1.toAdd - y.1.toAdd := by omega
  have hc2 : (z.1.toAdd.natAbs : ℤ) = z.1.toAdd := by omega
  have hdiff : (((z.1.toAdd - y.1.toAdd).natAbs : ℤ) : ℝ) - ((z.1.toAdd.natAbs : ℤ) : ℝ) =
      -(y.1.toAdd : ℝ) := by rw [hc1, hc2]; push_cast; ring
  simpa only [Int.cast_natCast, Pi.neg_apply, intProdZMod3Proj_apply] using hdiff

private lemma isInfiniteGeodesic_intProdZMod3_ray (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    IsInfiniteGeodesic (SimpleGraph.mulCayley intProdZMod3GenSet)
      (fun t : ℕ ↦ (Multiplicative.ofAdd (ε * (t : ℤ)), 1)) := by
  rw [isInfiniteGeodesic_iff]
  intro m k hmk
  rcases eq_or_lt_of_le hmk with rfl | hlt
  · simp
  · rw [dist_mulCayley_intProdZMod3GenSet_of_ne (fun h ↦ by
      have := congrArg (fun q : IntProdZMod3 ↦ q.1.toAdd) h
      simp only [toAdd_ofAdd] at this; rcases hε with rfl | rfl <;> omega)]
    simp only [toAdd_ofAdd]; rcases hε with rfl | rfl <;> omega

/-- Both `intProdZMod3Proj` and `-intProdZMod3Proj` are Busemann points of
`intProdZMod3GenSet`. -/
theorem intProdZMod3Proj_mem_cayleyBusemannPoints :
    intProdZMod3Proj ∈ cayleyBusemannPoints intProdZMod3GenSet ∧
      (-intProdZMod3Proj) ∈ cayleyBusemannPoints intProdZMod3GenSet := by
  rw [cayleyBusemannPoints_def, mem_busemannPoints_iff]
  refine ⟨⟨fun t : ℕ ↦ (Multiplicative.ofAdd (-1 * (t : ℤ)), 1),
    isInfiniteGeodesic_intProdZMod3_ray (-1) (Or.inr rfl), ?_⟩, ?_⟩
  · refine tendsto_pi_nhds.mpr fun y ↦ tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (y.1.toAdd.natAbs + 2)] with t ht
    rw [← cayleyBusemannFun_def]
    exact (cayleyBusemannFun_intProdZMod3GenSet_of_le_neg (by
      change (-1 : ℤ) * (t : ℤ) ≤ _; omega)).symm
  · rw [mem_busemannPoints_iff]
    refine ⟨fun t : ℕ ↦ (Multiplicative.ofAdd (1 * (t : ℤ)), 1),
      isInfiniteGeodesic_intProdZMod3_ray 1 (Or.inl rfl), ?_⟩
    refine tendsto_pi_nhds.mpr fun y ↦ tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (y.1.toAdd.natAbs + 2)] with t ht
    rw [← cayleyBusemannFun_def]
    exact (cayleyBusemannFun_intProdZMod3GenSet_of_ge_pos (by
      change _ ≤ (1 : ℤ) * (t : ℤ); omega)).symm

private lemma cayleyBusemannPoints_subset_cayleyBusemannBoundary {G : Type*} [Group G]
    (S : Set G) : cayleyBusemannPoints S ⊆ cayleyBusemannBoundary S := by
  rw [cayleyBusemannPoints_def, cayleyBusemannBoundary_def, busemannBoundary_def]
  exact subset_closure

/-- Both the horoboundary and the Busemann boundary of `IntProdZMod3` with respect to
`intProdZMod3GenSet` equal `{intProdZMod3Proj, -intProdZMod3Proj}`. -/
theorem cayleyHoroboundary_and_cayleyBusemannBoundary_intProdZMod3GenSet :
    cayleyHoroboundary intProdZMod3GenSet = {intProdZMod3Proj, -intProdZMod3Proj} ∧
      cayleyBusemannBoundary intProdZMod3GenSet = {intProdZMod3Proj, -intProdZMod3Proj} := by
  have hS := isSymmetricGeneratingSet_intProdZMod3GenSet
  have hfin := finite_intProdZMod3GenSet
  have hpts := intProdZMod3Proj_mem_cayleyBusemannPoints
  have hsub_bdy : ({intProdZMod3Proj, -intProdZMod3Proj} : Set (IntProdZMod3 → ℝ)) ⊆
      cayleyBusemannBoundary intProdZMod3GenSet :=
    Set.pair_subset_iff.mpr
      ⟨cayleyBusemannPoints_subset_cayleyBusemannBoundary _ hpts.1,
        cayleyBusemannPoints_subset_cayleyBusemannBoundary _ hpts.2⟩
  have hbdy_sub_horo := cayleyBusemannBoundary_subset_cayleyHoroboundary hS.closure_eq_top hfin
  have hhoro_sub : cayleyHoroboundary intProdZMod3GenSet ⊆
      {intProdZMod3Proj, -intProdZMod3Proj} := by
    intro ξ hξ; by_contra hnot
    rw [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
    obtain ⟨y₁, hy₁⟩ := Function.ne_iff.mp hnot.1
    obtain ⟨y₂, hy₂⟩ := Function.ne_iff.mp hnot.2
    obtain ⟨z, hz_tend⟩ := exists_seq_tendsto_of_mem_cayleyHorofunctionClosure hS.closure_eq_top
      hfin (mem_cayleyHoroboundary_iff.mp hξ).1
    have hz_div := tendsto_wordLength_atTop_of_tendsto_cayleyHoroboundary hS.closure_eq_top hfin
      hz_tend hξ
    let R : ℕ := max y₁.1.toAdd.natAbs y₂.1.toAdd.natAbs + 2
    have hfun : (fun n ↦ cayleyBusemannFun intProdZMod3GenSet (z n)) =
        fun n ↦ busemannFun (SimpleGraph.mulCayley intProdZMod3GenSet) 1 (z n) :=
      funext fun n ↦ cayleyBusemannFun_def intProdZMod3GenSet (z n)
    have hev_eq := eventually_busemannFun_eq_of_tendsto (hfun ▸ hz_tend)
      ((Set.finite_singleton y₂).insert y₁)
    obtain ⟨n, hneq, hnge⟩ := (hev_eq.and (hz_div.eventually (eventually_ge_atTop R))).exists
    have hzn_ne1 : z n ≠ 1 := fun h1 ↦ by rw [h1, wordLength_one] at hnge; omega
    have hzn_abs : R ≤ (z n).1.toAdd.natAbs := by
      have hlen := wordLength_intProdZMod3GenSet_of_ne_one hzn_ne1; omega
    rcases le_or_gt 0 (z n).1.toAdd with hnonneg | hneg
    · have hz2 : (y₂.1.toAdd.natAbs : ℤ) + 2 ≤ (z n).1.toAdd := by
        have h1 : y₂.1.toAdd.natAbs + 2 ≤ R := Nat.add_le_add_right (le_max_right _ _) 2; omega
      have hbeq : cayleyBusemannFun intProdZMod3GenSet (z n) y₂ = ξ y₂ :=
        (cayleyBusemannFun_def intProdZMod3GenSet (z n)).symm ▸
          hneq y₂ (Set.mem_insert_of_mem y₁ rfl)
      exact hy₂ (hbeq.symm.trans (cayleyBusemannFun_intProdZMod3GenSet_of_ge_pos hz2))
    · have hz1 : (z n).1.toAdd ≤ -((y₁.1.toAdd.natAbs : ℤ) + 2) := by
        have h1 : y₁.1.toAdd.natAbs + 2 ≤ R := Nat.add_le_add_right (le_max_left _ _) 2; omega
      have hbeq : cayleyBusemannFun intProdZMod3GenSet (z n) y₁ = ξ y₁ :=
        (cayleyBusemannFun_def intProdZMod3GenSet (z n)).symm ▸ hneq y₁ (Set.mem_insert y₁ _)
      exact hy₁ (hbeq.symm.trans (cayleyBusemannFun_intProdZMod3GenSet_of_le_neg hz1))
  exact ⟨Set.Subset.antisymm hhoro_sub (hsub_bdy.trans hbdy_sub_horo),
    Set.Subset.antisymm (hbdy_sub_horo.trans hhoro_sub) hsub_bdy⟩

/-! ### 4. Counterexample at Word Length `1` -/

private lemma zmod3_cases : ∀ c : ZMod 3, c = 0 ∨ c = 1 ∨ c = 2 := by decide

/-- **Counterexample at word length `1`**: on `G = IntProdZMod3` (`ℤ × (ℤ / 3ℤ)`, an infinite
virtually `ℤ` group) with finite symmetric generating set `S = intProdZMod3GenSet` (`1 ∉ S`),
subgroup `K = ⊤`, Busemann point `h = intProdZMod3Proj` (`horofunctionStabilizer h = ⊤`, `h`
`1`-Lipschitz and globally additive), and `x = (ofAdd 1, 1) ∈ K \ {1}` satisfying
`wordLength S x = 1` and `h x = wordLength S x`, we have `S ∪ {x, x⁻¹} = S`,
`{g | g ∈ K ∧ h g = 0}.encard = 3`, and `(cayleyBusemannBoundary (S ∪ {x, x⁻¹})).encard = 2`,
refuting `{g | g ∈ K ∧ h g = 0}.encard ≤ (cayleyBusemannBoundary (S ∪ {x, x⁻¹})).encard`. -/
theorem lemma35_counterexample_intProdZMod3 :
    let S := intProdZMod3GenSet
    let K : Subgroup IntProdZMod3 := ⊤
    let h := intProdZMod3Proj
    let x : IntProdZMod3 := (Multiplicative.ofAdd (1 : ℤ), 1)
    IsVirtuallyZ IntProdZMod3 ∧ IsSymmetricGeneratingSet S ∧ S.Finite ∧ (1 : IntProdZMod3) ∉ S ∧
      h ∈ cayleyBusemannPoints S ∧ horofunctionStabilizer h = ⊤ ∧
      (∀ u v : IntProdZMod3, |h u - h v| ≤ ((SimpleGraph.mulCayley S).dist u v : ℝ)) ∧
      (∀ a ∈ K, ∀ b ∈ K, h (a * b) = h a + h b) ∧
      x ∈ K ∧ x ≠ 1 ∧ wordLength S x = 1 ∧ h x = (wordLength S x : ℝ) ∧ S ∪ {x, x⁻¹} = S ∧
      {g : IntProdZMod3 | g ∈ K ∧ h g = 0}.encard = 3 ∧
      (cayleyBusemannBoundary (S ∪ {x, x⁻¹})).encard = 2 ∧
      ¬ ({g : IntProdZMod3 | g ∈ K ∧ h g = 0}.encard ≤
          (cayleyBusemannBoundary (S ∪ {x, x⁻¹})).encard) := by
  dsimp only
  have hS := isSymmetricGeneratingSet_intProdZMod3GenSet
  have hpts := intProdZMod3Proj_mem_cayleyBusemannPoints.1
  have hhoro : intProdZMod3Proj ∈ cayleyHoroboundary intProdZMod3GenSet :=
    cayleyBusemannBoundary_subset_cayleyHoroboundary hS.closure_eq_top finite_intProdZMod3GenSet
      (cayleyBusemannPoints_subset_cayleyBusemannBoundary _ hpts)
  have hspace : intProdZMod3Proj ∈ cayleyHorofunctionSpace intProdZMod3GenSet := by
    rw [cayleyHorofunctionSpace_def]
    exact horoboundary_subset_horofunctionSpace (IsSymmetricGeneratingSet.connected_mulCayley hS) 1
      (cayleyHoroboundary_def intProdZMod3GenSet ▸ hhoro)
  have hstab : horofunctionStabilizer intProdZMod3Proj = ⊤ := eq_top_iff.mpr fun p _ ↦ by
    rw [mem_horofunctionStabilizer_iff (mem_cayleyHorofunctionSpace_iff.mp hspace).1]
    ext y
    simp only [horofunctionAct_apply, intProdZMod3Proj_apply, Prod.fst_mul, Prod.fst_inv,
      toAdd_mul, toAdd_inv, Int.cast_add, Int.cast_neg]; ring
  let x : IntProdZMod3 := (Multiplicative.ofAdd (1 : ℤ), 1)
  have hx1 : x ≠ 1 := fun h1 ↦ by
    have := congrArg (fun q : IntProdZMod3 ↦ q.1.toAdd) h1; simp [x] at this
  have hx_len : wordLength intProdZMod3GenSet x = 1 := by
    simpa [x] using wordLength_intProdZMod3GenSet_of_ne_one hx1
  have hxS : x ∈ intProdZMod3GenSet := mem_intProdZMod3GenSet_iff.mpr ⟨by simp [x], hx1⟩
  have hU_eq : intProdZMod3GenSet ∪ {x, x⁻¹} = intProdZMod3GenSet :=
    Set.union_eq_self_of_subset_right (Set.pair_subset_iff.mpr ⟨hxS, hS.inv_mem hxS⟩)
  let p₀ : IntProdZMod3 := (1, Multiplicative.ofAdd (0 : ZMod 3))
  let p₁ : IntProdZMod3 := (1, Multiplicative.ofAdd (1 : ZMod 3))
  let p₂ : IntProdZMod3 := (1, Multiplicative.ofAdd (2 : ZMod 3))
  have hker_eq : {g : IntProdZMod3 | g ∈ (⊤ : Subgroup IntProdZMod3) ∧ intProdZMod3Proj g = 0} =
      {p₀, p₁, p₂} := by
    ext ⟨a, b⟩
    simp only [Set.mem_ofPred_eq, Subgroup.mem_top, true_and, intProdZMod3Proj_apply,
      Int.cast_eq_zero, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, p₀, p₁, p₂]
    refine ⟨fun ha0 ↦ ?_, by rintro (⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩) <;> rfl⟩
    have ha1 : a = 1 := Multiplicative.toAdd.injective ha0
    rcases zmod3_cases b.toAdd with h0 | h1 | h2
    · exact Or.inl ⟨ha1, Multiplicative.toAdd.injective h0⟩
    · exact Or.inr (Or.inl ⟨ha1, Multiplicative.toAdd.injective h1⟩)
    · exact Or.inr (Or.inr ⟨ha1, Multiplicative.toAdd.injective h2⟩)
  have hker_card :
      {g : IntProdZMod3 | g ∈ (⊤ : Subgroup IntProdZMod3) ∧ intProdZMod3Proj g = 0}.encard = 3 := by
    rw [hker_eq]
    have hne01 : p₀ ≠ p₁ := fun heq ↦ by
      have := Multiplicative.ofAdd.injective (Prod.ext_iff.mp heq).2; revert this; decide
    have hne02 : p₀ ≠ p₂ := fun heq ↦ by
      have := Multiplicative.ofAdd.injective (Prod.ext_iff.mp heq).2; revert this; decide
    have hne12 : p₁ ≠ p₂ := fun heq ↦ by
      have := Multiplicative.ofAdd.injective (Prod.ext_iff.mp heq).2; revert this; decide
    rw [Set.encard_insert_of_notMem (by rw [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto),
      Set.encard_insert_of_notMem (Set.mem_singleton_iff.not.mpr hne12), Set.encard_singleton]
    norm_num
  have hbdy_card : (cayleyBusemannBoundary (intProdZMod3GenSet ∪ {x, x⁻¹})).encard = 2 := by
    rw [hU_eq, cayleyHoroboundary_and_cayleyBusemannBoundary_intProdZMod3GenSet.2]
    have hne_h : intProdZMod3Proj ≠ -intProdZMod3Proj := fun heq ↦ by
      have hv := congrFun heq x; simp [x] at hv; linarith
    rw [Set.encard_insert_of_notMem (Set.mem_singleton_iff.not.mpr hne_h), Set.encard_singleton]
    norm_num
  refine ⟨isVirtuallyZ_intProdZMod3, hS, finite_intProdZMod3GenSet, one_notMem_intProdZMod3GenSet,
    hpts, hstab, (mem_cayleyHorofunctionSpace_iff.mp hspace).2, ?_, Subgroup.mem_top x, hx1,
    hx_len, ?_, hU_eq, hker_card, hbdy_card, ?_⟩
  · intro a _ b _
    simp only [intProdZMod3Proj_apply, Prod.fst_mul, toAdd_mul, Int.cast_add]
  · change intProdZMod3Proj x = (wordLength intProdZMod3GenSet x : ℝ)
    rw [hx_len]; simp [x]
  · rw [hker_card, hbdy_card]; norm_num

end Papers.arxiv_2305_02303

end
