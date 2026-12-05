module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Buratti, Anamari Nakic, "Additivity
   of symmetric and subspace designs", arXiv:2307.08134, https://arxiv.org/abs/2307.08134.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_08134.Defs

/-!
# Strong Additivity of Symmetric Designs (`arxiv-2307.08134`, Section 2)

Formalization of Section 2 of Buratti and Nakic, *Additivity of symmetric and subspace designs*
(`arXiv:2307.08134`): basic parameter identities of symmetric `(v, k, l)` designs, Lemma 2.1
(double-counting intersection lower bound), Theorem 2.2 (explicit strong additivity of any
nontrivial symmetric `(v, k, l)` design with `2 ≤ k - l` under `Fin v → ZMod (k - l)`), a joint
non-vacuity witness on the Fano plane `(7, 3, 1)`, the Fano counterexample showing the literal
Section 1 wording of strong additivity fails, and the `(4, 3, 2)` sharpness counterexample for
`k - l = 1`. All results hold under standard Lean axioms.

## Main declarations

- `symmetricBIBD_block_card_lt`, `symmetricBIBD_param_eq`, `symmetricBIBD_lambda_lt`,
  `symmetricBIBD_card_filter_mem_eq`, `symmetricBIBD_card_inter_eq_of_ne`: standard symmetric
  design parameter identities (`k < v`, `l * (v - 1) = k * (k - 1)`, `l < k`, point replication
  number `k`, and constant block intersection size `l`).
- `lemma_doubleCounting`: Lemma 2.1 — every `k`-subset `X` meets some block in `≥ l + 1` points.
- `isStronglyAdditiveUnder_blocks_of_isSymmetricBIBD`, `theorem_symmetric_stronglyAdditive`:
  Theorem 2.2 — every symmetric `(v, k, l)` design with `2 ≤ v` and `2 ≤ k - l` is strongly
  additive under `B → ZMod (k - l)` and `Fin v → ZMod (k - l)`.
- `fano_isSymmetricBIBD`, `fano_stronglyAdditive`: joint non-vacuity witness on the Fano
  `(7, 3, 1)` design.
- `not_isStronglyAdditiveUnderLiteral_fano`: Fano counterexample to the literal Section 1
  strong-additivity definition.
- `sharpness_four_three_two_counterexample`: `(4, 3, 2)` complete-triple symmetric design has
  `k - l = 1`, fails `IsStronglyAdditiveUnder (Fin 4 → ZMod 1) 3`, and is not additive over any
  abelian group.

## Source correspondence

- `main.tex` (`arXiv:2307.08134`), Section 2:
  - L242–L245: symmetric design consequences (`k < v`, `l < k`, `l * (v - 1) = k * (k - 1)`,
    replication number `k`, block intersection `l`).
  - L252–L267: `lemma_doubleCounting`.
  - L269–L311: `theorem_symmetric_stronglyAdditive`.
-/

namespace Papers.arxiv_2307_08134

public section

section SymmetricParameters

/-- In a symmetric `(v, k, l)` design with `2 ≤ v`, the block size satisfies `k < v`. -/
theorem symmetricBIBD_block_card_lt {V : Type*} [Fintype V] {v k l : ℕ}
    {B : Finset (Finset V)} (hB : B.IsSymmetricBIBD v k l) (hv : 2 ≤ v) : k < v := by
  have hk_le : k ≤ v := (hB.isBIBD.le_of_isTDesign hv).2
  refine lt_of_le_of_ne hk_le fun hkv ↦ ?_
  have hle1 : B.card ≤ 1 := Finset.card_le_one.mpr fun β₁ hβ₁ β₂ hβ₂ ↦ by
    have h1 : β₁ = Finset.univ := Finset.eq_univ_of_card _
      (by rw [hB.isBIBD.card_block hβ₁, hkv, hB.isBIBD.card_ground])
    have h2 : β₂ = Finset.univ := Finset.eq_univ_of_card _
      (by rw [hB.isBIBD.card_block hβ₂, hkv, hB.isBIBD.card_ground])
    exact h1.trans h2.symm
  have hBv : B.card = v := hB.card_blocks
  omega

/-- Trivial parameter identity `l * (v - 1) = k * (k - 1)` for a symmetric `(v, k, l)` design
with `2 ≤ v`. -/
theorem symmetricBIBD_param_eq {V : Type*} [Fintype V] {v k l : ℕ}
    {B : Finset (Finset V)} (hB : B.IsSymmetricBIBD v k l) (hv : 2 ≤ v) :
    l * (v - 1) = k * (k - 1) := by
  let _ : Configuration.IsBlockDesign V B k l := hB.isBIBD.configurationIsBlockDesign
  have hcard_eq : Nat.card V = Nat.card B := by
    simp [Nat.card_eq_fintype_card, hB.isBIBD.card_ground, hB.card_blocks]
  have hV2 : 2 ≤ Nat.card V := by
    simpa [Nat.card_eq_fintype_card, hB.isBIBD.card_ground] using hv
  have hrel := Configuration.IsBlockDesign.mul_pred_eq_card_pred_mul_of_card_eq
    (P := V) (L := B) (k := k) (m := l) hcard_eq hV2 hB.isBIBD.pos
  rw [Nat.card_eq_fintype_card, hB.isBIBD.card_ground] at hrel
  rw [hrel, mul_comm]

/-- In a symmetric `(v, k, l)` design with `2 ≤ v`, `l < k`. -/
theorem symmetricBIBD_lambda_lt {V : Type*} [Fintype V] {v k l : ℕ}
    {B : Finset (Finset V)} (hB : B.IsSymmetricBIBD v k l) (hv : 2 ≤ v) : l < k := by
  have hk2 : 2 ≤ k := (hB.isBIBD.le_of_isTDesign hv).1
  have hkv : k < v := symmetricBIBD_block_card_lt hB hv
  have hrel : l * (v - 1) = k * (k - 1) := symmetricBIBD_param_eq hB hv
  by_contra! hle
  have h1 : k * (k - 1) < k * (v - 1) :=
    Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have h2 : k * (v - 1) ≤ l * (v - 1) := Nat.mul_le_mul_right (v - 1) hle
  omega

/-- Every point of a symmetric `(v, k, l)` design (`2 ≤ v`) lies in exactly `k` blocks. -/
theorem symmetricBIBD_card_filter_mem_eq {V : Type*} [Fintype V] [DecidableEq V]
    {v k l : ℕ} {B : Finset (Finset V)} (hB : B.IsSymmetricBIBD v k l) (hv : 2 ≤ v) (x : V) :
    (B.filter (x ∈ ·)).card = k := by
  let _ : Configuration.IsSymmetricConfig V B k := hB.configurationIsSymmetricConfig hv
  rw [← Finset.lineCount_blockSubtype_eq_card_filter]
  exact Configuration.IsPointRegular.lineCount_eq (P := V) (L := B) x

/-- Any two distinct blocks of a symmetric `(v, k, l)` design (`2 ≤ v`) intersect in exactly
`l` points. -/
theorem symmetricBIBD_card_inter_eq_of_ne {V : Type*} [Fintype V] [DecidableEq V]
    {v k l : ℕ} {B : Finset (Finset V)} (hB : B.IsSymmetricBIBD v k l) (hv : 2 ≤ v)
    {β₁ β₂ : Finset V} (hβ₁ : β₁ ∈ B) (hβ₂ : β₂ ∈ B) (hne : β₁ ≠ β₂) :
    (β₁ ∩ β₂).card = l := by
  let _ : Configuration.IsBlockDesign V B k l := hB.isBIBD.configurationIsBlockDesign
  have hcard_eq : Nat.card V = Nat.card B := by
    simp [Nat.card_eq_fintype_card, hB.isBIBD.card_ground, hB.card_blocks]
  have hV2 : 2 ≤ Nat.card V := by
    simpa [Nat.card_eq_fintype_card, hB.isBIBD.card_ground] using hv
  have hkV : k < Nat.card V := by
    rw [Nat.card_eq_fintype_card, hB.isBIBD.card_ground]
    exact symmetricBIBD_block_card_lt hB hv
  have hne' : (⟨β₁, hβ₁⟩ : B) ≠ ⟨β₂, hβ₂⟩ := fun h ↦ hne (congrArg Subtype.val h)
  rw [← Finset.blockInterCount_blockSubtype_eq_card_inter B ⟨β₁, hβ₁⟩ ⟨β₂, hβ₂⟩]
  exact Configuration.IsBlockDesign.blockInterCount_eq_of_card_eq
    (P := V) (L := B) (k := k) (m := l) hcard_eq hV2 hkV hB.isBIBD.pos hne'

end SymmetricParameters

section DoubleCountingAndStrongAdditivity

/-- If `X` is a `k`-subset of the point set of a symmetric `(v, k, l)` design `(V, B)` with
`2 ≤ v`, then there exists a block `β ∈ B` intersecting `X` in at least `l + 1` points. -/
theorem lemma_doubleCounting {V : Type*} [Fintype V] [DecidableEq V] {v k l : ℕ}
    {B : Finset (Finset V)} (hB : B.IsSymmetricBIBD v k l) (hv : 2 ≤ v)
    {X : Finset V} (hX : X.card = k) :
    ∃ β ∈ B, l + 1 ≤ (β ∩ X).card := by
  have hk2 : 2 ≤ k := (hB.isBIBD.le_of_isTDesign hv).1
  have hlk : l < k := symmetricBIBD_lambda_lt hB hv
  have hrel : l * (v - 1) = k * (k - 1) := symmetricBIBD_param_eq hB hv
  let Φ : Finset (V × Finset V) := (X ×ˢ B).filter (fun p ↦ p.1 ∈ p.2)
  have hΦ₁ : Φ.card = k * k := by
    rw [Finset.card_filter, Finset.sum_product]
    have hrow : ∀ x : V, (∑ β ∈ B, if x ∈ β then 1 else 0) = k := by
      intro x
      rw [← Finset.card_filter]
      exact symmetricBIBD_card_filter_mem_eq hB hv x
    simp_rw [hrow, Finset.sum_const, smul_eq_mul, hX]
  have hΦ₂ : Φ.card = ∑ β ∈ B, (β ∩ X).card := by
    rw [Finset.card_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [← Finset.card_filter]
    congr 1
    ext x
    simp [Finset.mem_inter, and_comm]
  have hsum : k * k = ∑ β ∈ B, (β ∩ X).card := hΦ₁.symm.trans hΦ₂
  by_contra! hall
  have hle : k * k ≤ l * v := by
    calc
      k * k = ∑ β ∈ B, (β ∩ X).card := hsum
      _ ≤ ∑ _β ∈ B, l := Finset.sum_le_sum fun β hβ ↦ Nat.lt_succ_iff.mp (hall β hβ)
      _ = l * v := by rw [Finset.sum_const, smul_eq_mul, hB.card_blocks, mul_comm]
  have hk_eq : k * k = k * (k - 1) + k := by
    calc
      k * k = k * ((k - 1) + 1) := by congr 1; omega
      _ = k * (k - 1) + k := by ring
  have hlv_eq : l * v = l * (v - 1) + l := by
    calc
      l * v = l * ((v - 1) + 1) := by congr 1; omega
      _ = l * (v - 1) + l := by ring
  omega

/-- Strong additivity of a symmetric `(v, k, l)` design (`2 ≤ v`, `2 ≤ k - l`) under the
block-indexed product group `B → ZMod (k - l)`. -/
theorem isStronglyAdditiveUnder_blocks_of_isSymmetricBIBD {V : Type*} [Fintype V]
    {v k l : ℕ} {B : Finset (Finset V)} (hB : B.IsSymmetricBIBD v k l) (hv : 2 ≤ v)
    (hkl : 2 ≤ k - l) :
    IsStronglyAdditiveUnder (B → ZMod (k - l)) k B := by
  classical
  let _ : NeZero (k - l) := ⟨by omega⟩
  have h01 : (0 : ZMod (k - l)) ≠ 1 := by
    intro h
    have hval := congrArg ZMod.val h
    rw [ZMod.val_zero, ← Nat.cast_one, ZMod.val_natCast_of_lt (by omega : 1 < k - l)] at hval
    omega
  let f : V → (B → ZMod (k - l)) := fun x γ ↦ if x ∈ γ.1 then 0 else 1
  have hinj : Function.Injective f := by
    intro x₁ x₂ hf
    by_contra hne
    have hex : ∃ β ∈ B, x₁ ∈ β ∧ x₂ ∉ β := by
      by_contra! hall
      have hsub : B.filter (x₁ ∈ ·) ⊆ B.filter (fun β ↦ x₁ ∈ β ∧ x₂ ∈ β) := by
        intro β hβ
        rw [Finset.mem_filter] at hβ ⊢
        exact ⟨hβ.1, hβ.2, hall β hβ.1 hβ.2⟩
      have hle := Finset.card_le_card hsub
      rw [symmetricBIBD_card_filter_mem_eq hB hv x₁, hB.isBIBD.card_filter_pair_eq hne] at hle
      omega
    rcases hex with ⟨β, hβ, hx₁, hx₂⟩
    have hval : (0 : ZMod (k - l)) = 1 := by
      simpa [f, hx₁, hx₂] using congrFun hf ⟨β, hβ⟩
    exact h01 hval
  have hsum_comp : ∀ (β : Finset V) (γ : B),
      (∑ x ∈ β, f x γ) = (((β \ γ.1).card : ℕ) : ZMod (k - l)) := by
    intro β γ
    simp only [f]
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_one]
    congr 2
    ext x
    simp [Finset.mem_sdiff]
  refine (isStronglyAdditiveUnder_iff (B → ZMod (k - l))).mpr ⟨f, hinj, fun β ↦ ⟨?_, ?_⟩⟩
  · intro hβ
    refine ⟨hB.isBIBD.card_block hβ, ?_⟩
    ext γ
    rw [Finset.sum_apply, hsum_comp β γ]
    by_cases hEq : γ.1 = β
    · simp [hEq]
    · have hinter : (β ∩ γ.1).card = l :=
        symmetricBIBD_card_inter_eq_of_ne hB hv hβ γ.2 (Ne.symm hEq)
      have hsdiff : (β \ γ.1).card = k - l := by
        have hsum_card := Finset.card_sdiff_add_card_inter β γ.1
        rw [hB.isBIBD.card_block hβ, hinter] at hsum_card
        omega
      rw [hsdiff, ZMod.natCast_self]
      rfl
  · rintro ⟨hβ_card, hβ_zero⟩
    obtain ⟨γ, hγ, hγ_inter⟩ := lemma_doubleCounting hB hv hβ_card
    have h0 := congrFun hβ_zero ⟨γ, hγ⟩
    rw [Finset.sum_apply, hsum_comp β ⟨γ, hγ⟩] at h0
    change (((β \ γ).card : ℕ) : ZMod (k - l)) = 0 at h0
    have hlt : (β \ γ).card < k - l := by
      have hsum_card := Finset.card_sdiff_add_card_inter β γ
      rw [hβ_card, Finset.inter_comm] at hsum_card
      omega
    have hval : (β \ γ).card = 0 := by
      have hv0 := congrArg ZMod.val h0
      rwa [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hv0
    have hsub : β ⊆ γ := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hval)
    have heq : β = γ :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hβ_card, hB.isBIBD.card_block hγ])
    rwa [heq]

/-- Every symmetric `(v, k, l)` design with `2 ≤ v` and `2 ≤ k - l` is strongly additive under
`Fin v → ZMod (k - l)`. -/
theorem theorem_symmetric_stronglyAdditive {V : Type*} [Fintype V] {v k l : ℕ}
    {B : Finset (Finset V)} (hB : B.IsSymmetricBIBD v k l) (hv : 2 ≤ v) (hkl : 2 ≤ k - l) :
    IsStronglyAdditiveUnder (Fin v → ZMod (k - l)) k B := by
  classical
  let eIdx : B ≃ Fin v := Fintype.equivFinOfCardEq (by simpa using hB.card_blocks)
  let eAdd : (B → ZMod (k - l)) ≃+ (Fin v → ZMod (k - l)) :=
    { toFun := fun g i ↦ g (eIdx.symm i)
      invFun := fun h γ ↦ h (eIdx γ)
      left_inv := fun g ↦ by ext γ; simp
      right_inv := fun h ↦ by ext i; simp
      map_add' := fun g₁ g₂ ↦ by ext i; rfl }
  exact (isStronglyAdditiveUnder_blocks_of_isSymmetricBIBD hB hv hkl).of_addEquiv eAdd

end DoubleCountingAndStrongAdditivity

section WitnessesAndCounterexamples

/-- Joint non-vacuity witness (part 1): the Paley Fano difference-set development on `ZMod 7`
is a symmetric `(7, 3, 1)` design. -/
theorem fano_isSymmetricBIBD :
    Finset.paleySevenDiffSet.differenceSetDevelopment.IsSymmetricBIBD 7 3 1 :=
  Finset.isSymmetricBIBD_differenceSetDevelopment_paleySevenDiffSet

/-- Joint non-vacuity witness (part 2): the Fano `(7, 3, 1)` design (`2 ≤ 7`, `2 ≤ 3 - 1`) is
strongly additive under `Fin 7 → ZMod 2`. -/
theorem fano_stronglyAdditive :
    IsStronglyAdditiveUnder (Fin 7 → ZMod 2) 3
      Finset.paleySevenDiffSet.differenceSetDevelopment :=
  theorem_symmetric_stronglyAdditive fano_isSymmetricBIBD (by decide) (by decide)

/-- The Fano `(7, 3, 1)` design has only `7` blocks, whereas `Fin 7 → ZMod 2` contains at least
`8` distinct zero-sum `3`-subsets (namely `{e i, e j, e i + e j}` for `i < j`), so ambient-group
strong additivity `IsStronglyAdditiveUnderLiteral (Fin 7 → ZMod 2) 3` fails. -/
theorem not_isStronglyAdditiveUnderLiteral_fano :
    ¬ IsStronglyAdditiveUnderLiteral (Fin 7 → ZMod 2) 3
      Finset.paleySevenDiffSet.differenceSetDevelopment := by
  intro hlit
  rw [isStronglyAdditiveUnderLiteral_def] at hlit
  rcases hlit with ⟨f, _, hrange⟩
  let e : Fin 7 → (Fin 7 → ZMod 2) := fun i ↦ Pi.single i (1 : ZMod 2)
  let triple : Fin 7 × Fin 7 → Finset (Fin 7 → ZMod 2) :=
    fun p ↦ {e p.1, e p.2, e p.1 + e p.2}
  let pairs : Finset (Fin 7 × Fin 7) := Finset.univ.filter (fun p ↦ p.1 < p.2)
  have he_ne_single : ∀ {a b : Fin 7}, a ≠ b → e a ≠ e b := by
    intro a b hab h
    have hval := congrFun h a
    simp [e, hab] at hval
  have he_ne_sum : ∀ {a b c : Fin 7}, b < c → e a ≠ e b + e c := by
    intro a b c hbc h
    have hb : e a b = (e b + e c) b := congrFun h b
    have hc : e a c = (e b + e c) c := congrFun h c
    have hne : b ≠ c := ne_of_lt hbc
    simp only [e, Pi.add_apply, Pi.single_apply, hne, hne.symm, ite_true, ite_false,
      add_zero, zero_add] at hb hc
    have hba : b = a := by
      by_contra hne'
      simp [hne'] at hb
    have hca : c = a := by
      by_contra hne'
      simp [hne'] at hc
    omega
  have htriple_card : ∀ p ∈ pairs, (triple p).card = 3 := by
    intro p hp
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have h12 : e p.1 ≠ e p.2 := he_ne_single (ne_of_lt hlt)
    have h13 : e p.1 ≠ e p.1 + e p.2 := he_ne_sum hlt
    have h23 : e p.2 ≠ e p.1 + e p.2 := he_ne_sum hlt
    simp only [triple]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · exact Finset.mem_singleton.not.mpr h23
    · simp [h12, h13]
  have htriple_sum : ∀ p ∈ pairs, ∑ g ∈ triple p, g = 0 := by
    intro p hp
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have h12 : e p.1 ≠ e p.2 := he_ne_single (ne_of_lt hlt)
    have h13 : e p.1 ≠ e p.1 + e p.2 := he_ne_sum hlt
    have h23 : e p.2 ≠ e p.1 + e p.2 := he_ne_sum hlt
    simp only [triple]
    rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
      Finset.sum_singleton]
    ext i
    simp only [Pi.add_apply, Pi.zero_apply]
    calc
      e p.1 i + (e p.2 i + (e p.1 i + e p.2 i)) = 2 * (e p.1 i + e p.2 i) := by ring
      _ = 0 := by rw [show (2 : ZMod 2) = 0 from rfl, zero_mul]
  have hinjOn : Set.InjOn triple (pairs : Set (Fin 7 × Fin 7)) := by
    intro p hp q hq heq
    have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have hq_lt : q.1 < q.2 := (Finset.mem_filter.mp hq).2
    have hmem1 : e p.1 ∈ triple q := by
      rw [← heq]
      exact Finset.mem_insert_self _ _
    have hmem2 : e p.2 ∈ triple q := by
      rw [← heq]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hp1 : p.1 = q.1 ∨ p.1 = q.2 := by
      simp only [triple, Finset.mem_insert, Finset.mem_singleton] at hmem1
      rcases hmem1 with h | h | h
      · exact Or.inl (by by_contra hne; exact he_ne_single hne h)
      · exact Or.inr (by by_contra hne; exact he_ne_single hne h)
      · exact False.elim (he_ne_sum hq_lt h)
    have hp2 : p.2 = q.1 ∨ p.2 = q.2 := by
      simp only [triple, Finset.mem_insert, Finset.mem_singleton] at hmem2
      rcases hmem2 with h | h | h
      · exact Or.inl (by by_contra hne; exact he_ne_single hne h)
      · exact Or.inr (by by_contra hne; exact he_ne_single hne h)
      · exact False.elim (he_ne_sum hq_lt h)
    ext <;> omega
  let T : Finset (Finset (Fin 7 → ZMod 2)) := pairs.image triple
  have hT_card : 7 < T.card := by
    rw [Finset.card_image_of_injOn hinjOn]
    have h7 : 7 < pairs.card := by decide
    exact h7
  have hT_mem : ∀ S ∈ T, S ∈ {S : Finset (Fin 7 → ZMod 2) | S.card = 3 ∧ ∑ g ∈ S, g = 0} := by
    intro S hS
    rcases Finset.mem_image.mp hS with ⟨p, hp, rfl⟩
    exact ⟨htriple_card p hp, htriple_sum p hp⟩
  rw [← hrange] at hT_mem
  simp only [Set.mem_range] at hT_mem
  let φ : T → Finset.paleySevenDiffSet.differenceSetDevelopment :=
    fun S ↦ Classical.choose (hT_mem S.1 S.2)
  have hφ_inj : Function.Injective φ := by
    intro S₁ S₂ h
    apply Subtype.ext
    have h1 := Classical.choose_spec (hT_mem S₁.1 S₁.2)
    have h2 := Classical.choose_spec (hT_mem S₂.1 S₂.2)
    dsimp only [φ] at h
    rw [← h1, ← h2, h]
  have hle := Fintype.card_le_of_injective φ hφ_inj
  simp only [Fintype.card_coe] at hle
  rw [fano_isSymmetricBIBD.card_blocks] at hle
  omega

/-- Sharpness witness for the `2 ≤ k - l` hypothesis: the complete `3`-subset design
`B = (Finset.univ : Finset (Fin 4)).powersetCard 3` is a symmetric `(4, 3, 2)` design with
`k - l = 1`, is not strongly additive under `Fin 4 → ZMod (3 - 2)`, and fails
`Finset.IsAdditiveDesign` (hence is not `G`-additive for any abelian group `G`). -/
theorem sharpness_four_three_two_counterexample :
    let B : Finset (Finset (Fin 4)) := (Finset.univ : Finset (Fin 4)).powersetCard 3
    B.IsSymmetricBIBD 4 3 2 ∧
      ¬ IsStronglyAdditiveUnder (Fin 4 → ZMod (3 - 2)) 3 B ∧
      ¬ B.IsAdditiveDesign := by
  intro B
  refine ⟨Finset.isSymmetricBIBD_powersetCard_three_fin_four, ?_, ?_⟩
  · intro h
    rcases (isStronglyAdditiveUnder_iff (Fin 4 → ZMod (3 - 2))).mp h with ⟨f, hinj, -⟩
    have hle := Fintype.card_le_of_injective f hinj
    have hcard : Fintype.card (Fin 4 → ZMod (3 - 2)) = 1 := by simp
    rw [Fintype.card_fin, hcard] at hle
    omega
  · rw [Finset.isAdditiveDesign_def]
    let S : Finset (Fin 4) := {0, 1}
    let b₁ : B := ⟨insert 2 S, by decide⟩
    let b₂ : B := ⟨insert 3 S, by decide⟩
    exact BlockIncidence.not_isAdditiveDesign_of_insert_eq
      (blocks := fun b : B ↦ b.1) (b₁ := b₁) (b₂ := b₂)
      (by decide) (by decide) (by decide) rfl rfl

end WitnessesAndCounterexamples

end

end Papers.arxiv_2307_08134
