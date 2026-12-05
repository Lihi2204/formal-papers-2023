module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trung Chau, Selvi Kara, Augustine O'Keefe,
   "The MorseResolutions package for Macaulay2", arXiv:2307.03633v1,
   https://arxiv.org/abs/2307.03633v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_03633.CycleBridgeDefs
public import Papers.arxiv_2307_03633.CycleBridgeFriendly
public import Papers.arxiv_2307_03633.TrimmedFourCycle
public import PaperLib.RingTheory.GradedResolution.MonomialResolution.Minimality

/-!
# Running Examples from "The MorseResolutions Package for Macaulay2"

Formalization of all concrete computational examples from Sections 2–4 of Chau–Kara–O'Keefe
(`arXiv:2307.03633`): `ex:BWmatching` (`bwIdeal`, `bwExample_sigma1..3`), the triangle edge
ideal (`i8` / `o9`, `cycleThree_all_orders_o9`), and the running 4-cycle example (`ex:1` /
`ex:package1`, outputs `o3`–`o17`) under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2307_03633

universe u

open MvPolynomial SimpleGraph

/-! ### 1. Example `ex:BWmatching` (Batzies–Welker / Barile–Macchia Lyubeznik Matching) -/

section BWExample

private def bwVec : Fin 6 → Fin 8 → ℕ := ![ ![1,1,1,1,0,0,0,0], ![0,1,1,0,1,1,0,0],
  ![1,1,0,0,1,0,0,0], ![1,1,0,0,0,0,1,0], ![0,1,1,0,0,0,0,1], ![0,0,0,0,0,0,1,1] ]
/-- Exponent vectors `m₁, …, m₆` in `Fin 8 →₀ ℕ` for Example `ex:BWmatching`. -/
noncomputable def bwExp (i : Fin 6) : Fin 8 →₀ ℕ := Finsupp.equivFunOnFinite.symm
  ((![ ![1,1,1,1,0,0,0,0], ![0,1,1,0,1,1,0,0], ![1,1,0,0,1,0,0,0], ![1,1,0,0,0,0,1,0],
       ![0,1,1,0,0,0,0,1], ![0,0,0,0,0,0,1,1] ] : Fin 6 → Fin 8 → ℕ) i)
/-- Definitional unfolding of `bwExp`. -/
lemma bwExp_def (i : Fin 6) : bwExp i = Finsupp.equivFunOnFinite.symm
    ((![ ![1,1,1,1,0,0,0,0], ![0,1,1,0,1,1,0,0], ![1,1,0,0,1,0,0,0], ![1,1,0,0,0,0,1,0],
         ![0,1,1,0,0,0,0,1], ![0,0,0,0,0,0,1,1] ] : Fin 6 → Fin 8 → ℕ) i) := by rw [bwExp]
/-- Coordinate evaluation of `bwExp`. -/
@[simp] theorem bwExp_apply (i : Fin 6) (v : Fin 8) : bwExp i v =
    (![ ![1,1,1,1,0,0,0,0], ![0,1,1,0,1,1,0,0], ![1,1,0,0,1,0,0,0], ![1,1,0,0,0,0,1,0],
        ![0,1,1,0,0,0,0,1], ![0,0,0,0,0,0,1,1] ] : Fin 6 → Fin 8 → ℕ) i v := by
  rw [bwExp_def]; rfl
private lemma bwExp_eq (i : Fin 6) (v : Fin 8) : bwExp i v = bwVec i v := by rw [bwExp_apply]; rfl
private lemma bwVec_props : (∀ i j : Fin 6, (∀ v, bwVec i v = bwVec j v) → i = j) ∧
    (∀ i j : Fin 6, i ≠ j → (∀ v, bwVec i v ≤ bwVec j v) → False) := by decide
/-- Injectivity of `bwExp`. -/
theorem bwExp_injective : Function.Injective bwExp := fun _ _ h ↦
  bwVec_props.1 _ _ fun v ↦ by rw [← bwExp_eq _ v, ← bwExp_eq _ v, h]
/-- Coordinatewise antichain property of `bwExp`. -/
theorem bwExp_pairwise_not_le : Pairwise fun i j ↦ ¬ bwExp i ≤ bwExp j := fun _ _ hij hle ↦
  bwVec_props.2 _ _ hij fun v ↦ by rw [← bwExp_eq _ v, ← bwExp_eq _ v]; exact hle v
/-- Monomial ideal `I = (m₁, m₂, m₃, m₄, m₅, m₆) ⊆ k[x₁, …, x₈]` from Example `ex:BWmatching`. -/
noncomputable def bwIdeal (k : Type*) [CommRing k] : Ideal (MvPolynomial (Fin 8) k) :=
  Ideal.span { X 0 * X 1 * X 2 * X 3, X 1 * X 2 * X 4 * X 5, X 0 * X 1 * X 4,
    X 0 * X 1 * X 6, X 1 * X 2 * X 7, X 6 * X 7 }
/-- Definitional unfolding of `bwIdeal`. -/
lemma bwIdeal_def (k : Type*) [CommRing k] :
    bwIdeal k = Ideal.span { X 0 * X 1 * X 2 * X 3, X 1 * X 2 * X 4 * X 5, X 0 * X 1 * X 4,
      X 0 * X 1 * X 6, X 1 * X 2 * X 7, X 6 * X 7 } := by rw [bwIdeal]
/-- `bwIdeal k` is spanned by the monic monomials `monomial (bwExp i) 1`. -/
theorem bwIdeal_eq_span_bwExp (k : Type*) [CommRing k] :
    bwIdeal k = Ideal.span (Set.range fun i : Fin 6 ↦ monomial (bwExp i) (1 : k)) := by
  have hm : ∀ i : Fin 6, monomial (bwExp i) (1 : k) =
      ![X 0 * X 1 * X 2 * X 3, X 1 * X 2 * X 4 * X 5, X 0 * X 1 * X 4, X 0 * X 1 * X 6,
        X 1 * X 2 * X 7, X 6 * X 7] i := fun i ↦ by
    fin_cases i <;> simp only [X, monomial_mul_monomial, mul_one] <;> exact congrArg
      (monomial · (1 : k)) (Finsupp.ext fun v ↦ by fin_cases v <;> simp [bwExp_apply])
  rw [bwIdeal_def]; congr 1; ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_range]; refine ⟨fun h ↦ ?_, fun ⟨i, hi⟩ ↦ by rw [← hi, hm]; fin_cases i <;> simp⟩
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [⟨0, hm 0⟩, ⟨1, hm 1⟩, ⟨2, hm 2⟩, ⟨3, hm 3⟩, ⟨4, hm 4⟩, ⟨5, hm 5⟩]
/-- Canonical bijection `Fin 6 ≃ minimalMonomialGenFinset (bwIdeal k)`. -/
noncomputable def bwGenEquiv (k : Type*) [CommRing k] [Nontrivial k] :
    Fin 6 ≃ minimalMonomialGenFinset (bwIdeal k) :=
  minimalMonomialGenEquivOfAntichain bwExp_injective bwExp_pairwise_not_le
    (bwIdeal_eq_span_bwExp k)
/-- Definitional unfolding of `bwGenEquiv`. -/
lemma bwGenEquiv_def (k : Type*) [CommRing k] [Nontrivial k] : bwGenEquiv k =
    minimalMonomialGenEquivOfAntichain bwExp_injective bwExp_pairwise_not_le
      (bwIdeal_eq_span_bwExp k) := by rw [bwGenEquiv]
/-- Underlying monomial of `bwGenEquiv k i`. -/
@[simp] theorem coe_bwGenEquiv (k : Type*) [CommRing k] [Nontrivial k] (i : Fin 6) :
    (bwGenEquiv k i : MvPolynomial (Fin 8) k) = monomial (bwExp i) (1 : k) := by
  rw [bwGenEquiv_def, coe_minimalMonomialGenEquivOfAntichain]
/-- Exponent tuple of `bwGenEquiv k i`. -/
@[simp] theorem genExp_bwGenEquiv (k : Type*) [CommRing k] [Nontrivial k] (i : Fin 6) :
    genExp (bwGenEquiv k i) = bwExp i := by
  rw [bwGenEquiv_def, genExp_minimalMonomialGenEquivOfAntichain]
/-- Reversed linear order `5 < 4 < 3 < 2 < 1 < 0` on `Fin 6`. -/
@[instance_reducible] def bwOrderFin : LinearOrder (Fin 6) :=
  @linearOrderOfEquiv (Fin 6)ᵒᵈ (Fin 6) inferInstance OrderDual.ofDual
/-- Definitional unfolding of `bwOrderFin`. -/
lemma bwOrderFin_def : bwOrderFin =
    @linearOrderOfEquiv (Fin 6)ᵒᵈ (Fin 6) inferInstance OrderDual.ofDual := by rw [bwOrderFin]
/-- Total order `m₁ > m₂ > m₃ > m₄ > m₅ > m₆` on `𝒢(bwIdeal k)`. -/
@[instance_reducible] noncomputable def bwOrder (k : Type*) [CommRing k] [Nontrivial k] :
    LinearOrder (minimalMonomialGenFinset (bwIdeal k)) :=
  @linearOrderOfEquiv _ _ bwOrderFin (bwGenEquiv k)
/-- Definitional unfolding of `bwOrder`. -/
lemma bwOrder_def (k : Type*) [CommRing k] [Nontrivial k] :
    bwOrder k = @linearOrderOfEquiv _ _ bwOrderFin (bwGenEquiv k) := by rw [bwOrder]

private lemma bwOrder_le_iff (k : Type*) [CommRing k] [Nontrivial k] (a b : Fin 6) :
    @LE.le _ (bwOrder k).toLE (bwGenEquiv k a) (bwGenEquiv k b) ↔ b ≤ a := by
  rw [bwOrder_def, @linearOrderOfEquiv_apply_le_iff _ _ bwOrderFin (bwGenEquiv k), bwOrderFin_def,
    @linearOrderOfEquiv_le_iff (Fin 6)ᵒᵈ (Fin 6) inferInstance OrderDual.ofDual]
  exact OrderDual.toDual_le_toDual
private lemma bwOrder_lt_iff (k : Type*) [CommRing k] [Nontrivial k] (a b : Fin 6) :
    @LT.lt _ (bwOrder k).toLT (bwGenEquiv k a) (bwGenEquiv k b) ↔ b < a := by
  let _ := bwOrder k; simp only [lt_iff_le_not_ge, bwOrder_le_iff]
private lemma bw_dvd_cellLcm_iff (k : Type*) [CommRing k] [Nontrivial k] (S : Finset (Fin 6))
    (i : Fin 6) : (bwGenEquiv k i : MvPolynomial (Fin 8) k) ∣
      cellLcm (S.map (bwGenEquiv k).toEmbedding) ↔ ∀ v, bwVec i v ≤ S.sup (bwVec · v) := by
  classical
  have hsup : ∀ v, (S.sup (genExp ∘ (bwGenEquiv k).toEmbedding)) v = S.sup (bwVec · v) :=
    fun v ↦ by induction S using Finset.induction_on with
      | empty => simp [bot_eq_zero]
      | insert a s _ ih =>
        rw [Finset.sup_insert, Finset.sup_insert, Finsupp.sup_apply, ih, Function.comp_apply,
          Equiv.coe_toEmbedding, genExp_bwGenEquiv, bwExp_eq]
  rw [coe_dvd_cellLcm_iff, genExp_bwGenEquiv, cellLcmExp_def, Finset.sup_map, Finsupp.le_def]
  simp only [hsup, bwExp_eq]
private lemma bw_filter_ge_map (k : Type*) [CommRing k] [Nontrivial k] (S : Finset (Fin 6))
    (z : Fin 6) : @Finset.filter _ (fun y ↦ @LE.le _ (bwOrder k).toLE (bwGenEquiv k z) y)
      ((bwOrder k).toDecidableLE (bwGenEquiv k z)) (S.map (bwGenEquiv k).toEmbedding) =
      (S.filter (· ≤ z)).map (bwGenEquiv k).toEmbedding := by
  ext m; simp only [Finset.mem_filter, Finset.mem_map, Equiv.coe_toEmbedding]
  exact ⟨fun ⟨⟨j, hj, hjm⟩, hle⟩ ↦ ⟨j, ⟨hj, (bwOrder_le_iff k z j).mp (hjm ▸ hle)⟩, hjm⟩,
    fun ⟨j, ⟨hj, hle⟩, hjm⟩ ↦ ⟨⟨j, hj, hjm⟩, hjm ▸ (bwOrder_le_iff k z j).mpr hle⟩⟩
private lemma bw_mem_lyuIdx_iff (k : Type*) [CommRing k] [Nontrivial k] (S : Finset (Fin 6))
    (r : ℕ) : r ∈ lyubeznikIndexSet (bwOrder k) (S.map (bwGenEquiv k).toEmbedding) ↔
      ∃ z ∈ S, (S.filter (· ≤ z)).card = r ∧ ∃ m : Fin 6, z < m ∧
        ∀ v, bwVec m v ≤ (S.filter (· ≤ z)).sup (bwVec · v) := by
  rw [mem_lyubeznikIndexSet_iff_exists_mem]; refine ⟨fun ⟨x, hx, hc, m, hl, hd⟩ ↦ ?_, ?_⟩
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hx; obtain ⟨j, rfl⟩ := (bwGenEquiv k).surjective m
    simp only [Equiv.coe_toEmbedding] at hc hd ⊢; rw [bw_filter_ge_map, Finset.card_map] at hc
    rw [bw_filter_ge_map, bw_dvd_cellLcm_iff] at hd
    exact ⟨z, hz, hc, j, (bwOrder_lt_iff k j z).mp hl, hd⟩
  · rintro ⟨z, hz, hc, j, hl, hd⟩; exact ⟨bwGenEquiv k z, Finset.mem_map.mpr ⟨z, hz, rfl⟩,
      by rw [bw_filter_ge_map, Finset.card_map]; exact hc, bwGenEquiv k j,
      (bwOrder_lt_iff k j z).mpr hl, by rw [bw_filter_ge_map, bw_dvd_cellLcm_iff]; exact hd⟩

/-- Cell `σ₁ = {m₁, m₄, m₅}` in Example `ex:BWmatching`. -/
noncomputable def bwCellOne (k : Type*) [CommRing k] [Nontrivial k] : TaylorCell (bwIdeal k) :=
  ({0, 3, 4} : Finset (Fin 6)).map (bwGenEquiv k).toEmbedding
/-- Definitional unfolding of `bwCellOne`. -/
lemma bwCellOne_def (k : Type*) [CommRing k] [Nontrivial k] : bwCellOne k =
    ({0, 3, 4} : Finset (Fin 6)).map (bwGenEquiv k).toEmbedding := by rw [bwCellOne]
/-- Cell `σ₂ = {m₁, m₂, m₃}` in Example `ex:BWmatching`. -/
noncomputable def bwCellTwo (k : Type*) [CommRing k] [Nontrivial k] : TaylorCell (bwIdeal k) :=
  ({0, 1, 2} : Finset (Fin 6)).map (bwGenEquiv k).toEmbedding
/-- Definitional unfolding of `bwCellTwo`. -/
lemma bwCellTwo_def (k : Type*) [CommRing k] [Nontrivial k] : bwCellTwo k =
    ({0, 1, 2} : Finset (Fin 6)).map (bwGenEquiv k).toEmbedding := by rw [bwCellTwo]
/-- Cell `σ₃ = {m₂, m₃, m₄}` in Example `ex:BWmatching`. -/
noncomputable def bwCellThree (k : Type*) [CommRing k] [Nontrivial k] : TaylorCell (bwIdeal k) :=
  ({1, 2, 3} : Finset (Fin 6)).map (bwGenEquiv k).toEmbedding
/-- Definitional unfolding of `bwCellThree`. -/
lemma bwCellThree_def (k : Type*) [CommRing k] [Nontrivial k] : bwCellThree k =
    ({1, 2, 3} : Finset (Fin 6)).map (bwGenEquiv k).toEmbedding := by rw [bwCellThree]
private lemma bw_num : (∀ v, bwVec 5 v ≤ ({0, 3, 4} : Finset (Fin 6)).sup (bwVec · v)) ∧
    (∀ v, bwVec 2 v ≤ ({0, 1} : Finset (Fin 6)).sup (bwVec · v)) ∧
    (∀ z ∈ ({0, 1, 2} : Finset (Fin 6)), (({0, 1, 2} : Finset (Fin 6)).filter (· ≤ z)).card = 3 →
      ∀ m, z < m → (∀ v, bwVec m v ≤
        (({0, 1, 2} : Finset (Fin 6)).filter (· ≤ z)).sup (bwVec · v)) → False) ∧
    (∀ z ∈ ({0, 1, 2} : Finset (Fin 6)),
      (({0, 1, 2} : Finset (Fin 6)).filter (· ≤ z)).card = 2 → z = 1) ∧
    (∀ z ∈ ({1, 2, 3} : Finset (Fin 6)), ∀ m, z < m → (∀ v, bwVec m v ≤
      (({1, 2, 3} : Finset (Fin 6)).filter (· ≤ z)).sup (bwVec · v)) → False) := by decide

/-- For `σ₁ = {m₁, m₄, m₅}` in Example `ex:BWmatching`: `v_L(σ₁) = 3`, `m_L(σ₁) = m₆`, and
`(σ₁ ∪ {m₆}, σ₁)` lies in the Lyubeznik matching. -/
theorem bwExample_sigma1 (k : Type*) [CommRing k] [Nontrivial k] :
    lyubeznikV (bwOrder k) (bwCellOne k) = (3 : WithBot ℕ) ∧
      (∀ hne : lyubeznikV (bwOrder k) (bwCellOne k) ≠ ⊥,
        lyubeznikMinGen (bwOrder k) (bwCellOne k) hne = bwGenEquiv k 5) ∧
      (let _ := (bwOrder k).toDecidableEq
       (insert (bwGenEquiv k 5) (bwCellOne k), bwCellOne k) ∈
          lyubeznikMatching (bwIdeal k) (bwOrder k)) := by
  have hc : (bwCellOne k).card = 3 := by rw [bwCellOne_def, Finset.card_map]; decide
  have hV : lyubeznikV (bwOrder k) (bwCellOne k) = ((3 : ℕ) : WithBot ℕ) :=
    (lyubeznikV_eq_coe_iff _ _).mpr ⟨bwCellOne_def k ▸ (bw_mem_lyuIdx_iff k _ _).mpr
      ⟨4, by decide, by decide, 5, by decide, bw_num.1⟩,
      fun r hr ↦ ((mem_lyubeznikIndexSet_iff _ _).mp hr).1.2.trans_eq hc⟩
  have hne : lyubeznikV (bwOrder k) (bwCellOne k) ≠ ⊥ := by rw [hV]; simp
  have hmin : lyubeznikMinGen (bwOrder k) (bwCellOne k) hne = bwGenEquiv k 5 := by
    let _ := bwOrder k; refine le_antisymm (lyubeznikMinGen_le_of_dvd_prefix _ _ hne (by
      rw [lyubeznikVNat_eq_of_lyubeznikV_eq_coe _ hV, ← hc, lyubeznikPrefix_card, bwCellOne_def,
        bw_dvd_cellLcm_iff]; exact bw_num.1)) ?_
    obtain ⟨j, hj⟩ := (bwGenEquiv k).surjective (lyubeznikMinGen (bwOrder k) (bwCellOne k) hne)
    rw [← hj, bwOrder_le_iff]; exact Fin.le_last j
  let _ := (bwOrder k).toDecidableEq
  refine ⟨hV, fun _ ↦ hmin, (mem_lyubeznikMatching_iff_bot (bwOrder k)).mpr ⟨hne, fun h ↦ ?_,
    by rw [hmin]⟩⟩
  rw [hmin, bwCellOne_def, Finset.mem_map] at h; rcases h with ⟨j, hj, hje⟩
  exact absurd ((bwGenEquiv k).injective hje ▸ hj) (by decide)

/-- For `σ₂ = {m₁, m₂, m₃}` in Example `ex:BWmatching`: `v_L(σ₂) = 2`, `m_L(σ₂) = m₃`, and
`(σ₂, σ₂ \ {m₃})` lies in the Lyubeznik matching. -/
theorem bwExample_sigma2 (k : Type*) [CommRing k] [Nontrivial k] :
    lyubeznikV (bwOrder k) (bwCellTwo k) = (2 : WithBot ℕ) ∧
      (∀ hne : lyubeznikV (bwOrder k) (bwCellTwo k) ≠ ⊥,
        lyubeznikMinGen (bwOrder k) (bwCellTwo k) hne = bwGenEquiv k 2) ∧
      (let _ := (bwOrder k).toDecidableEq
       (bwCellTwo k, (bwCellTwo k).erase (bwGenEquiv k 2)) ∈
          lyubeznikMatching (bwIdeal k) (bwOrder k)) := by
  have hc : (bwCellTwo k).card = 3 := by rw [bwCellTwo_def, Finset.card_map]; decide
  have hV : lyubeznikV (bwOrder k) (bwCellTwo k) = ((2 : ℕ) : WithBot ℕ) :=
    (lyubeznikV_eq_coe_iff _ _).mpr ⟨bwCellTwo_def k ▸ (bw_mem_lyuIdx_iff k _ _).mpr
      ⟨1, by decide, by decide, 2, by decide, bw_num.2.1⟩, fun r hr ↦ by
        have hr3 := ((mem_lyubeznikIndexSet_iff _ _).mp hr).1.2.trans_eq hc; by_contra hlt
        have hr' : 3 ∈ lyubeznikIndexSet (bwOrder k) (bwCellTwo k) := (by omega : r = 3) ▸ hr
        rw [bwCellTwo_def, bw_mem_lyuIdx_iff] at hr'
        rcases hr' with ⟨z, hz, hzc, m, hm, hd⟩; exact bw_num.2.2.1 z hz hzc m hm hd⟩
  have hne : lyubeznikV (bwOrder k) (bwCellTwo k) ≠ ⊥ := by rw [hV]; simp
  have hmin : lyubeznikMinGen (bwOrder k) (bwCellTwo k) hne = bwGenEquiv k 2 := by
    let _ := bwOrder k; have hv := lyubeznikVNat_eq_of_lyubeznikV_eq_coe (bwOrder k) hV
    have hm : (lyubeznikDescList (bwOrder k) (bwCellTwo k))[1]'(by
        rw [lyubeznikDescList_length, hc]; decide) ∈
        ({0, 1, 2} : Finset (Fin 6)).map (bwGenEquiv k).toEmbedding := by
      rw [← bwCellTwo_def]
      exact getElem_lyubeznikDescList_mem (bwOrder k) (bwCellTwo k) _
    obtain ⟨z, hz, hzg⟩ := Finset.mem_map.mp hm
    dsimp only [Equiv.coe_toEmbedding] at hzg
    have hgc := card_lyubeznikPrefix_of_le (bwOrder k) (bwCellTwo k) (by omega : 2 ≤ _)
    rw [lyubeznikPrefix_eq_filter_ge _ _ (by decide) (by omega)] at hgc
    change (@Finset.filter _ (fun y ↦ @LE.le _ (bwOrder k).toLE
      ((lyubeznikDescList (bwOrder k) (bwCellTwo k))[1]'(by
        rw [lyubeznikDescList_length, hc]; decide)) y)
      ((bwOrder k).toDecidableLE _) (bwCellTwo k)).card = 2 at hgc
    rw [← hzg, bwCellTwo_def, bw_filter_ge_map, Finset.card_map] at hgc
    have hz1 := bw_num.2.2.2.1 z hz hgc
    refine le_antisymm (lyubeznikMinGen_le_of_dvd_prefix _ _ hne ?_)
      (le_lyubeznikMinGen_of_lt_getElem (bwOrder k) hne (bwCellTwo_def k ▸ Finset.mem_map.mpr
        ⟨2, by decide, rfl⟩) (by simpa only [← hzg, hz1, hv] using
          (bwOrder_lt_iff k 2 1).mpr (by decide)))
    have hfilt : Finset.filter (fun y ↦ (lyubeznikDescList (bwOrder k) (bwCellTwo k))[2 - 1]'(by
        rw [lyubeznikDescList_length, hc]; decide) ≤ y) (bwCellTwo k) =
        ({0, 1} : Finset (Fin 6)).map (bwGenEquiv k).toEmbedding := by
      have hidx : (lyubeznikDescList (bwOrder k) (bwCellTwo k))[2 - 1]'(by
          rw [lyubeznikDescList_length, hc]; decide) = bwGenEquiv k 1 := hz1 ▸ hzg.symm
      simp_rw [hidx]; rw [bwCellTwo_def]
      convert bw_filter_ge_map k {0, 1, 2} 1
      rw [show ({0, 1, 2} : Finset (Fin 6)).filter (· ≤ 1) = {0, 1} by decide]
    rw [hv, lyubeznikPrefix_eq_filter_ge _ _ (by decide) (by omega), hfilt, bw_dvd_cellLcm_iff]
    exact bw_num.2.1
  let _ := (bwOrder k).toDecidableEq
  exact ⟨hV, fun _ ↦ hmin, (mem_lyubeznikMatching_iff_top (bwOrder k)).mpr ⟨hne, by
    rw [hmin, bwCellTwo_def]; exact Finset.mem_map.mpr ⟨2, by decide, rfl⟩, by rw [hmin]⟩⟩

/-- For `σ₃ = {m₂, m₃, m₄}` in Example `ex:BWmatching`: `v_L(σ₃) = -∞` (`⊥`) and `σ₃` is
critical. -/
theorem bwExample_sigma3 (k : Type*) [CommRing k] [Nontrivial k] :
    lyubeznikV (bwOrder k) (bwCellThree k) = ⊥ ∧
      IsCriticalCell (lyubeznikMatching (bwIdeal k) (bwOrder k)) (bwCellThree k) := by
  have hbot : lyubeznikV (bwOrder k) (bwCellThree k) = ⊥ := by
    rw [lyubeznikV_eq_bot_iff, Finset.eq_empty_iff_forall_notMem]; intro r hr
    rw [bwCellThree_def, bw_mem_lyuIdx_iff] at hr
    rcases hr with ⟨z, hz, -, m, hm, hd⟩; exact bw_num.2.2.2.2 z hz m hm hd
  exact ⟨hbot, (isCriticalCell_lyubeznikMatching_iff (bwOrder k) (bwCellThree k)).mpr hbot⟩

end BWExample

/-! ### 2. Triangle Edge Ideal (`i8` / `o9`, lines 338–352) -/

section TriangleIdeal

/-- Explicit generating set `{xy, yz, xz}` for the edge ideal of `cycleGraph 3`. -/
theorem edgeIdeal_cycleGraph_three_eq_span (k : Type*) [CommRing k] :
    (cycleGraph 3).edgeIdeal k =
      Ideal.span ({X 0 * X 1, X 1 * X 2, X 0 * X 2} : Set (MvPolynomial (Fin 3) k)) := by
  rw [edgeIdeal_cycleGraph_eq_span k (le_rfl : 3 ≤ 3)]; congr 1; ext p; simp only [Set.mem_range,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  have hm : ∀ i : Fin 3, monomial (cycleEdgeExp 3 i) (1 : k) =
      ![X 0 * X 1, X 1 * X 2, X 0 * X 2] i := fun i ↦ by
    fin_cases i <;> simp only [X, monomial_mul_monomial, mul_one, cycleEdgeExp_def] <;>
      exact congrArg (monomial · (1 : k)) (Finsupp.ext fun v ↦ by
        fin_cases v <;> simp [Finsupp.add_apply])
  refine ⟨fun ⟨i, hi⟩ ↦ by rw [← hi, hm]; fin_cases i <;> simp, fun h ↦ ?_⟩
  rcases h with rfl | rfl | rfl; exacts [⟨0, hm 0⟩, ⟨1, hm 1⟩, ⟨2, hm 2⟩]

private lemma c3_univ_eq (k : Type*) [CommRing k] [Nontrivial k] :
    (Finset.univ : TaylorCell ((cycleGraph 3).edgeIdeal k)) =
      (Finset.univ : Finset (Fin 3)).map (cycleGenEquiv k (le_rfl : 3 ≤ 3)).toEmbedding :=
  (Finset.eq_univ_of_forall fun m ↦ Finset.mem_map.mpr
    ⟨_, Finset.mem_univ _, (cycleGenEquiv k (le_rfl : 3 ≤ 3)).apply_symm_apply m⟩).symm

/-- For any total order on `𝒢(edgeIdeal k (cycleGraph 3))`, the Barile–Macchia matching consists
of the single edge `(Finset.univ, Finset.univ.erase ord_min)`. -/
theorem barileMacchiaMatching_cycleGraph_three (k : Type*) [CommRing k] [Nontrivial k]
    (ord : LinearOrder (minimalMonomialGenFinset ((cycleGraph 3).edgeIdeal k))) :
    let _ := ord.toDecidableEq
    let _ : Nonempty (minimalMonomialGenFinset ((cycleGraph 3).edgeIdeal k)) :=
      ⟨cycleGenEquiv k (le_rfl : 3 ≤ 3) 0⟩
    barileMacchiaMatching ((cycleGraph 3).edgeIdeal k) ord =
      {(Finset.univ, Finset.univ.erase (@Finset.min' _ ord Finset.univ Finset.univ_nonempty))} ∧
    barileMacchiaMatchingFinset ((cycleGraph 3).edgeIdeal k) ord =
      {(Finset.univ,
        Finset.univ.erase (@Finset.min' _ ord Finset.univ Finset.univ_nonempty))} := by
  let _ := ord.toDecidableEq; let I := (cycleGraph 3).edgeIdeal k
  let _ : Nonempty (minimalMonomialGenFinset I) := ⟨cycleGenEquiv k (le_rfl : 3 ≤ 3) 0⟩
  let m_min := @Finset.min' _ ord Finset.univ Finset.univ_nonempty
  have hcard3 : Fintype.card (minimalMonomialGenFinset I) = 3 := by
    simpa only [Fintype.card_coe] using card_minimalMonomialGenFinset_cycleGraph k (le_rfl : 3 ≤ 3)
  have huniv_br : cellBridges I Finset.univ = Finset.univ := by
    rw [c3_univ_eq k, cellBridges_map_cycleGenEquiv,
      show cycleBridges 3 Finset.univ = Finset.univ by ext i; rw [mem_cycleBridges_iff]; simp]
  have huniv_ne : (cellBridges I Finset.univ).Nonempty := by
    rw [huniv_br]; exact Finset.univ_nonempty
  have hsb : smallestBridge ord Finset.univ huniv_ne = m_min := by
    rw [smallestBridge_eq_iff, huniv_br]; exact ⟨Finset.mem_univ _,
      fun u _ ↦ @Finset.min'_le _ ord Finset.univ u (Finset.mem_univ u)⟩
  have heq_univ : ∀ σ : TaylorCell I, (cellBridges I σ).Nonempty → σ = Finset.univ := fun σ h ↦
    Finset.eq_univ_of_card σ ((le_antisymm ((Finset.card_le_univ σ).trans_eq hcard3)
      (three_le_card_of_cellBridges_nonempty (edgeIdeal_ne_top k _) h)).trans hcard3.symm)
  have hbm : barileMacchiaMatching I ord = {(Finset.univ, Finset.univ.erase m_min)} := by
    rw [barileMacchiaMatching_eq_bmStep2Edges]; ext ⟨σ, τ⟩
    rw [mem_bmStep2Edges_iff, Set.mem_singleton_iff]; refine ⟨fun ⟨hp, _⟩ ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨_, _, hne, heq⟩ := (mem_bmCandidateEdges_pair_iff_erase ord).mp hp
      obtain rfl := heq_univ σ hne; rw [hsb] at heq; exact Prod.ext rfl heq
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; refine ⟨(mem_bmCandidateEdges_pair_iff_erase ord).mpr
        ⟨trivial, trivial, huniv_ne, congrArg Finset.univ.erase hsb.symm⟩,
        fun σ' _ _ hne ↦ by obtain rfl := heq_univ σ' hne; rw [hsb]⟩
  exact ⟨hbm, by ext p; rw [Finset.mem_singleton, mem_barileMacchiaMatchingFinset_iff, hbm,
    Set.mem_singleton_iff]⟩

/-- Linear order on `𝒢(edgeIdeal k (cycleGraph 3))` induced by `p : Equiv.Perm (Fin 3)`. -/
@[instance_reducible] noncomputable def cycleThreePermOrder (k : Type*) [CommRing k]
    [Nontrivial k] (p : Equiv.Perm (Fin 3)) :
    LinearOrder (minimalMonomialGenFinset ((cycleGraph 3).edgeIdeal k)) :=
  @linearOrderOfEquiv _ _ inferInstance (p.trans (cycleGenEquiv k (le_rfl : 3 ≤ 3)))
/-- Definitional unfolding of `cycleThreePermOrder`. -/
lemma cycleThreePermOrder_def (k : Type*) [CommRing k] [Nontrivial k] (p : Equiv.Perm (Fin 3)) :
    cycleThreePermOrder k p = @linearOrderOfEquiv _ _ inferInstance
      (p.trans (cycleGenEquiv k (le_rfl : 3 ≤ 3))) := by rw [cycleThreePermOrder]

private lemma c3Perm_eq (k : Type*) [CommRing k] [Nontrivial k] (p : Equiv.Perm (Fin 3))
    (T : Finset (Fin 3)) (hT : Finset.univ.erase (p 0) = T) :
    let ord := cycleThreePermOrder k p; let _ := ord.toDecidableEq
    let e := cycleGenEquiv k (le_rfl : 3 ≤ 3)
    IsBridgeFriendlyOrder ((cycleGraph 3).edgeIdeal k) ord ∧
      barileMacchiaMatchingFinset ((cycleGraph 3).edgeIdeal k) ord =
        {((Finset.univ : Finset (Fin 3)).map e.toEmbedding, T.map e.toEmbedding)} := by
  let _ := (cycleThreePermOrder k p).toDecidableEq; let e := cycleGenEquiv k (le_rfl : 3 ≤ 3)
  let _ : Nonempty (minimalMonomialGenFinset ((cycleGraph 3).edgeIdeal k)) := ⟨e 0⟩
  have hmin : @Finset.min' _ (cycleThreePermOrder k p) Finset.univ Finset.univ_nonempty =
      e (p 0) := by
    let _ := cycleThreePermOrder k p; refine (Finset.min'_eq_iff _ _ _).mpr ⟨Finset.mem_univ _,
      fun u _ ↦ ?_⟩; obtain ⟨i, rfl⟩ := (p.trans e).surjective u; rw [cycleThreePermOrder_def]
    exact (@linearOrderOfEquiv_apply_le_iff _ _ (inferInstance : LinearOrder (Fin 3))
      (p.trans e) 0 i).mpr (Fin.zero_le i)
  have hbm := (barileMacchiaMatching_cycleGraph_three k (cycleThreePermOrder k p)).2
  have her : (Finset.univ : TaylorCell ((cycleGraph 3).edgeIdeal k)).erase (e (p 0)) =
      T.map e.toEmbedding := by
    rw [← hT]; ext m; obtain ⟨j, rfl⟩ := e.surjective m; simp [Finset.mem_erase, e.injective.eq_iff]
  rw [hmin, her, c3_univ_eq k] at hbm; exact ⟨isBridgeFriendlyOrder_cycleGraph_three k _, hbm⟩

/-- Verification of `o9` across all 6 total orders on `(xy, yz, xz)` of
`edgeIdeal k (cycleGraph 3)`. -/
theorem cycleThree_all_orders_o9 (k : Type*) [CommRing k] [Nontrivial k] :
    let I := (cycleGraph 3).edgeIdeal k; let e := cycleGenEquiv k (le_rfl : 3 ≤ 3)
    let u := (Finset.univ : Finset (Fin 3)).map e.toEmbedding; let o := cycleThreePermOrder k
    (IsBridgeFriendlyOrder I (o 1) ∧ let _ := (o 1).toDecidableEq
      barileMacchiaMatchingFinset I (o 1) = {(u, ({1, 2} : Finset (Fin 3)).map e.toEmbedding)}) ∧
    (IsBridgeFriendlyOrder I (o (Equiv.swap 1 2)) ∧ let _ := (o (Equiv.swap 1 2)).toDecidableEq
      barileMacchiaMatchingFinset I (o (Equiv.swap 1 2)) =
        {(u, ({1, 2} : Finset (Fin 3)).map e.toEmbedding)}) ∧
    (IsBridgeFriendlyOrder I (o (Equiv.swap 0 1)) ∧ let _ := (o (Equiv.swap 0 1)).toDecidableEq
      barileMacchiaMatchingFinset I (o (Equiv.swap 0 1)) =
        {(u, ({0, 2} : Finset (Fin 3)).map e.toEmbedding)}) ∧
    (IsBridgeFriendlyOrder I (o (Equiv.swap 0 1 * Equiv.swap 1 2)) ∧
      let _ := (o (Equiv.swap 0 1 * Equiv.swap 1 2)).toDecidableEq
      barileMacchiaMatchingFinset I (o (Equiv.swap 0 1 * Equiv.swap 1 2)) =
        {(u, ({0, 2} : Finset (Fin 3)).map e.toEmbedding)}) ∧
    (IsBridgeFriendlyOrder I (o (Equiv.swap 1 2 * Equiv.swap 0 1)) ∧
      let _ := (o (Equiv.swap 1 2 * Equiv.swap 0 1)).toDecidableEq
      barileMacchiaMatchingFinset I (o (Equiv.swap 1 2 * Equiv.swap 0 1)) =
        {(u, ({0, 1} : Finset (Fin 3)).map e.toEmbedding)}) ∧
    (IsBridgeFriendlyOrder I (o (Equiv.swap 0 2)) ∧ let _ := (o (Equiv.swap 0 2)).toDecidableEq
      barileMacchiaMatchingFinset I (o (Equiv.swap 0 2)) =
        {(u, ({0, 1} : Finset (Fin 3)).map e.toEmbedding)}) :=
  ⟨c3Perm_eq k 1 {1, 2} (by decide), c3Perm_eq k (Equiv.swap 1 2) {1, 2} (by decide),
   c3Perm_eq k (Equiv.swap 0 1) {0, 2} (by decide),
   c3Perm_eq k (Equiv.swap 0 1 * Equiv.swap 1 2) {0, 2} (by decide),
   c3Perm_eq k (Equiv.swap 1 2 * Equiv.swap 0 1) {0, 1} (by decide),
   c3Perm_eq k (Equiv.swap 0 2) {0, 1} (by decide)⟩

end TriangleIdeal

/-! ### 3. Running 4-Cycle Example (`ex:1` / `ex:package1`, outputs `o3`–`o17`) -/

section RunningFourCycle

/-- Explicit generating set `{yz, wz, wx, xy}` for `edgeIdeal k (cycleGraph 4)`
(`w=0, x=1, y=2, z=3`). -/
theorem edgeIdeal_cycleGraph_four_eq_span (k : Type*) [CommRing k] :
    (cycleGraph 4).edgeIdeal k = Ideal.span
      ({X 3 * X 2, X 0 * X 3, X 0 * X 1, X 1 * X 2} : Set (MvPolynomial (Fin 4) k)) := by
  rw [edgeIdeal_cycleGraph_eq_span k (Nat.le_succ 3)]; congr 1; ext p; simp only [Set.mem_range,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  have hm : ∀ i : Fin 4, monomial (cycleEdgeExp 4 i) (1 : k) =
      ![X 0 * X 1, X 1 * X 2, X 3 * X 2, X 0 * X 3] i := fun i ↦ by
    fin_cases i <;> simp only [X, monomial_mul_monomial, mul_one, cycleEdgeExp_def] <;>
      exact congrArg (monomial · (1 : k)) (Finsupp.ext fun v ↦ by
        fin_cases v <;> simp [Finsupp.add_apply])
  refine ⟨fun ⟨i, hi⟩ ↦ by rw [← hi, hm]; fin_cases i <;> simp, fun h ↦ ?_⟩
  rcases h with rfl | rfl | rfl | rfl; exacts [⟨2, hm 2⟩, ⟨3, hm 3⟩, ⟨0, hm 0⟩, ⟨1, hm 1⟩]
/-- `(cycleGraph 4).edgeIdeal k` is a monomial ideal over every commutative ring `k`. -/
theorem isMonomialIdeal_cycleGraph_four (k : Type*) [CommRing k] :
    IsMonomialIdeal ((cycleGraph 4).edgeIdeal k) := by
  rw [show (cycleGraph 4).edgeIdeal k = Ideal.span ((fun β : Fin 4 →₀ ℕ ↦ monomial β (1 : k)) ''
    Set.range (cycleEdgeExp 4)) by
    rw [← Set.range_comp]; exact edgeIdeal_cycleGraph_eq_span k (Nat.le_succ 3)]
  exact isMonomialIdeal_span_monomial_image _
/-- Linear order `2 < 1 < 0 < 3` on `Fin 4`, matching `S = (yz, xy, wx, wz)`. -/
@[instance_reducible] def runningC4FinOrder : LinearOrder (Fin 4) :=
  @linearOrderOfEquiv (Fin 4) (Fin 4) inferInstance (Equiv.swap (0 : Fin 4) 2)
/-- Definitional unfolding of `runningC4FinOrder`. -/
lemma runningC4FinOrder_def : runningC4FinOrder =
    @linearOrderOfEquiv (Fin 4) (Fin 4) inferInstance (Equiv.swap (0 : Fin 4) 2) := by
  rw [runningC4FinOrder]
/-- Running total order `yz < xy < wx < wz` on `𝒢(edgeIdeal k (cycleGraph 4))`. -/
@[instance_reducible] noncomputable def runningC4Order (k : Type*) [CommRing k] [Nontrivial k] :
    LinearOrder (minimalMonomialGenFinset ((cycleGraph 4).edgeIdeal k)) :=
  @linearOrderOfEquiv _ _ runningC4FinOrder (cycleGenEquiv k (Nat.le_succ 3))
/-- Definitional unfolding of `runningC4Order`. -/
lemma runningC4Order_def (k : Type*) [CommRing k] [Nontrivial k] : runningC4Order k =
    @linearOrderOfEquiv _ _ runningC4FinOrder (cycleGenEquiv k (Nat.le_succ 3)) := by
  rw [runningC4Order]
/-- Helper embedding of `Finset (Fin 4)` into `TaylorCell ((cycleGraph 4).edgeIdeal k)`. -/
noncomputable def c4Cell (k : Type*) [CommRing k] [Nontrivial k] (S : Finset (Fin 4)) :
    TaylorCell ((cycleGraph 4).edgeIdeal k) := S.map (cycleGenEquiv k (Nat.le_succ 3)).toEmbedding
/-- Definitional unfolding of `c4Cell`. -/
lemma c4Cell_def (k : Type*) [CommRing k] [Nontrivial k] (S : Finset (Fin 4)) :
    c4Cell k S = S.map (cycleGenEquiv k (Nat.le_succ 3)).toEmbedding := by rw [c4Cell]

private lemma c4Cell_inj (k : Type*) [CommRing k] [Nontrivial k] :
    Function.Injective (c4Cell k) := fun _ _ h ↦ by
  rw [c4Cell_def, c4Cell_def] at h; exact Finset.map_injective _ h
private lemma c4Cell_surj (k : Type*) [CommRing k] [Nontrivial k]
    (σ : TaylorCell ((cycleGraph 4).edgeIdeal k)) : ∃ S : Finset (Fin 4), σ = c4Cell k S :=
  ⟨σ.map (cycleGenEquiv k (Nat.le_succ 3)).symm.toEmbedding,
    by rw [c4Cell_def, Finset.map_map]; ext m; simp⟩
private lemma c4Cell_card (k : Type*) [CommRing k] [Nontrivial k] (S : Finset (Fin 4)) :
    (c4Cell k S).card = S.card := by rw [c4Cell_def, Finset.card_map]
private lemma c4Cell_erase (k : Type*) [CommRing k] [Nontrivial k]
    [DecidableEq (minimalMonomialGenFinset ((cycleGraph 4).edgeIdeal k))] (S : Finset (Fin 4))
    (b : Fin 4) : (c4Cell k S).erase (cycleGenEquiv k (Nat.le_succ 3) b) =
      c4Cell k (S.erase b) := by
  ext m; obtain ⟨j, rfl⟩ := (cycleGenEquiv k (Nat.le_succ 3)).surjective m
  simp [c4Cell_def, (cycleGenEquiv k (Nat.le_succ 3)).injective.eq_iff]
private lemma c4Cell_insert (k : Type*) [CommRing k] [Nontrivial k]
    [DecidableEq (minimalMonomialGenFinset ((cycleGraph 4).edgeIdeal k))] (S : Finset (Fin 4))
    (b : Fin 4) : insert (cycleGenEquiv k (Nat.le_succ 3) b) (c4Cell k S) =
      c4Cell k (insert b S) := by rw [c4Cell_def, c4Cell_def, Finset.map_insert]; rfl
private lemma runningC4_le_iff (k : Type*) [CommRing k] [Nontrivial k] (a b : Fin 4) :
    @LE.le _ (runningC4Order k).toLE (cycleGenEquiv k (Nat.le_succ 3) a)
      (cycleGenEquiv k (Nat.le_succ 3) b) ↔ Equiv.swap (0 : Fin 4) 2 a ≤ Equiv.swap 0 2 b := by
  rw [runningC4Order_def, @linearOrderOfEquiv_apply_le_iff _ _ runningC4FinOrder
    (cycleGenEquiv k (Nat.le_succ 3)), runningC4FinOrder_def, @linearOrderOfEquiv_le_iff (Fin 4)
    (Fin 4) Fin.instLinearOrder (Equiv.swap 0 2)]; simp only [Equiv.symm_swap]
private lemma runningC4_lt_iff (k : Type*) [CommRing k] [Nontrivial k] (a b : Fin 4) :
    @LT.lt _ (runningC4Order k).toLT (cycleGenEquiv k (Nat.le_succ 3) a)
      (cycleGenEquiv k (Nat.le_succ 3) b) ↔ Equiv.swap (0 : Fin 4) 2 a < Equiv.swap 0 2 b := by
  let _ := runningC4Order k; simp only [lt_iff_le_not_ge, runningC4_le_iff]
private def set4 (a b c d : Bool) : Finset (Fin 4) := (if a then {0} else ∅) ∪
  (if b then {1} else ∅) ∪ (if c then {2} else ∅) ∪ (if d then {3} else ∅)
private lemma forall_finset4 {P : Finset (Fin 4) → Prop}
    (h : ∀ a b c d : Bool, P (set4 a b c d)) (S : Finset (Fin 4)) : P S := by
  have hm : ∀ a b c d i, i ∈ set4 a b c d ↔ (match i with | 0 => a | 1 => b | 2 => c | 3 => d)
      = true := fun a b c d i ↦ by fin_cases i <;> cases a <;> cases b <;> cases c <;> cases d <;>
        decide
  exact (Finset.ext fun i ↦ by fin_cases i <;> simp [hm] :
    S = set4 (decide (0 ∈ S)) (decide (1 ∈ S)) (decide (2 ∈ S)) (decide (3 ∈ S))) ▸ h _ _ _ _
private def c4Bridges (S : Finset (Fin 4)) := S.filter fun i ↦ i - 1 ∈ S ∧ i + 1 ∈ S
private def c4Cov (S : Finset (Fin 4)) := Finset.univ.filter fun v : Fin 4 ↦ v ∈ S ∨ v - 1 ∈ S
private lemma c4Br_eq (S : Finset (Fin 4)) : cycleBridges 4 S = c4Bridges S := by
  ext i; simp [c4Bridges]
private lemma c4Cov_eq (S : Finset (Fin 4)) : cycleCover 4 S = c4Cov S := by
  ext v; simp [c4Cov, mem_cycleCover_iff]
private lemma c4_sb_eq (k : Type*) [CommRing k] [Nontrivial k] (S : Finset (Fin 4)) (b : Fin 4)
    (hb : b ∈ c4Bridges S) (hm : ∀ i ∈ c4Bridges S, Equiv.swap (0 : Fin 4) 2 b ≤ Equiv.swap 0 2 i)
    (hbr : (cellBridges ((cycleGraph 4).edgeIdeal k) (c4Cell k S)).Nonempty) :
    smallestBridge (runningC4Order k) (c4Cell k S) hbr = cycleGenEquiv k (Nat.le_succ 3) b := by
  rw [smallestBridge_eq_iff, c4Cell_def, cellBridges_map_cycleGenEquiv, c4Br_eq]
  refine ⟨Finset.mem_map.mpr ⟨b, hb, rfl⟩, fun u hu ↦ ?_⟩
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hu; exact (runningC4_le_iff k b j).mpr (hm j hj)
private lemma c4_br_ne (k : Type*) [CommRing k] [Nontrivial k] {S : Finset (Fin 4)}
    (b : Fin 4) (hb : b ∈ c4Bridges S) :
    (cellBridges ((cycleGraph 4).edgeIdeal k) (c4Cell k S)).Nonempty := by
  rw [c4Cell_def, cellBridges_map_cycleGenEquiv, c4Br_eq]
  exact ⟨_, Finset.mem_map.mpr ⟨b, hb, rfl⟩⟩
private abbrev c4CandRel (S T : Finset (Fin 4)) : Prop :=
  (S = {0, 1, 2, 3} ∧ T = {0, 1, 3}) ∨ (S = {0, 1, 3} ∧ T = {1, 3}) ∨
  (S = {0, 1, 2} ∧ T = {0, 2}) ∨ (S = {1, 2, 3} ∧ T = {1, 3}) ∨ (S = {0, 2, 3} ∧ T = {0, 2})
private def c4B (S : Finset (Fin 4)) : Fin 4 := if S = {0, 1, 2, 3} then 2
  else if S = {0, 1, 3} then 0 else if S = {0, 1, 2} then 1 else if S = {1, 2, 3} then 2 else 3
private lemma c4Cand_spec {S T : Finset (Fin 4)} (h : c4CandRel S T) : c4B S ∈ c4Bridges S ∧
    (∀ i ∈ c4Bridges S, Equiv.swap (0 : Fin 4) 2 (c4B S) ≤ Equiv.swap 0 2 i) ∧
    S.erase (c4B S) = T := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
private lemma c4_cand_fwd : ∀ S : Finset (Fin 4), ∀ b ∈ c4Bridges S, (∀ i ∈ c4Bridges S,
    Equiv.swap (0 : Fin 4) 2 b ≤ Equiv.swap 0 2 i) → c4CandRel S (S.erase b) :=
  forall_finset4 fun b0 b1 b2 b3 ↦ by cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide
private lemma mem_bmCand_runningC4_iff (k : Type*) [CommRing k] [Nontrivial k]
    (σ τ : TaylorCell ((cycleGraph 4).edgeIdeal k)) : (σ, τ) ∈ bmCandidateEdges (runningC4Order k)
      Set.univ ↔ ∃ S T : Finset (Fin 4), σ = c4Cell k S ∧ τ = c4Cell k T ∧ c4CandRel S T := by
  let _ := (runningC4Order k).toDecidableEq; rw [mem_bmCandidateEdges_pair_iff_erase]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, _, hbr, rfl⟩; obtain ⟨S, rfl⟩ := c4Cell_surj k σ
    have hm : smallestBridge (runningC4Order k) (c4Cell k S) hbr ∈
        (c4Bridges S).map (cycleGenEquiv k (Nat.le_succ 3)).toEmbedding := by
      rw [← c4Br_eq, ← cellBridges_map_cycleGenEquiv, ← c4Cell_def]
      exact smallestBridge_mem_cellBridges (runningC4Order k) hbr
    rw [Finset.mem_map] at hm; obtain ⟨b, hb, hbe⟩ := hm
    dsimp only [Equiv.coe_toEmbedding] at hbe
    have hle : ∀ i ∈ c4Bridges S, Equiv.swap (0 : Fin 4) 2 b ≤ Equiv.swap 0 2 i := fun i hi ↦ by
      rw [← runningC4_le_iff k, hbe]; exact smallestBridge_le_of_mem_cellBridges _ hbr (by
        rw [c4Cell_def, cellBridges_map_cycleGenEquiv, c4Br_eq]
        exact Finset.mem_map.mpr ⟨i, hi, rfl⟩)
    rw [← hbe, c4Cell_erase]; exact ⟨S, _, rfl, rfl, c4_cand_fwd S b hb hle⟩
  · rintro ⟨S, T, rfl, rfl, hST⟩; obtain ⟨hb, hm, her⟩ := c4Cand_spec hST
    have hbr := c4_br_ne k (c4B S) hb
    exact ⟨trivial, trivial, hbr, by rw [c4_sb_eq k S (c4B S) hb hm hbr, c4Cell_erase, her]⟩

/-- Outputs `o4` and `o5`: `bmTopDownPossibleEdgesFinset` has the 4 expected edges and
`smallestBridge?` returns the generators at positions `0, 1, 0, 3` in `S = (yz, xy, wx, wz)`. -/
theorem bmTopDownPossibleEdges_and_positions_runningC4 (k : Type*) [CommRing k] [Nontrivial k] :
    let I := (cycleGraph 4).edgeIdeal k; let ord := runningC4Order k
    let _ := ord.toDecidableEq; let e := cycleGenEquiv k (Nat.le_succ 3)
    let pos : minimalMonomialGenFinset I → Fin 4 := fun m ↦ Equiv.swap 0 2 (e.symm m)
    bmTopDownPossibleEdgesFinset I ord =
      { (c4Cell k {0, 1, 2, 3}, c4Cell k {0, 1, 3}), (c4Cell k {0, 1, 2}, c4Cell k {0, 2})
      , (c4Cell k {1, 2, 3}, c4Cell k {1, 3}), (c4Cell k {0, 2, 3}, c4Cell k {0, 2}) } ∧
    smallestBridge? ord (c4Cell k {0, 1, 2, 3}) = some (e 2) ∧
    smallestBridge? ord (c4Cell k {0, 1, 2}) = some (e 1) ∧
    smallestBridge? ord (c4Cell k {1, 2, 3}) = some (e 2) ∧
    smallestBridge? ord (c4Cell k {0, 2, 3}) = some (e 3) ∧
    (smallestBridge? ord (c4Cell k {0, 1, 2, 3})).map pos = some 0 ∧
    (smallestBridge? ord (c4Cell k {0, 1, 2})).map pos = some 1 ∧
    (smallestBridge? ord (c4Cell k {1, 2, 3})).map pos = some 0 ∧
    (smallestBridge? ord (c4Cell k {0, 2, 3})).map pos = some 3 := by
  let I := (cycleGraph 4).edgeIdeal k; let ord := runningC4Order k
  let _ := ord.toDecidableEq; let e := cycleGenEquiv k (Nat.le_succ 3)
  have hnt : ∀ {S : Finset (Fin 4)}, S ≠ {0, 1, 3} → S ≠ {1, 3} → S ≠ {0, 2} →
      ¬ ∃ σ', (σ', c4Cell k S) ∈ bmTopDownPossibleEdgesOn ord Set.univ := by
    rintro S h1 h2 h3 ⟨σ', h⟩; obtain ⟨_, T', _, hTeq, hST⟩ := (mem_bmCand_runningC4_iff k σ'
      _).mp ((mem_bmTopDownPossibleEdgesOn_iff ord Set.univ).mp h).2.1
    obtain rfl : T' = S := (c4Cell_inj k hTeq).symm
    rcases hST with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> tauto
  have hposs : bmTopDownPossibleEdgesFinset I ord =
      { (c4Cell k {0, 1, 2, 3}, c4Cell k {0, 1, 3}), (c4Cell k {0, 1, 2}, c4Cell k {0, 2})
      , (c4Cell k {1, 2, 3}, c4Cell k {1, 3}), (c4Cell k {0, 2, 3}, c4Cell k {0, 2}) } := by
    ext ⟨σ, τ⟩; rw [mem_bmTopDownPossibleEdgesFinset_iff, bmTopDownPossibleEdges_def,
      mem_bmTopDownPossibleEdgesOn_iff]; simp only [Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq]; refine ⟨fun ⟨_, hcand, hnot⟩ ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨S, T, rfl, rfl, hST⟩ := (mem_bmCand_runningC4_iff k σ τ).mp hcand
      rcases hST with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp
      · exact absurd ⟨c4Cell k {0, 1, 2, 3}, (mem_bmTopDownPossibleEdgesOn_iff ord Set.univ).mpr
          ⟨by rw [c4Cell_card]; decide, (mem_bmCand_runningC4_iff k _ _).mpr
            ⟨_, _, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩, hnt (by decide) (by decide) (by decide)⟩⟩ hnot
      all_goals simp
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> refine ⟨by
        rw [c4Cell_card]; decide, (mem_bmCand_runningC4_iff k _ _).mpr ⟨_, _, rfl, rfl, by tauto⟩,
        hnt (by decide) (by decide) (by decide)⟩
  have hsb : ∀ (S : Finset (Fin 4)) (b p : Fin 4), b ∈ c4Bridges S →
      (∀ i ∈ c4Bridges S, Equiv.swap (0 : Fin 4) 2 b ≤ Equiv.swap 0 2 i) →
      Equiv.swap (0 : Fin 4) 2 b = p → smallestBridge? ord (c4Cell k S) = some (e b) ∧
        (smallestBridge? ord (c4Cell k S)).map (fun m ↦ Equiv.swap 0 2 (e.symm m)) = some p := by
    intro S b p hb hm hp; have hbr := c4_br_ne k b hb
    have hs : smallestBridge? ord (c4Cell k S) = some (e b) := by
      rw [smallestBridge?_eq_some_of_nonempty ord hbr, c4_sb_eq k S b hb hm hbr]
    exact ⟨hs, by rw [hs, Option.map_some, Equiv.symm_apply_apply, hp]⟩
  have s1 := hsb {0, 1, 2, 3} 2 0 (by decide) (by decide) (by decide)
  have s2 := hsb {0, 1, 2} 1 1 (by decide) (by decide) (by decide)
  have s3 := hsb {1, 2, 3} 2 0 (by decide) (by decide) (by decide)
  have s4 := hsb {0, 2, 3} 3 3 (by decide) (by decide) (by decide)
  exact ⟨hposs, s1.1, s2.1, s3.1, s4.1, s1.2, s2.2, s3.2, s4.2⟩

/-- Output `o3` and Example `ex:1`: `barileMacchiaMatchingFinset` at `runningC4Order` has the
3 expected edges (dropping `({0, 2, 3}, {0, 2})` in Step 3). -/
theorem barileMacchiaMatchingFinset_runningC4 (k : Type*) [CommRing k] [Nontrivial k] :
    let _ := (runningC4Order k).toDecidableEq
    barileMacchiaMatchingFinset ((cycleGraph 4).edgeIdeal k) (runningC4Order k) =
      { (c4Cell k {0, 1, 2, 3}, c4Cell k {0, 1, 3}), (c4Cell k {0, 1, 2}, c4Cell k {0, 2})
      , (c4Cell k {1, 2, 3}, c4Cell k {1, 3}) } := by
  let _ := (runningC4Order k).toDecidableEq; let _ := (runningC4Order k).toPreorder
  have hsbe : ∀ {S : Finset (Fin 4)},
      (S = {0, 1, 2, 3} ∨ S = {0, 1, 3} ∨ S = {0, 1, 2} ∨ S = {1, 2, 3} ∨ S = {0, 2, 3}) →
      ∀ hbr, smallestBridge (runningC4Order k) (c4Cell k S) hbr =
        cycleGenEquiv k (Nat.le_succ 3) (c4B S) := fun hS hbr ↦ by
    rcases hS with rfl | rfl | rfl | rfl | rfl <;> exact c4_sb_eq k _ _ (by decide) (by decide) hbr
  ext ⟨σ, τ⟩; rw [mem_barileMacchiaMatchingFinset_iff, barileMacchiaMatching_eq_bmStep2Edges]
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [mem_bmStep2Edges_iff] at h; obtain ⟨hcand, hmin⟩ := h
    obtain ⟨S, T, rfl, rfl, hST⟩ := (mem_bmCand_runningC4_iff k σ τ).mp hcand
    have h1 := ((mem_bmCandidateEdges_pair_iff_erase (runningC4Order k)).mp hcand).2.2.1
    have hle : ∀ S₀, c4CandRel S₀ T → Equiv.swap (0 : Fin 4) 2 (c4B S) ≤
        Equiv.swap 0 2 (c4B S₀) := fun S₀ hST' ↦ by
      have hcq := (mem_bmCand_runningC4_iff k _ _).mpr ⟨_, _, rfl, rfl, hST'⟩
      have h2 := ((mem_bmCandidateEdges_pair_iff_erase _).mp hcq).2.2.1
      have hS₁ : S = {0,1,2,3} ∨ S = {0,1,3} ∨ S = {0,1,2} ∨ S = {1,2,3} ∨ S = {0,2,3} := by tauto
      have hS₂ : S₀ = {0,1,2,3} ∨ S₀ = {0,1,3} ∨ S₀ = {0,1,2} ∨ S₀ = {1,2,3} ∨ S₀ = {0,2,3} := by
        tauto
      have h' := hmin hcq h1 h2; rwa [hsbe hS₁ h1, hsbe hS₂ h2, runningC4_le_iff] at h'
    rcases hST with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [Or.inl ⟨rfl, rfl⟩, absurd (hle {1, 2, 3} (by decide)) (by decide),
      Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inr (Or.inr ⟨rfl, rfl⟩),
      absurd (hle {0, 1, 2} (by decide)) (by decide)]
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> refine (mem_bmStep2Edges_iff _).mpr
      ⟨(mem_bmCand_runningC4_iff k _ _).mpr ⟨_, _, rfl, rfl, by decide⟩, fun σ' hσ' h1 h2 ↦ ?_⟩ <;>
      (obtain ⟨S', T', rfl, hTeq, hST'⟩ := (mem_bmCand_runningC4_iff k σ' _).mp hσ'
       obtain rfl := (c4Cell_inj k hTeq).symm
       have hS₂ : S' = {0,1,2,3} ∨ S' = {0,1,3} ∨ S' = {0,1,2} ∨ S' = {1,2,3} ∨ S' = {0,2,3} := by
         tauto
       rw [hsbe (by decide) h1, hsbe hS₂ h2, runningC4_le_iff]
       rcases hST' with ⟨rfl, hE⟩ | ⟨rfl, hE⟩ | ⟨rfl, hE⟩ | ⟨rfl, hE⟩ | ⟨rfl, hE⟩ <;>
         revert hE <;> decide)

/-- Outputs `o6` and `o7`: `runningC4Order k` is not bridge-friendly, and
`(cycleGraph 4).edgeIdeal k` is not bridge-friendly with respect to any order. -/
theorem not_isBridgeFriendly_runningC4 (k : Type*) [CommRing k] [Nontrivial k] :
    ¬ IsBridgeFriendlyOrder ((cycleGraph 4).edgeIdeal k) (runningC4Order k) ∧
      ¬ IsBridgeFriendly ((cycleGraph 4).edgeIdeal k) := by
  let _ := (runningC4Order k).toDecidableEq
  refine ⟨fun hbf ↦ ?_, not_isBridgeFriendly_cycleGraph_four k⟩
  rw [isBridgeFriendlyOrder_iff_barileMacchiaMatching_eq_bmTopDownPossibleEdges
    (edgeIdeal_ne_top k (cycleGraph 4))] at hbf
  have hmem : (c4Cell k {0, 2, 3}, c4Cell k {0, 2}) ∈
      bmTopDownPossibleEdges ((cycleGraph 4).edgeIdeal k) (runningC4Order k) := by
    rw [← mem_bmTopDownPossibleEdgesFinset_iff,
      (bmTopDownPossibleEdges_and_positions_runningC4 k).1]; simp
  rw [← hbf, ← mem_barileMacchiaMatchingFinset_iff,
    barileMacchiaMatchingFinset_runningC4 k] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
  rcases hmem with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd (c4Cell_inj k h) (by decide)

private abbrev bmCrit4 (S : Finset (Fin 4)) : Prop := S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = {2} ∨
  S = {3} ∨ S = {0, 1} ∨ S = {1, 2} ∨ S = {2, 3} ∨ S = {0, 3} ∨ S = {0, 2, 3}
private abbrev lyuCrit4 (S : Finset (Fin 4)) : Prop := S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = {2} ∨
  S = {3} ∨ S = {0, 1} ∨ S = {0, 2} ∨ S = {1, 2} ∨ S = {2, 3} ∨ S = {0, 3} ∨
  S = {0, 1, 2} ∨ S = {0, 2, 3}
private lemma bm_c4_crit_props : ∀ S : Finset (Fin 4), ((S ≠ {0, 1, 2, 3} ∧ S ≠ {0, 1, 3} ∧
    S ≠ {0, 1, 2} ∧ S ≠ {0, 2} ∧ S ≠ {1, 2, 3} ∧ S ≠ {1, 3}) ↔ bmCrit4 S) ∧
    (((S.card = 0 ∧ bmCrit4 S) ↔ S ∈ ({∅} : Finset (Finset (Fin 4)))) ∧
     ((S.card = 1 ∧ bmCrit4 S) ↔ S ∈ ({{0}, {1}, {2}, {3}} : Finset (Finset (Fin 4)))) ∧
     ((S.card = 2 ∧ bmCrit4 S) ↔
       S ∈ ({{0, 1}, {1, 2}, {2, 3}, {0, 3}} : Finset (Finset (Fin 4)))) ∧
     ((S.card = 3 ∧ bmCrit4 S) ↔ S ∈ ({{0, 2, 3}} : Finset (Finset (Fin 4)))) ∧
     (4 ≤ S.card → ¬ bmCrit4 S)) ∧
    (bmCrit4 S → (c4Cov S).card = if S.card = 0 then 0 else S.card + 1) :=
  forall_finset4 fun b0 b1 b2 b3 ↦ by refine ⟨?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;>
    (cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide)
private lemma lyu_c4_crit_props : ∀ S : Finset (Fin 4),
    (¬ ((1 : Fin 4) ∈ S ∧ (3 : Fin 4) ∈ S) ↔ lyuCrit4 S) ∧
    (((S.card = 0 ∧ lyuCrit4 S) ↔ S ∈ ({∅} : Finset (Finset (Fin 4)))) ∧
     ((S.card = 1 ∧ lyuCrit4 S) ↔ S ∈ ({{0}, {1}, {2}, {3}} : Finset (Finset (Fin 4)))) ∧
     ((S.card = 2 ∧ lyuCrit4 S) ↔
       S ∈ ({{0, 1}, {0, 2}, {1, 2}, {2, 3}, {0, 3}} : Finset (Finset (Fin 4)))) ∧
     ((S.card = 3 ∧ lyuCrit4 S) ↔ S ∈ ({{0, 1, 2}, {0, 2, 3}} : Finset (Finset (Fin 4)))) ∧
     (4 ≤ S.card → ¬ lyuCrit4 S)) :=
  forall_finset4 fun b0 b1 b2 b3 ↦ by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide)
private lemma c4_cc_all {k : Type*} [CommRing k] [Nontrivial k]
    (A : Set (TaylorCell ((cycleGraph 4).edgeIdeal k) × TaylorCell ((cycleGraph 4).edgeIdeal k)))
    {P : Finset (Fin 4) → Prop} (hcrit : ∀ S, IsCriticalCell A (c4Cell k S) ↔ P S)
    (L2 L3 : Finset (Finset (Fin 4))) (r2 r3 : ℕ)
    (hP : ∀ S, ((S.card = 0 ∧ P S) ↔ S ∈ ({∅} : Finset (Finset (Fin 4)))) ∧
      ((S.card = 1 ∧ P S) ↔ S ∈ ({{0}, {1}, {2}, {3}} : Finset (Finset (Fin 4)))) ∧
      ((S.card = 2 ∧ P S) ↔ S ∈ L2) ∧ ((S.card = 3 ∧ P S) ↔ S ∈ L3) ∧ (4 ≤ S.card → ¬ P S))
    (hc2 : L2.card = r2) (hc3 : L3.card = r3) : let I := (cycleGraph 4).edgeIdeal k
    let e : Finset (Fin 4) ↪ TaylorCell I := ⟨c4Cell k, c4Cell_inj k⟩
    criticalCellsOfCard I A 0 = {∅} ∧
    criticalCellsOfCard I A 1 = ({{0}, {1}, {2}, {3}} : Finset (Finset (Fin 4))).map e ∧
    criticalCellsOfCard I A 2 = L2.map e ∧ criticalCellsOfCard I A 3 = L3.map e ∧
    (∀ i, 4 ≤ i → criticalCellsOfCard I A i = ∅) ∧ morseRank I A 0 = 1 ∧ morseRank I A 1 = 4 ∧
    morseRank I A 2 = r2 ∧ morseRank I A 3 = r3 ∧ (∀ i, 4 ≤ i → morseRank I A i = 0) := by
  have hL : ∀ i (L : Finset (Finset (Fin 4))), (∀ S, (S.card = i ∧ P S) ↔ S ∈ L) →
      criticalCellsOfCard ((cycleGraph 4).edgeIdeal k) A i = L.map ⟨c4Cell k, c4Cell_inj k⟩ ∧
      morseRank ((cycleGraph 4).edgeIdeal k) A i = L.card := fun i L hi ↦ by
    have hcc : criticalCellsOfCard ((cycleGraph 4).edgeIdeal k) A i =
        L.map ⟨c4Cell k, c4Cell_inj k⟩ := by
      ext σ; rw [mem_criticalCellsOfCard_iff, Finset.mem_map]; refine ⟨fun ⟨hc, hcr⟩ ↦ ?_, ?_⟩
      · obtain ⟨S, rfl⟩ := c4Cell_surj k σ; rw [c4Cell_card] at hc
        exact ⟨S, (hi S).mp ⟨hc, (hcrit S).mp hcr⟩, rfl⟩
      · rintro ⟨S, hS, rfl⟩; obtain ⟨hc, hP'⟩ := (hi S).mpr hS
        exact ⟨(c4Cell_card k S).trans hc, (hcrit S).mpr hP'⟩
    exact ⟨hcc, by rw [morseRank_def, hcc, Finset.card_map]⟩
  have hge4 : ∀ i, 4 ≤ i → criticalCellsOfCard ((cycleGraph 4).edgeIdeal k) A i = ∅ := fun i hi ↦
    Finset.eq_empty_iff_forall_notMem.mpr fun σ hσ ↦ by
      obtain ⟨hc, hcr⟩ := mem_criticalCellsOfCard_iff.mp hσ; obtain ⟨S, rfl⟩ := c4Cell_surj k σ
      rw [c4Cell_card] at hc; exact (hP S).2.2.2.2 (by omega) ((hcrit S).mp hcr)
  have s0 := hL 0 _ fun S ↦ (hP S).1; have s1 := hL 1 _ fun S ↦ (hP S).2.1
  have s2 := hL 2 L2 fun S ↦ (hP S).2.2.1; have s3 := hL 3 L3 fun S ↦ (hP S).2.2.2.1
  exact ⟨by simpa only [Finset.map_singleton, Function.Embedding.coeFn_mk, c4Cell_def,
    Finset.map_empty] using s0.1, s1.1, s2.1, s3.1, hge4, s0.2, s1.2, s2.2.trans hc2,
    s3.2.trans hc3, fun i hi ↦ by rw [morseRank_def, hge4 i hi, Finset.card_empty]⟩
private lemma c4_bm_cellLcm_ne {k : Type} [CommRing k] [Nontrivial k]
    (A : Set (TaylorCell ((cycleGraph 4).edgeIdeal k) × TaylorCell ((cycleGraph 4).edgeIdeal k)))
    (hcrit : ∀ S : Finset (Fin 4), IsCriticalCell A (c4Cell k S) ↔ bmCrit4 S) (n : ℕ)
    (σ : MorseBasisIdx ((cycleGraph 4).edgeIdeal k) A (n + 1))
    (τ : MorseBasisIdx ((cycleGraph 4).edgeIdeal k) A n) : cellLcm σ.1 ≠ cellLcm τ.1 := by
  intro heq; obtain ⟨S, hS⟩ := c4Cell_surj k σ.1; obtain ⟨T, hT⟩ := c4Cell_surj k τ.1
  have hSc : S.card = n + 1 := by rw [← c4Cell_card k S, ← hS, σ.2.1]
  have hTc : T.card = n := by rw [← c4Cell_card k T, ← hT, τ.2.1]
  rw [hS, hT, c4Cell_def, c4Cell_def, cellLcm_map_cycleGenEquiv_eq_iff, c4Cov_eq, c4Cov_eq] at heq
  have h1 := (bm_c4_crit_props S).2.2 ((hcrit S).mp (hS ▸ σ.2.2))
  have h2 := (bm_c4_crit_props T).2.2 ((hcrit T).mp (hT ▸ τ.2.2))
  have hce := congrArg Finset.card heq; split_ifs at h1 h2 <;> omega
private lemma isCriticalCell_bm_runningC4_iff (k : Type*) [CommRing k] [Nontrivial k]
    (S : Finset (Fin 4)) :
    IsCriticalCell (barileMacchiaMatching ((cycleGraph 4).edgeIdeal k) (runningC4Order k))
      (c4Cell k S) ↔ bmCrit4 S := by
  let _ := (runningC4Order k).toDecidableEq; rw [isCriticalCell_iff]
  simp_rw [← mem_barileMacchiaMatchingFinset_iff, barileMacchiaMatchingFinset_runningC4 k]
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
    (c4Cell_inj k).eq_iff, ne_eq]; rw [← (bm_c4_crit_props S).1]; tauto

/-- Outputs `o10` and `o11`: critical cells and Morse ranks `[1, 4, 4, 1, 0]` for
`barileMacchiaMatching ((cycleGraph 4).edgeIdeal k) (runningC4Order k)`. -/
theorem barileMacchia_runningC4_critical_and_ranks (k : Type*) [CommRing k] [Nontrivial k] :
    let I := (cycleGraph 4).edgeIdeal k; let A := barileMacchiaMatching I (runningC4Order k)
    let _ := (runningC4Order k).toDecidableEq
    criticalCellsOfCard I A 0 = {∅} ∧
    criticalCellsOfCard I A 1 = {c4Cell k {0}, c4Cell k {1}, c4Cell k {2}, c4Cell k {3}} ∧
    criticalCellsOfCard I A 2 =
      {c4Cell k {0, 1}, c4Cell k {1, 2}, c4Cell k {2, 3}, c4Cell k {0, 3}} ∧
    criticalCellsOfCard I A 3 = {c4Cell k {0, 2, 3}} ∧
    (∀ i, 4 ≤ i → criticalCellsOfCard I A i = ∅) ∧
    morseRank I A 0 = 1 ∧ morseRank I A 1 = 4 ∧ morseRank I A 2 = 4 ∧
      morseRank I A 3 = 1 ∧ (∀ i, 4 ≤ i → morseRank I A i = 0) := by
  let _ := (runningC4Order k).toDecidableEq
  simpa only [Finset.map_insert, Finset.map_singleton, Function.Embedding.coeFn_mk] using
    c4_cc_all _ (isCriticalCell_bm_runningC4_iff k) {{0, 1}, {1, 2}, {2, 3}, {0, 3}}
      {{0, 2, 3}} 4 1 (fun S ↦ (bm_c4_crit_props S).2.1) (by decide) (by decide)

/-- Output `o11`: distinct `cellLcm` on adjacent critical cells and minimality of the
Barile–Macchia graded resolution for `runningC4Order` over any field `k : Type`. -/
theorem barileMacchia_runningC4_isMinimal (k : Type) [Field k] :
    (∀ (n : ℕ) (σ : MorseBasisIdx ((cycleGraph 4).edgeIdeal k)
        (barileMacchiaMatching ((cycleGraph 4).edgeIdeal k) (runningC4Order k)) (n + 1))
      (τ : MorseBasisIdx ((cycleGraph 4).edgeIdeal k)
        (barileMacchiaMatching ((cycleGraph 4).edgeIdeal k) (runningC4Order k)) n),
      cellLcm σ.1 ≠ cellLcm τ.1) ∧
    (barileMacchiaGradedResolution (isMonomialIdeal_cycleGraph_four k)
      (runningC4Order k)).IsMinimal := by
  have hne := c4_bm_cellLcm_ne _ (isCriticalCell_bm_runningC4_iff k)
  rw [barileMacchiaGradedResolution_def]
  exact ⟨hne, morseGradedResolution_isMinimal_of_cellLcm_ne (isMonomialIdeal_cycleGraph_four k)
    (runningC4Order k) (isHomogeneousAcyclicMatching_barileMacchiaMatching _ _) hne⟩

/-- Output `o12`: total Betti numbers `[1, 4, 4, 1, 0]` of `(cycleGraph 4).edgeIdeal k` over any
field `k : Type u`. -/
theorem totalBetti_cycleGraph_four (k : Type u) [Field k] :
    let M := TauCeti.mvPolyQuotientModule ((cycleGraph 4).edgeIdeal k)
    TauCeti.mvPolyTotalBetti M 0 = 1 ∧ TauCeti.mvPolyTotalBetti M 1 = 4 ∧
      TauCeti.mvPolyTotalBetti M 2 = 4 ∧ TauCeti.mvPolyTotalBetti M 3 = 1 ∧
      ∀ i, 4 ≤ i → TauCeti.mvPolyTotalBetti M i = 0 := by
  let eU : Fin 4 ≃ ULift.{u} (Fin 4) := Equiv.ulift.{u}.symm
  have hmono := isMonomialIdeal_c4RenameIdeal k eU
  let ord : LinearOrder (minimalMonomialGenFinset (c4RenameIdeal k eU)) :=
    @linearOrderOfEquiv _ _ inferInstance (c4MapGenEquiv k eU)
  have hmin := trimmedLyubeznikGradedResolution_cycleGraph_four_isMinimal_ulift k ord ord
  rw [trimmedLyubeznikGradedResolution_def] at hmin
  have hbetti : ∀ i : ℕ,
      TauCeti.mvPolyTotalBetti (TauCeti.mvPolyQuotientModule (c4RenameIdeal k eU)) i =
        morseRank (c4RenameIdeal k eU) (trimmedLyubeznikMatching _ ord ord) i := fun i ↦
    mvPolyTotalBetti_quotient_eq_morseRank_sameUniv hmono ord
      (isHomogeneousAcyclicMatching_trimmedLyubeznikMatching (c4RenameIdeal k eU) ord ord) hmin i
  simp_rw [← TauCeti.mvPolyTotalBetti_quotient_renameEquiv eU ((cycleGraph 4).edgeIdeal k),
    ← c4RenameIdeal_def k eU, hbetti]
  exact morseRank_trimmedLyubeznik_c4Map k eU ord ord

private lemma c4_transport_runningC4 (k : Type*) [CommRing k] [Nontrivial k] :
    (∀ S : Finset (Fin 4),
      IsCriticalCell (lyubeznikMatching ((cycleGraph 4).edgeIdeal k) (runningC4Order k))
        (c4Cell k S) ↔ ¬ ((1 : Fin 4) ∈ S ∧ (3 : Fin 4) ∈ S)) ∧
    trimmedLyubeznikSubmatching ((cycleGraph 4).edgeIdeal k) (runningC4Order k)
      (runningC4Order k) = {(c4Cell k {0, 1, 2}, c4Cell k {0, 2})} := by
  have aux : ∀ {J : Ideal (MvPolynomial (Fin 4) k)} (hIJ : c4RenameIdeal k (Equiv.refl _) = J)
      (g : Fin 4 ≃ minimalMonomialGenFinset J)
      (hg : ∀ i, (g i : MvPolynomial (Fin 4) k) = monomial (cycleEdgeExp 4 i) (1 : k))
      (ord : LinearOrder (minimalMonomialGenFinset J)) (hord : ∀ a b,
        @LE.le _ ord.toLE (g a) (g b) ↔ Equiv.swap (0 : Fin 4) 2 a ≤ Equiv.swap 0 2 b),
      (∀ S : Finset (Fin 4), IsCriticalCell (lyubeznikMatching J ord) (S.map g.toEmbedding) ↔
        ¬ ((1 : Fin 4) ∈ S ∧ (3 : Fin 4) ∈ S)) ∧ trimmedLyubeznikSubmatching J ord ord =
        {(({0, 1, 2} : Finset (Fin 4)).map g.toEmbedding,
          ({0, 2} : Finset (Fin 4)).map g.toEmbedding)} := by
    rintro J rfl g hg ord hord
    have hg_eq : g = c4MapGenEquiv k (Equiv.refl (Fin 4)) := Equiv.ext fun i ↦ Subtype.ext <| by
      rw [hg, c4MapGenEquiv_def, coe_minimalMonomialGenEquivOfAntichain]
      exact congrArg (monomial · (1 : k)) (Finsupp.ext fun v ↦ by
        change cycleEdgeExp 4 i v = c4EdgeExp (Equiv.refl (Fin 4)) i ((Equiv.refl _) v)
        rw [c4EdgeExp_apply_coe, cycleEdgeExp_apply (by decide : 2 ≤ 4)])
    subst hg_eq; let o0 := @linearOrderOfEquiv _ _ ord (c4MapGenEquiv k (Equiv.refl _)).symm
    have hm0 : @Finset.min' (Fin 4) o0 Finset.univ Finset.univ_nonempty = 2 :=
      (@Finset.min'_eq_iff _ o0 _ _ 2).mpr ⟨Finset.mem_univ _, fun j _ ↦ by
        change @LE.le _ o0.toLE 2 j; rw [@linearOrderOfEquiv_le_iff _ _ ord
          (c4MapGenEquiv k (Equiv.refl _)).symm, Equiv.symm_symm, hord 2 j,
          show Equiv.swap (0 : Fin 4) 2 2 = 0 by decide]; exact Fin.zero_le _⟩
    have hnotlt : ¬ @LT.lt _ o0.toLT ((2 : Fin 4) + 1) (2 + 3) := by
      change ¬ @LT.lt _ o0.toLT 3 1; rw [@linearOrderOfEquiv_lt_iff _ _ ord
        (c4MapGenEquiv k (Equiv.refl _)).symm, Equiv.symm_symm, @lt_iff_not_ge _ ord,
        hord 1 3]; decide
    refine ⟨fun S ↦ ?_, ?_⟩
    · have hC := isCriticalCell_lyubeznik_c4Map_iff k (Equiv.refl (Fin 4)) ord S
      dsimp only at hC; rw [c4MapCell_def] at hC; rw [hC, hm0]
      exact not_congr (by rw [show (2 : Fin 4) + 1 = 3 by decide,
        show (2 : Fin 4) + 3 = 1 by decide, and_comm])
    · have hT := trimmedLyubeznikSubmatching_c4Map_eq k (Equiv.refl (Fin 4)) ord ord
      dsimp only at hT; rw [hT, hm0, ite_eq_right_iff.mpr fun h ↦ absurd h hnotlt, c4MapCell_def,
        c4MapCell_def, show ({2, 2 + 2, 2 + 3} : Finset (Fin 4)) = {0, 1, 2} by decide,
        show ({2, 2 + 2} : Finset (Fin 4)) = {0, 2} by decide]
  simpa only [c4Cell_def] using aux (by rw [c4RenameIdeal_def]; simp)
    (cycleGenEquiv k (Nat.le_succ 3)) (coe_cycleGenEquiv k (Nat.le_succ 3))
    (runningC4Order k) (runningC4_le_iff k)
private lemma lyu_mem_e2 (k : Type*) [CommRing k] [Nontrivial k] (S : Finset (Fin 4))
    (h1 : (1 : Fin 4) ∈ S) (h3 : (3 : Fin 4) ∈ S) (h2not : (2 : Fin 4) ∉ S) :
    (c4Cell k (insert 2 S), c4Cell k S) ∈
      lyubeznikMatching ((cycleGraph 4).edgeIdeal k) (runningC4Order k) := by
  let ord := runningC4Order k; let _ := ord; let _ := ord.toDecidableEq
  let e := cycleGenEquiv k (Nat.le_succ 3)
  have he2 : ∀ m, e 2 ≤ m := fun m ↦ let ⟨j, hj⟩ := e.surjective m
    hj ▸ (runningC4_le_iff k 2 j).mpr (Fin.zero_le _)
  have hdvd : (e 2 : MvPolynomial (Fin 4) k) ∣ cellLcm (c4Cell k S) := by
    rw [coe_dvd_cellLcm_iff, genExp_cycleGenEquiv, c4Cell_def]; intro v
    rw [cycleEdgeExp_apply (by decide : 2 ≤ 4), cellLcmExp_map_cycleGenEquiv_apply]
    split_ifs with hv hc; exacts [le_rfl, False.elim (hc (mem_cycleCover_iff.mpr (hv.elim
      (fun h ↦ h ▸ Or.inr (by simpa using h1)) fun h ↦ h ▸ Or.inl h3))), Nat.zero_le _, le_rfl]
  have hSne : (c4Cell k S).Nonempty := ⟨e 1, c4Cell_def k S ▸ Finset.mem_map.mpr ⟨1, h1, rfl⟩⟩
  have hfilt : (c4Cell k S).filter ((c4Cell k S).min' hSne ≤ ·) = c4Cell k S :=
    Finset.filter_true_of_mem fun u hu ↦ (c4Cell k S).min'_le u hu
  have hnot2 : e 2 ∉ c4Cell k S := fun h ↦ h2not (by
    rw [c4Cell_def, Finset.mem_map] at h; rcases h with ⟨j, hj, hje⟩; exact e.injective hje ▸ hj)
  have hV : lyubeznikV ord (c4Cell k S) = ((c4Cell k S).card : WithBot ℕ) :=
    (lyubeznikV_eq_coe_iff ord _).mpr ⟨(mem_lyubeznikIndexSet_iff_exists_mem ord _).mpr
      ⟨_, (c4Cell k S).min'_mem hSne, by rw [hfilt], e 2, lt_of_le_of_ne (he2 _)
        fun h ↦ hnot2 (h ▸ (c4Cell k S).min'_mem hSne), by rw [hfilt]; exact hdvd⟩,
      fun r hr ↦ ((mem_lyubeznikIndexSet_iff ord _).mp hr).1.2⟩
  have hne : lyubeznikV ord (c4Cell k S) ≠ ⊥ := by rw [hV]; simp
  have hm_eq : lyubeznikMinGen ord (c4Cell k S) hne = e 2 := le_antisymm
    (lyubeznikMinGen_le_of_dvd_prefix ord _ hne (by
      rw [lyubeznikVNat_eq_of_lyubeznikV_eq_coe ord hV, lyubeznikPrefix_card]; exact hdvd))
    (he2 _)
  rw [← c4Cell_insert (k := k)]
  exact (mem_lyubeznikMatching_iff_bot ord).mpr ⟨hne, by rw [hm_eq]; exact hnot2, by rw [hm_eq]⟩

/-- Outputs `o13`, `o14`, and `o15` (ranks `[1, 4, 5, 2, 0]`): exact `lyubeznikMatchingFinset`,
critical cells, and Morse ranks for `runningC4Order`. -/
theorem lyubeznikMatchingFinset_and_ranks_runningC4 (k : Type*) [CommRing k] [Nontrivial k] :
    let I := (cycleGraph 4).edgeIdeal k; let ord := runningC4Order k
    let A := lyubeznikMatching I ord; let _ := ord.toDecidableEq
    lyubeznikMatchingFinset I ord =
      { (c4Cell k {0, 1, 2, 3}, c4Cell k {0, 1, 3}), (c4Cell k {1, 2, 3}, c4Cell k {1, 3}) } ∧
    criticalCellsOfCard I A 0 = {∅} ∧
    criticalCellsOfCard I A 1 = {c4Cell k {0}, c4Cell k {1}, c4Cell k {2}, c4Cell k {3}} ∧
    criticalCellsOfCard I A 2 =
      {c4Cell k {0, 1}, c4Cell k {0, 2}, c4Cell k {1, 2}, c4Cell k {2, 3}, c4Cell k {0, 3}} ∧
    criticalCellsOfCard I A 3 = {c4Cell k {0, 1, 2}, c4Cell k {0, 2, 3}} ∧
    (∀ i, 4 ≤ i → criticalCellsOfCard I A i = ∅) ∧
    morseRank I A 0 = 1 ∧ morseRank I A 1 = 4 ∧ morseRank I A 2 = 5 ∧
      morseRank I A 3 = 2 ∧ (∀ i, 4 ≤ i → morseRank I A i = 0) := by
  let _ := (runningC4Order k).toDecidableEq
  have hp1 : (c4Cell k {0, 1, 2, 3}, c4Cell k {0, 1, 3}) ∈
      lyubeznikMatching ((cycleGraph 4).edgeIdeal k) (runningC4Order k) :=
    (show ({0, 1, 2, 3} : Finset (Fin 4)) = insert 2 {0, 1, 3} by decide) ▸
      lyu_mem_e2 k {0, 1, 3} (by decide) (by decide) (by decide)
  have hp2 : (c4Cell k {1, 2, 3}, c4Cell k {1, 3}) ∈
      lyubeznikMatching ((cycleGraph 4).edgeIdeal k) (runningC4Order k) :=
    (show ({1, 2, 3} : Finset (Fin 4)) = insert 2 {1, 3} by decide) ▸
      lyu_mem_e2 k {1, 3} (by decide) (by decide) (by decide)
  have hbad : ∀ S : Finset (Fin 4), (1 : Fin 4) ∈ S ∧ (3 : Fin 4) ∈ S →
      S = {0, 1, 2, 3} ∨ S = {0, 1, 3} ∨ S = {1, 2, 3} ∨ S = {1, 3} :=
    forall_finset4 fun b0 b1 b2 b3 ↦ by cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide
  have hTM := isTaylorMatching_lyubeznikMatching (runningC4Order k)
  have hm : lyubeznikMatchingFinset ((cycleGraph 4).edgeIdeal k) (runningC4Order k) =
      { (c4Cell k {0, 1, 2, 3}, c4Cell k {0, 1, 3}), (c4Cell k {1, 2, 3}, c4Cell k {1, 3}) } := by
    ext ⟨σ, τ⟩; simp only [mem_lyubeznikMatchingFinset_iff, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]; refine ⟨fun hst ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨S, rfl⟩ := c4Cell_surj k σ; obtain ⟨T, rfl⟩ := c4Cell_surj k τ
      have hSnc : ¬ IsCriticalCell (lyubeznikMatching _ (runningC4Order k)) (c4Cell k S) :=
        fun hc ↦ (hc _ hst).1 rfl
      rw [(c4_transport_runningC4 k).1 S] at hSnc; push Not at hSnc
      rcases hbad S hSnc with rfl | rfl | rfl | rfl
      exacts [Or.inl ⟨rfl, hTM.snd_eq_of_mem hst hp1⟩,
        absurd hst (hTM.not_mem_of_mem_right hp1 _),
        Or.inr ⟨rfl, hTM.snd_eq_of_mem hst hp2⟩, absurd hst (hTM.not_mem_of_mem_right hp2 _)]
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [hp1, hp2]
  refine ⟨hm, ?_⟩
  simpa only [Finset.map_insert, Finset.map_singleton, Function.Embedding.coeFn_mk] using
    c4_cc_all _ (fun S ↦ ((c4_transport_runningC4 k).1 S).trans (lyu_c4_crit_props S).1)
      {{0, 1}, {0, 2}, {1, 2}, {2, 3}, {0, 3}} {{0, 1, 2}, {0, 2, 3}} 5 2
      (fun S ↦ (lyu_c4_crit_props S).2) (by decide) (by decide)

/-- Output `o13` / line 395: `{0, 1, 2}` and `{0, 2}` are critical cells of `lyubeznikMatching`
with `{0, 2} ⊆ {0, 1, 2}`, equal `cellLcm`, and gradient coefficient `-1`. -/
theorem lyubeznik_runningC4_gradCoeff (k : Type) [CommRing k] [Nontrivial k] :
    let I := (cycleGraph 4).edgeIdeal k; let ord := runningC4Order k
    let A := lyubeznikMatching I ord
    let hA := isHomogeneousAcyclicMatching_lyubeznikMatching ord
    IsCriticalCell A (c4Cell k {0, 1, 2}) ∧ IsCriticalCell A (c4Cell k {0, 2}) ∧
      c4Cell k {0, 2} ⊆ c4Cell k {0, 1, 2} ∧
      cellLcm (c4Cell k {0, 1, 2}) = cellLcm (c4Cell k {0, 2}) ∧
      morseGradCoeff ord hA.2.1 (c4Cell k {0, 1, 2}) (c4Cell k {0, 2}) = -1 := by
  let I := (cycleGraph 4).edgeIdeal k; let ord := runningC4Order k
  let A := lyubeznikMatching I ord; let hA := isHomogeneousAcyclicMatching_lyubeznikMatching ord
  let _ := ord.toDecidableEq; let e := cycleGenEquiv k (Nat.le_succ 3)
  have hc1 : IsCriticalCell A (c4Cell k {0, 1, 2}) :=
    ((c4_transport_runningC4 k).1 _).mpr (by decide)
  have hc2 : IsCriticalCell A (c4Cell k {0, 2}) :=
    ((c4_transport_runningC4 k).1 _).mpr (by decide)
  have hsub : c4Cell k {0, 2} ⊆ c4Cell k {0, 1, 2} := by
    rw [c4Cell_def, c4Cell_def]; exact Finset.map_subset_map.mpr (by decide)
  have hlcm : cellLcm (c4Cell k {0, 1, 2}) = cellLcm (c4Cell k {0, 2}) := by
    rw [c4Cell_def, c4Cell_def, cellLcm_map_cycleGenEquiv_eq_iff, c4Cov_eq, c4Cov_eq]; decide
  refine ⟨hc1, hc2, hsub, hlcm, ?_⟩
  rw [morseGradCoeff_def, show (c4Cell k {0, 1, 2}).card - 1 = 2 by rw [c4Cell_card]; decide]
  rw [Finset.sum_eq_single (c4Cell k {0, 2})]
  · rw [morseWalkSum_of_isCriticalCell ord hA.1 hA.2.1 hc2 hc2 rfl,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one]
    have hins : insert (e 1) (c4Cell k {0, 2}) = c4Cell k {0, 1, 2} := by
      rw [c4Cell_insert]; congr 1; decide
    have hnot : e 1 ∉ c4Cell k {0, 2} := fun h ↦ by
      rw [c4Cell_def, Finset.mem_map] at h; rcases h with ⟨j, hj, hje⟩
      exact absurd ((e.injective hje).symm ▸ hj) (by decide)
    rw [← hins, cellIncidence_insert_of_notMem ord hnot]
    have hfilt : @Finset.filter _ (fun x ↦ @LT.lt _ ord.toLT (e 1) x)
        (ord.toDecidableLT (e 1)) (c4Cell k {0, 2}) = {e 0} := by
      ext m; simp only [Finset.mem_filter, Finset.mem_singleton, c4Cell_def, Finset.mem_map,
        Equiv.coe_toEmbedding]
      refine ⟨?_, fun hm ↦ hm ▸ ⟨⟨0, by decide, rfl⟩, (runningC4_lt_iff k 1 0).mpr (by decide)⟩⟩
      rintro ⟨⟨j, hj, hjm⟩, hlt⟩; subst hjm; rw [runningC4_lt_iff] at hlt
      have : j = 0 := by revert j hj hlt; decide
      rw [this]
    rw [hfilt, Finset.card_singleton]; norm_num
  · intro σ' hσ' hne; rw [Finset.mem_powersetCard] at hσ'
    rw [morseWalkSum_of_isCriticalCell ord hA.1 hA.2.1 (isCriticalCell_lyubeznikMatching_mono hc1
      hσ'.1) hc2 (hσ'.2.trans (by rw [c4Cell_card]; decide)), ite_eq_right_iff.mpr fun h ↦
      absurd h hne, mul_zero]
  · exact fun h ↦ absurd (Finset.mem_powersetCard.mpr ⟨hsub, by rw [c4Cell_card]; decide⟩) h

/-- Line 395: over any field `k : Type`, the Lyubeznik graded resolution at `runningC4Order k` is
not minimal, with strict Betti drops `β_2 < 5` and `β_3 < 2`. -/
theorem lyubeznik_runningC4_not_isMinimal (k : Type) [Field k] :
    let I := (cycleGraph 4).edgeIdeal k; let ord := runningC4Order k
    let A := lyubeznikMatching I ord
    ¬ (lyubeznikGradedResolution (isMonomialIdeal_cycleGraph_four k) ord).IsMinimal ∧
      TauCeti.mvPolyTotalBetti (TauCeti.mvPolyQuotientModule I) 2 < morseRank I A 2 ∧
      TauCeti.mvPolyTotalBetti (TauCeti.mvPolyQuotientModule I) 3 < morseRank I A 3 := by
  classical
  let I := (cycleGraph 4).edgeIdeal k; let ord := runningC4Order k
  let A := lyubeznikMatching I ord; let hA := isHomogeneousAcyclicMatching_lyubeznikMatching ord
  obtain ⟨hc1, hc2, _, hlcm, hgrad⟩ := lyubeznik_runningC4_gradCoeff k
  let σ : MorseBasisIdx I A 3 := ⟨c4Cell k {0, 1, 2}, by rw [c4Cell_card]; decide, hc1⟩
  let τ : MorseBasisIdx I A 2 := ⟨c4Cell k {0, 2}, by rw [c4Cell_card]; decide, hc2⟩
  have hnz : (morseGradCoeff ord hA.2.1 σ.1 τ.1 : k) ≠ 0 := by
    rw [show σ.1 = c4Cell k {0, 1, 2} from rfl, show τ.1 = c4Cell k {0, 2} from rfl, hgrad]; simp
  refine ⟨fun hmin ↦ ?_, mvPolyTotalBetti_quotient_lt_morseRank
    (isMonomialIdeal_cycleGraph_four k) ord hA σ τ hlcm hnz⟩
  rw [lyubeznikGradedResolution_def, morseGradedResolution_isMinimal_iff] at hmin
  have h0 := hmin 2 σ τ
  rw [constantCoeff_morseDiff_basisGen, ite_eq_left_iff.mpr fun h ↦ absurd hlcm h] at h0
  exact hnz h0

private lemma isCriticalCell_trimmed_runningC4_iff (k : Type*) [CommRing k] [Nontrivial k]
    (S : Finset (Fin 4)) :
    IsCriticalCell (trimmedLyubeznikMatching ((cycleGraph 4).edgeIdeal k) (runningC4Order k)
      (runningC4Order k)) (c4Cell k S) ↔ bmCrit4 S := by
  rw [isCriticalCell_trimmedLyubeznikMatching_iff, (c4_transport_runningC4 k).1 S,
    isCriticalCell_iff, (c4_transport_runningC4 k).2]
  simp only [Set.mem_singleton_iff, forall_eq, (c4Cell_inj k).eq_iff, ne_eq]
  revert S; exact forall_finset4 fun b0 b1 b2 b3 ↦ by
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

/-- Outputs `o15` (line 463), `o16`, and `o17`: exact `trimmedLyubeznikSubmatching`, critical
cells, and Morse ranks `[1, 4, 4, 1, 0]` for `(runningC4Order k, runningC4Order k)`. -/
theorem trimmedLyubeznikSubmatching_and_ranks_runningC4 (k : Type*) [CommRing k] [Nontrivial k] :
    let I := (cycleGraph 4).edgeIdeal k; let ord := runningC4Order k
    let _ := ord.toDecidableEq; let A := trimmedLyubeznikMatching I ord ord
    trimmedLyubeznikSubmatching I ord ord = {(c4Cell k {0, 1, 2}, c4Cell k {0, 2})} ∧
    criticalCellsOfCard I A 0 = {∅} ∧
    criticalCellsOfCard I A 1 = {c4Cell k {0}, c4Cell k {1}, c4Cell k {2}, c4Cell k {3}} ∧
    criticalCellsOfCard I A 2 =
      {c4Cell k {0, 1}, c4Cell k {1, 2}, c4Cell k {2, 3}, c4Cell k {0, 3}} ∧
    criticalCellsOfCard I A 3 = {c4Cell k {0, 2, 3}} ∧
    (∀ i, 4 ≤ i → criticalCellsOfCard I A i = ∅) ∧
    morseRank I A 0 = 1 ∧ morseRank I A 1 = 4 ∧ morseRank I A 2 = 4 ∧
      morseRank I A 3 = 1 ∧ (∀ i, 4 ≤ i → morseRank I A i = 0) := by
  let _ := (runningC4Order k).toDecidableEq
  refine ⟨(c4_transport_runningC4 k).2, ?_⟩
  simpa only [Finset.map_insert, Finset.map_singleton, Function.Embedding.coeFn_mk] using
    c4_cc_all _ (isCriticalCell_trimmed_runningC4_iff k) {{0, 1}, {1, 2}, {2, 3}, {0, 3}}
      {{0, 2, 3}} 4 1 (fun S ↦ (bm_c4_crit_props S).2.1) (by decide) (by decide)

/-- Output `o17`: distinct `cellLcm` on adjacent critical cells and minimality of the trimmed
Lyubeznik graded resolution for `(runningC4Order k, runningC4Order k)` over any field
`k : Type`. -/
theorem trimmedLyubeznik_runningC4_isMinimal (k : Type) [Field k] :
    (∀ (n : ℕ) (σ : MorseBasisIdx ((cycleGraph 4).edgeIdeal k)
        (trimmedLyubeznikMatching ((cycleGraph 4).edgeIdeal k)
          (runningC4Order k) (runningC4Order k)) (n + 1))
      (τ : MorseBasisIdx ((cycleGraph 4).edgeIdeal k)
        (trimmedLyubeznikMatching ((cycleGraph 4).edgeIdeal k)
          (runningC4Order k) (runningC4Order k)) n),
      cellLcm σ.1 ≠ cellLcm τ.1) ∧
    (trimmedLyubeznikGradedResolution (isMonomialIdeal_cycleGraph_four k)
      (runningC4Order k) (runningC4Order k)).IsMinimal :=
  ⟨c4_bm_cellLcm_ne _ (isCriticalCell_trimmed_runningC4_iff k),
   trimmedLyubeznikGradedResolution_cycleGraph_four_isMinimal k
     (isMonomialIdeal_cycleGraph_four k) (runningC4Order k) (runningC4Order k)⟩

end RunningFourCycle

end Papers.arxiv_2307_03633
