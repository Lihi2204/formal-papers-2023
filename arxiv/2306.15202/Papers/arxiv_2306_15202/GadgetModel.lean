module

public import PaperLib.Logic.Intuitionistic.Modal.Kripke
public import Papers.arxiv_2306_15202.Hierarchy

/-!
# Gadget Countermodel Construction and Equiconsistency Reduction

Formalization of the gadget countermodel construction and semantic equivalence between a positive
formula $\varphi$ and its single-variable translation $\varphi^\ast$ over $\mathbf{FS}$ and
$\mathbf{MIPC}$ (`\label{lem:main-lemma}` in Mikhail Rybakov and Dmitry Shkatov,
*On algorithmic expressivity of finite-variable fragments of intuitionistic modal logics*,
`main.tex`, lines 725–735, `arXiv:2306.15202v1`, CC0 1.0).

## Main declarations

- **Gadget poset**: `GadgetWorld`, `gadgetRank`, `gadgetEdge`, `gadgetLe`.
- **Gadget frame & valuation**: `NeedsGadget`, `ActiveWorld`, `GadgetExt`, `gadgetFrame`,
  `isMIPC_gadgetFrame`, `gadgetValuation`.
- **Equiconsistency (`lem:main-lemma`)**: `forces_gadgetExt_gadget`,
  `forces_gadgetExt_base_starSubst_iff`, `forces_gadgetExt_base_bind_iff`,
  `exists_countermodel_starFormula`, `starFormula_mem_fsLogic_iff`,
  `starFormula_mem_mipcLogic_iff`.

## Source correspondence

Corresponds to `main.tex` (lines 725–735):
- Semantic equivalence $\varphi \in L \iff \varphi^\ast \in L$ for
  $L \in \{\mathbf{FS}, \mathbf{MIPC}\}$:
  `starFormula_mem_fsLogic_iff`, `starFormula_mem_mipcLogic_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2306_15202

open PaperLib.IntuitionisticModal

universe w d

/-! ### Frame-Independent Hierarchy Implication Lemmas -/

section
open IntModalFormula

private theorem forces_imp_of_forall_ge {W : Type w} {Δ : Type d} [PartialOrder W]
    {F : FSFrame W Δ} {V : FSValuation F ℕ} {w : W} {z : Δ} {ant cons : IntModalFormula ℕ}
    (h : ∀ ⦃v : W⦄, w ≤ v → Forces F V v z cons) : Forces F V w z (ant.imp cons) :=
  fun _ hwv _ ↦ h hwv

private theorem forces_formulaAB_of_a0_subset {W : Type w} {Δ : Type d} [PartialOrder W]
    {F : FSFrame W Δ} {V : FSValuation F ℕ} {w : W} {z : Δ}
    (h0 : Forces F V w z a0Two ∧ Forces F V w z b0One ∧ Forces F V w z b0Two) :
    ∀ {k : ℕ}, 1 ≤ k → ∀ r : ℕ, Forces F V w z (formulaA k r) ∧ Forces F V w z (formulaB k r)
  | 0, hk, _ => (Nat.not_succ_le_zero 0 hk).elim
  | 1, _, r => by
    have ha1 : Forces F V w z a1One := a1One_def ▸ forces_imp_of_forall_ge fun _ hv ↦ Or.inl
      (h0.2.1.mono hv)
    have ha2 : Forces F V w z a1Two := a1Two_def ▸ forces_imp_of_forall_ge fun _ hv ↦ Or.inl
      (h0.1.mono hv)
    have ha3 : Forces F V w z a1Three := a1Three_def ▸ forces_imp_of_forall_ge fun _ hv ↦ Or.inl
      (h0.1.mono hv)
    have hb1 : Forces F V w z b1One := b1One_def ▸ forces_imp_of_forall_ge fun _ hv ↦ Or.inr
      (h0.2.2.mono hv)
    have hb2 : Forces F V w z b1Two := b1Two_def ▸ forces_imp_of_forall_ge fun _ hv ↦ Or.inr
      (h0.2.1.mono hv)
    have hb3 : Forces F V w z b1Three := b1Three_def ▸ forces_imp_of_forall_ge fun _ hv ↦ Or.inr
      (h0.1.mono hv)
    rw [formulaA_def, formulaB_def, levelFormulaPair_def]
    by_cases h1 : r = 1 <;> by_cases h2 : r = 2 <;> by_cases h3 : r = 3 <;>
      simp [h1, h2, h3, ha1, ha2, ha3, hb1, hb2, hb3]
  | k + 2, _, r =>
    have hprev : ∀ ⦃v : W⦄, w ≤ v → ∀ t,
        Forces F V v z (formulaA (k + 1) t) ∧ Forces F V v z (formulaB (k + 1) t) := fun _ hwv t ↦
      forces_formulaAB_of_a0_subset ⟨h0.1.mono hwv, h0.2.1.mono hwv, h0.2.2.mono hwv⟩
        (Nat.le_add_left 1 k) t
    ⟨formulaA_add_two k r ▸ forces_imp_of_forall_ge fun _ hv ↦ Or.inr (Or.inl (hprev hv _).1),
     formulaB_add_two k r ▸ forces_imp_of_forall_ge fun _ hv ↦ Or.inr (Or.inl (hprev hv _).1)⟩

/-- If `g2` holds at `(w, z)` in any Fischer Servi model, then every hierarchy formula
`formulaA k r` and `formulaB k r` with `k ≥ 1` holds at `(w, z)`. -/
theorem forces_formulaAB_of_forces_g2 {W : Type w} {Δ : Type d} [PartialOrder W]
    {F : FSFrame W Δ} {V : FSValuation F ℕ} {w : W} {z : Δ}
    (hg2 : Forces F V w z g2) {k : ℕ} (hk : 1 ≤ k) (r : ℕ) :
    Forces F V w z (formulaA k r) ∧ Forces F V w z (formulaB k r) :=
  forces_formulaAB_of_a0_subset
    ⟨a0Two_def ▸ forces_imp_of_forall_ge fun _ hv ↦ Or.inr (hg2.mono hv),
     b0One_def ▸ forces_imp_of_forall_ge fun _ hv ↦ Or.inl (hg2.mono hv),
     b0Two_def ▸ forces_imp_of_forall_ge fun _ hv ↦ Or.inl (Or.inr (hg2.mono hv))⟩ hk r

/-- If all four level-`0` formulas hold at `(w, z)` in any Fischer Servi model, then every
hierarchy formula `formulaA k r` and `formulaB k r` with `k ≥ 1` holds at `(w, z)`. -/
theorem forces_formulaAB_of_forces_level0 {W : Type w} {Δ : Type d} [PartialOrder W]
    {F : FSFrame W Δ} {V : FSValuation F ℕ} {w : W} {z : Δ}
    (h0 : Forces F V w z a0One ∧ Forces F V w z a0Two ∧
      Forces F V w z b0One ∧ Forces F V w z b0Two) {k : ℕ} (hk : 1 ≤ k) (r : ℕ) :
    Forces F V w z (formulaA k r) ∧ Forces F V w z (formulaB k r) :=
  forces_formulaAB_of_a0_subset ⟨h0.2.1, h0.2.2.1, h0.2.2.2⟩ hk r

end

/-! ### Gadget Poset (`GadgetWorld`, `gadgetEdge`, `gadgetLe`) -/

/-- World index type for a single attached gadget poset. -/
inductive GadgetWorld : Type
  | g1 | g2 | g3 | g3'
  | a0 : Fin 2 → GadgetWorld
  | b0 : Fin 2 → GadgetWorld
  | lvl : ℕ → Bool → ℕ → GadgetWorld
  deriving DecidableEq

/-- Height rank on `GadgetWorld`, strictly decreasing along `gadgetEdge`. -/
def gadgetRank : GadgetWorld → ℕ
  | .g3' => 0 | .g1 | .g2 | .g3 => 1
  | .a0 _ | .b0 _ => 2 | .lvl k _ _ => k + 2

/-- Definitional unfolding lemma for `gadgetRank`. -/
theorem gadgetRank_def (u : GadgetWorld) :
    gadgetRank u = match u with
      | .g3' => 0 | .g1 | .g2 | .g3 => 1
      | .a0 _ | .b0 _ => 2 | .lvl k _ _ => k + 2 := by cases u <;> rfl

@[simp, grind =] theorem gadgetRank_g3' : gadgetRank .g3' = 0 := rfl
@[simp, grind =] theorem gadgetRank_g1 : gadgetRank .g1 = 1 := rfl
@[simp, grind =] theorem gadgetRank_g2 : gadgetRank .g2 = 1 := rfl
@[simp, grind =] theorem gadgetRank_g3 : gadgetRank .g3 = 1 := rfl
@[simp, grind =] theorem gadgetRank_a0 (i : Fin 2) : gadgetRank (.a0 i) = 2 := rfl
@[simp, grind =] theorem gadgetRank_b0 (i : Fin 2) : gadgetRank (.b0 i) = 2 := rfl
@[simp, grind =] theorem gadgetRank_lvl (k : ℕ) (isA : Bool) (r : ℕ) :
    gadgetRank (.lvl k isA r) = k + 2 := rfl

/-- One-step covering relation inside `GadgetWorld`. -/
def gadgetEdge : GadgetWorld → GadgetWorld → Prop
  | .g3, .g3' => True
  | .a0 0, v => v = .g1 ∨ v = .g3 | .a0 1, v => v = .g1 ∨ v = .g2
  | .b0 0, v => v = .g2 ∨ v = .g3 | .b0 1, v => v = .g1 ∨ v = .g2 ∨ v = .g3
  | .lvl 1 true 1, v => v = .b0 0 ∨ v = .b0 1 | .lvl 1 true 2, v => v = .a0 1 ∨ v = .b0 1
  | .lvl 1 true 3, v => v = .a0 1 ∨ v = .b0 0 | .lvl 1 false 1, v => v = .a0 0 ∨ v = .b0 1
  | .lvl 1 false 2, v => v = .a0 0 ∨ v = .b0 0 | .lvl 1 false 3, v => v = .a0 0 ∨ v = .a0 1
  | .lvl (k + 2) isA r, v =>
      v = .lvl (k + 1) (!isA) 1 ∨ v = .lvl (k + 1) true (gridDecode r).1 ∨
        v = .lvl (k + 1) false (gridDecode r).2
  | _, _ => False

/-- Definitional unfolding lemma for `gadgetEdge`. -/
theorem gadgetEdge_def (u v : GadgetWorld) :
    gadgetEdge u v = match u, v with
      | .g3, .g3' => True
      | .a0 0, v => v = .g1 ∨ v = .g3 | .a0 1, v => v = .g1 ∨ v = .g2
      | .b0 0, v => v = .g2 ∨ v = .g3 | .b0 1, v => v = .g1 ∨ v = .g2 ∨ v = .g3
      | .lvl 1 true 1, v => v = .b0 0 ∨ v = .b0 1 | .lvl 1 true 2, v => v = .a0 1 ∨ v = .b0 1
      | .lvl 1 true 3, v => v = .a0 1 ∨ v = .b0 0 | .lvl 1 false 1, v => v = .a0 0 ∨ v = .b0 1
      | .lvl 1 false 2, v => v = .a0 0 ∨ v = .b0 0 | .lvl 1 false 3, v => v = .a0 0 ∨ v = .a0 1
      | .lvl (k + 2) isA r, v =>
          v = .lvl (k + 1) (!isA) 1 ∨ v = .lvl (k + 1) true (gridDecode r).1 ∨
            v = .lvl (k + 1) false (gridDecode r).2
      | _, _ => False := by cases u <;> cases v <;> rfl

@[simp, grind =] theorem gadgetEdge_g1 (v : GadgetWorld) : gadgetEdge .g1 v ↔ False := Iff.rfl
@[simp, grind =] theorem gadgetEdge_g2 (v : GadgetWorld) : gadgetEdge .g2 v ↔ False := Iff.rfl
@[simp, grind =] theorem gadgetEdge_g3' (v : GadgetWorld) : gadgetEdge .g3' v ↔ False := Iff.rfl
@[simp, grind =] theorem gadgetEdge_g3_iff (v : GadgetWorld) :
    gadgetEdge .g3 v ↔ v = .g3' := by cases v <;> simp [gadgetEdge]
@[simp, grind =] theorem gadgetEdge_lvl_add_two (k : ℕ) (isA : Bool) (r : ℕ) (v : GadgetWorld) :
    gadgetEdge (.lvl (k + 2) isA r) v ↔
      v = .lvl (k + 1) (!isA) 1 ∨ v = .lvl (k + 1) true (gridDecode r).1 ∨
        v = .lvl (k + 1) false (gridDecode r).2 := Iff.rfl

private theorem gadgetEdge_lvl_one_elim {isA : Bool} {r : ℕ} {v : GadgetWorld}
    (h : gadgetEdge (.lvl 1 isA r) v) :
    gadgetRank v = 2 ∧ (v = .a0 0 ∨ v = .a0 1 ∨ v = .b0 0 ∨ v = .b0 1) := by
  cases isA <;> rcases r with _ | _ | _ | _ | r <;>
    first | exact False.elim h | (rcases h with rfl | rfl <;> simp)

/-- Every `gadgetEdge` step strictly decreases `gadgetRank`. -/
theorem gadgetRank_lt_of_gadgetEdge {u v : GadgetWorld} (h : gadgetEdge u v) :
    gadgetRank v < gadgetRank u := by
  cases u with
  | g1 | g2 | g3' => simp at h
  | g3 => rw [gadgetEdge_g3_iff] at h; subst h; simp
  | a0 i => rcases i with ⟨_ | _ | _, hi⟩ <;> [rcases h with rfl | rfl <;> simp;
      rcases h with rfl | rfl <;> simp; omega]
  | b0 i => rcases i with ⟨_ | _ | _, hi⟩ <;> [rcases h with rfl | rfl <;> simp;
      rcases h with rfl | rfl | rfl <;> simp; omega]
  | lvl k isA r =>
    rcases k with _ | _ | k
    · cases isA <;> simp [gadgetEdge] at h
    · simp [(gadgetEdge_lvl_one_elim h).1]
    · rcases h with rfl | rfl | rfl <;> simp

/-- Reflexive-transitive closure of `gadgetEdge` on `GadgetWorld`. -/
def gadgetLe : GadgetWorld → GadgetWorld → Prop := Relation.ReflTransGen gadgetEdge

/-- Definitional unfolding lemma for `gadgetLe`. -/
theorem gadgetLe_def (u v : GadgetWorld) :
    gadgetLe u v = Relation.ReflTransGen gadgetEdge u v := rfl
@[simp] theorem gadgetLe_refl (u : GadgetWorld) : gadgetLe u u := Relation.ReflTransGen.refl
/-- Single-edge embedding into `gadgetLe`. -/
theorem gadgetLe_single {u v : GadgetWorld} (h : gadgetEdge u v) : gadgetLe u v :=
  Relation.ReflTransGen.single h
/-- Transitivity of `gadgetLe`. -/
theorem gadgetLe_trans {u v w : GadgetWorld} (h1 : gadgetLe u v) (h2 : gadgetLe v w) :
    gadgetLe u w := Relation.ReflTransGen.trans h1 h2

/-- `gadgetRank` is antitone along `gadgetLe`. -/
theorem gadgetRank_le_of_gadgetLe {u v : GadgetWorld} (h : gadgetLe u v) :
    gadgetRank v ≤ gadgetRank u :=
  h.rec le_rfl fun _ hs ih ↦ le_trans (gadgetRank_lt_of_gadgetEdge hs).le ih

/-- Strict `gadgetLe` steps strictly decrease `gadgetRank`. -/
theorem gadgetRank_lt_of_gadgetLe_ne {u v : GadgetWorld} (h : gadgetLe u v) (hne : u ≠ v) :
    gadgetRank v < gadgetRank u := by
  rcases Relation.ReflTransGen.cases_head h with rfl | ⟨m, hm, hmv⟩
  · exact (hne rfl).elim
  · exact lt_of_le_of_lt (gadgetRank_le_of_gadgetLe hmv) (gadgetRank_lt_of_gadgetEdge hm)

/-- Antisymmetry of `gadgetLe`. -/
theorem gadgetLe_antisymm {u v : GadgetWorld} (h1 : gadgetLe u v) (h2 : gadgetLe v u) : u = v := by
  by_contra hne; have := gadgetRank_lt_of_gadgetLe_ne h1 hne
  have := gadgetRank_lt_of_gadgetLe_ne h2 (Ne.symm hne); omega

/-- Partial order instance on `GadgetWorld`. -/
instance instPartialOrderGadgetWorld : PartialOrder GadgetWorld where
  le := gadgetLe; le_refl := gadgetLe_refl; le_trans _ _ _ := gadgetLe_trans
  le_antisymm _ _ := gadgetLe_antisymm

/-- Dichotomy for `gadgetLe u v`: either `u = v` or there is a first edge out of `u`. -/
theorem gadgetLe_eq_or_exists_edge {u v : GadgetWorld} (h : gadgetLe u v) :
    u = v ∨ ∃ m, gadgetEdge u m ∧ gadgetLe m v := Relation.ReflTransGen.cases_head h

private theorem gadgetLe_of_max {u v : GadgetWorld} (hmax : ∀ m, ¬ gadgetEdge u m) :
    gadgetLe u v ↔ u = v := ⟨fun h ↦ (gadgetLe_eq_or_exists_edge h).elim id
  fun ⟨m, hm, _⟩ ↦ (hmax m hm).elim, fun h ↦ h ▸ gadgetLe_refl u⟩

@[simp, grind =] theorem gadgetLe_g1_iff {v : GadgetWorld} : gadgetLe .g1 v ↔ v = .g1 := by
  rw [gadgetLe_of_max (fun _ ↦ by simp), eq_comm]
@[simp, grind =] theorem gadgetLe_g2_iff {v : GadgetWorld} : gadgetLe .g2 v ↔ v = .g2 := by
  rw [gadgetLe_of_max (fun _ ↦ by simp), eq_comm]
@[simp, grind =] theorem gadgetLe_g3'_iff {v : GadgetWorld} : gadgetLe .g3' v ↔ v = .g3' := by
  rw [gadgetLe_of_max (fun _ ↦ by simp), eq_comm]
@[simp, grind =] theorem gadgetLe_g3_iff {v : GadgetWorld} :
    gadgetLe .g3 v ↔ v = .g3 ∨ v = .g3' := by
  refine ⟨fun h ↦ (gadgetLe_eq_or_exists_edge h).elim (fun e ↦ Or.inl e.symm)
    fun ⟨m, hm, hmv⟩ ↦ by rw [gadgetEdge_g3_iff] at hm; subst hm
                          exact Or.inr (gadgetLe_g3'_iff.mp hmv),
    fun h ↦ h.elim (fun e ↦ e ▸ gadgetLe_refl _) fun e ↦ e ▸ gadgetLe_single (by simp)⟩

@[simp, grind =] theorem gadgetLe_a0_zero_iff {v : GadgetWorld} :
    gadgetLe (.a0 0) v ↔ v = .a0 0 ∨ v = .g1 ∨ v = .g3 ∨ v = .g3' := by
  refine ⟨fun h ↦ (gadgetLe_eq_or_exists_edge h).elim (fun e ↦ Or.inl e.symm) fun ⟨m, hm, hmv⟩ ↦
    hm.elim (fun e ↦ Or.inr (Or.inl (gadgetLe_g1_iff.mp (e ▸ hmv))))
      (fun e ↦ by rcases gadgetLe_g3_iff.mp (e ▸ hmv) with rfl | rfl <;> simp), ?_⟩
  rintro (rfl | rfl | rfl | rfl) <;> [exact gadgetLe_refl _; exact gadgetLe_single (Or.inl rfl);
    exact gadgetLe_single (Or.inr rfl);
    exact gadgetLe_trans (gadgetLe_single (Or.inr rfl : gadgetEdge (.a0 0) .g3))
      (gadgetLe_single (by simp))]

@[simp, grind =] theorem gadgetLe_a0_one_iff {v : GadgetWorld} :
    gadgetLe (.a0 1) v ↔ v = .a0 1 ∨ v = .g1 ∨ v = .g2 := by
  refine ⟨fun h ↦ (gadgetLe_eq_or_exists_edge h).elim (fun e ↦ Or.inl e.symm) fun ⟨m, hm, hmv⟩ ↦
    hm.elim (fun e ↦ Or.inr (Or.inl (gadgetLe_g1_iff.mp (e ▸ hmv))))
      (fun e ↦ Or.inr (Or.inr (gadgetLe_g2_iff.mp (e ▸ hmv)))), ?_⟩
  rintro (rfl | rfl | rfl) <;> [exact gadgetLe_refl _;
    exact gadgetLe_single (Or.inl rfl); exact gadgetLe_single (Or.inr rfl)]

@[simp, grind =] theorem gadgetLe_b0_zero_iff {v : GadgetWorld} :
    gadgetLe (.b0 0) v ↔ v = .b0 0 ∨ v = .g2 ∨ v = .g3 ∨ v = .g3' := by
  refine ⟨fun h ↦ (gadgetLe_eq_or_exists_edge h).elim (fun e ↦ Or.inl e.symm) fun ⟨m, hm, hmv⟩ ↦
    hm.elim (fun e ↦ Or.inr (Or.inl (gadgetLe_g2_iff.mp (e ▸ hmv))))
      (fun e ↦ by rcases gadgetLe_g3_iff.mp (e ▸ hmv) with rfl | rfl <;> simp), ?_⟩
  rintro (rfl | rfl | rfl | rfl) <;> [exact gadgetLe_refl _; exact gadgetLe_single (Or.inl rfl);
    exact gadgetLe_single (Or.inr rfl);
    exact gadgetLe_trans (gadgetLe_single (Or.inr rfl : gadgetEdge (.b0 0) .g3))
      (gadgetLe_single (by simp))]

@[simp, grind =] theorem gadgetLe_b0_one_iff {v : GadgetWorld} :
    gadgetLe (.b0 1) v ↔ v = .b0 1 ∨ v = .g1 ∨ v = .g2 ∨ v = .g3 ∨ v = .g3' := by
  refine ⟨fun h ↦ (gadgetLe_eq_or_exists_edge h).elim (fun e ↦ Or.inl e.symm)
    fun ⟨m, hm, hmv⟩ ↦ ?_, ?_⟩
  · rcases hm with rfl | rfl | rfl
    · exact Or.inr (Or.inl (gadgetLe_g1_iff.mp hmv))
    · exact Or.inr (Or.inr (Or.inl (gadgetLe_g2_iff.mp hmv)))
    · rcases gadgetLe_g3_iff.mp hmv with rfl | rfl <;> simp
  · rintro (rfl | rfl | rfl | rfl | rfl) <;> [exact gadgetLe_refl _;
      exact gadgetLe_single (Or.inl rfl); exact gadgetLe_single (Or.inr (Or.inl rfl));
      exact gadgetLe_single (Or.inr (Or.inr rfl));
      exact gadgetLe_trans (gadgetLe_single (Or.inr (Or.inr rfl) : gadgetEdge (.b0 1) .g3))
        (gadgetLe_single (by simp))]

private theorem gadgetLe_lvl_one_g2_g3' (isA : Bool) {r : ℕ} (hr1 : 1 ≤ r) (hr3 : r ≤ 3) :
    gadgetLe (.lvl 1 isA r) .g2 ∧ gadgetLe (.lvl 1 isA r) .g3' := by
  have mk {u v w : GadgetWorld} (h1 : gadgetEdge u v) (h2 : gadgetLe v w) : gadgetLe u w :=
    gadgetLe_trans (gadgetLe_single h1) h2
  cases isA <;> rcases (by omega : r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl
  · exact ⟨mk (Or.inr rfl : gadgetEdge (.lvl 1 false 1) (.b0 1)) (by simp),
      mk (Or.inl rfl : gadgetEdge (.lvl 1 false 1) (.a0 0)) (by simp)⟩
  · exact ⟨mk (Or.inr rfl : gadgetEdge (.lvl 1 false 2) (.b0 0)) (by simp),
      mk (Or.inl rfl : gadgetEdge (.lvl 1 false 2) (.a0 0)) (by simp)⟩
  · exact ⟨mk (Or.inr rfl : gadgetEdge (.lvl 1 false 3) (.a0 1)) (by simp),
      mk (Or.inl rfl : gadgetEdge (.lvl 1 false 3) (.a0 0)) (by simp)⟩
  · exact ⟨mk (Or.inl rfl : gadgetEdge (.lvl 1 true 1) (.b0 0)) (by simp),
      mk (Or.inl rfl : gadgetEdge (.lvl 1 true 1) (.b0 0)) (by simp)⟩
  · exact ⟨mk (Or.inl rfl : gadgetEdge (.lvl 1 true 2) (.a0 1)) (by simp),
      mk (Or.inr rfl : gadgetEdge (.lvl 1 true 2) (.b0 1)) (by simp)⟩
  · exact ⟨mk (Or.inl rfl : gadgetEdge (.lvl 1 true 3) (.a0 1)) (by simp),
      mk (Or.inr rfl : gadgetEdge (.lvl 1 true 3) (.b0 0)) (by simp)⟩

private theorem gadgetLe_lvl_two_a0_b0 (isA : Bool) {r : ℕ} (hr1 : 1 ≤ r) (hr4 : r ≤ 4) :
    gadgetLe (.lvl 2 isA r) (.a0 0) ∧ gadgetLe (.lvl 2 isA r) (.a0 1) ∧
      gadgetLe (.lvl 2 isA r) (.b0 1) := by
  have hlo := gridDecode_bounds hr1
  have hhi := gridDecode_le_of_le_sq hr1 (by decide) (by omega : r ≤ (3 - 1) ^ 2)
  have hi : (gridDecode r).1 = 2 ∨ (gridDecode r).1 = 3 := by omega
  have hj : (gridDecode r).2 = 2 ∨ (gridDecode r).2 = 3 := by omega
  refine ⟨?_, ?_, ?_⟩
  · rcases hj with h | h <;> exact gadgetLe_trans
      (gadgetLe_single (by simp : gadgetEdge (.lvl 2 isA r) (.lvl 1 false (gridDecode r).2)))
      (gadgetLe_single (by rw [h]; exact Or.inl rfl))
  · rcases hi with h | h <;> exact gadgetLe_trans
      (gadgetLe_single (by simp : gadgetEdge (.lvl 2 isA r) (.lvl 1 true (gridDecode r).1)))
      (gadgetLe_single (by rw [h]; exact Or.inl rfl))
  · cases isA
    · exact gadgetLe_trans (gadgetLe_single (by simp : gadgetEdge (.lvl 2 false r) (.lvl 1 true 1)))
        (gadgetLe_single (Or.inr rfl))
    · exact gadgetLe_trans (gadgetLe_single (by simp : gadgetEdge (.lvl 2 true r) (.lvl 1 false 1)))
        (gadgetLe_single (Or.inr rfl))

private theorem gadgetLe_lvl_add_three_one {k : ℕ} (isA : Bool) {r : ℕ} (hr1 : 1 ≤ r) :
    gadgetLe (.lvl (k + 3) isA r) (.lvl (k + 1) true 1) ∧
      gadgetLe (.lvl (k + 3) isA r) (.lvl (k + 1) false 1) :=
  have hb := gridDecode_bounds hr1
  ⟨gadgetLe_trans (gadgetLe_single (by simp : gadgetEdge (.lvl (k + 3) isA r)
      (.lvl (k + 2) false (gridDecode r).2))) (gadgetLe_single (by simp)),
   gadgetLe_trans (gadgetLe_single (by simp : gadgetEdge (.lvl (k + 3) isA r)
      (.lvl (k + 2) true (gridDecode r).1))) (gadgetLe_single (by simp))⟩

/-! ### Gadget Extension Frame and Persistent Valuation -/

section GadgetModelDefs
variable {W : Type w} {Δ : Type d} [PartialOrder W]

/-- Predicate characterizing pairs `(w, y)` requiring an attached gadget for `φ` under `V`. -/
def NeedsGadget (F : FSFrame W Δ) (V : FSValuation F ℕ) (φ : IntModalFormula ℕ)
    (w : W) (y : Δ) : Prop :=
  y ∈ F.domain w ∧ ∃ p ∈ φ.varSet, y ∉ V.val w p

/-- Definitional unfolding lemma for `NeedsGadget`. -/
theorem needsGadget_def (F : FSFrame W Δ) (V : FSValuation F ℕ) (φ : IntModalFormula ℕ)
    (w : W) (y : Δ) :
    NeedsGadget F V φ w y = (y ∈ F.domain w ∧ ∃ p ∈ φ.varSet, y ∉ V.val w p) := rfl

@[simp, grind =] theorem needsGadget_iff {F : FSFrame W Δ} {V : FSValuation F ℕ}
    {φ : IntModalFormula ℕ} {w : W} {y : Δ} :
    NeedsGadget F V φ w y ↔ y ∈ F.domain w ∧ ∃ p ∈ φ.varSet, y ∉ V.val w p := Iff.rfl

/-- Persistence of `¬ NeedsGadget` along world monotonicity `w ≤ v`. -/
theorem not_needsGadget_of_le {F : FSFrame W Δ} {V : FSValuation F ℕ} {φ : IntModalFormula ℕ}
    {w v : W} (hwv : w ≤ v) {x : Δ} (hx : x ∈ F.domain w) (hnot : ¬ NeedsGadget F V φ w x) :
    ¬ NeedsGadget F V φ v x := fun ⟨_, p, hp, hnp⟩ ↦
  hnot ⟨hx, p, hp, fun hmem ↦ hnp (V.mono hwv p hmem)⟩

/-- Active `GadgetWorld` nodes inside the gadget attached to `(w, y)`. Level-`targetLevel φ`
nodes are present only for variables `p ∈ φ.varSet` falsified at `(w, y)`. -/
def ActiveWorld (F : FSFrame W Δ) (V : FSValuation F ℕ) (φ : IntModalFormula ℕ)
    (w : W) (y : Δ) : GadgetWorld → Prop
  | .g1 | .g2 | .g3 | .g3' | .a0 _ | .b0 _ => True
  | .lvl k _ r => 1 ≤ k ∧ 1 ≤ r ∧ r ≤ levelCount k ∧
      (k < targetLevel φ ∨ (k = targetLevel φ ∧ ∃ p ∈ φ.varSet, varRank φ p = r ∧ y ∉ V.val w p))

/-- Definitional unfolding lemma for `ActiveWorld`. -/
theorem activeWorld_def (F : FSFrame W Δ) (V : FSValuation F ℕ) (φ : IntModalFormula ℕ)
    (w : W) (y : Δ) (u : GadgetWorld) : ActiveWorld F V φ w y u = match u with
      | .g1 | .g2 | .g3 | .g3' | .a0 _ | .b0 _ => True
      | .lvl k _ r => 1 ≤ k ∧ 1 ≤ r ∧ r ≤ levelCount k ∧ (k < targetLevel φ ∨
          (k = targetLevel φ ∧ ∃ p ∈ φ.varSet, varRank φ p = r ∧ y ∉ V.val w p)) := by
  cases u <;> rfl

@[simp, grind =] theorem activeWorld_g1 (F : FSFrame W Δ) (V : FSValuation F ℕ)
    (φ : IntModalFormula ℕ) (w : W) (y : Δ) : ActiveWorld F V φ w y .g1 ↔ True := Iff.rfl
@[simp, grind =] theorem activeWorld_g2 (F : FSFrame W Δ) (V : FSValuation F ℕ)
    (φ : IntModalFormula ℕ) (w : W) (y : Δ) : ActiveWorld F V φ w y .g2 ↔ True := Iff.rfl
@[simp, grind =] theorem activeWorld_g3 (F : FSFrame W Δ) (V : FSValuation F ℕ)
    (φ : IntModalFormula ℕ) (w : W) (y : Δ) : ActiveWorld F V φ w y .g3 ↔ True := Iff.rfl
@[simp, grind =] theorem activeWorld_g3' (F : FSFrame W Δ) (V : FSValuation F ℕ)
    (φ : IntModalFormula ℕ) (w : W) (y : Δ) : ActiveWorld F V φ w y .g3' ↔ True := Iff.rfl
@[simp, grind =] theorem activeWorld_a0 (F : FSFrame W Δ) (V : FSValuation F ℕ)
    (φ : IntModalFormula ℕ) (w : W) (y : Δ) (i : Fin 2) :
    ActiveWorld F V φ w y (.a0 i) ↔ True := Iff.rfl
@[simp, grind =] theorem activeWorld_b0 (F : FSFrame W Δ) (V : FSValuation F ℕ)
    (φ : IntModalFormula ℕ) (w : W) (y : Δ) (i : Fin 2) :
    ActiveWorld F V φ w y (.b0 i) ↔ True := Iff.rfl
@[simp, grind =] theorem activeWorld_lvl (F : FSFrame W Δ) (V : FSValuation F ℕ)
    (φ : IntModalFormula ℕ) (w : W) (y : Δ) (k : ℕ) (isA : Bool) (r : ℕ) :
    ActiveWorld F V φ w y (.lvl k isA r) ↔
      1 ≤ k ∧ 1 ≤ r ∧ r ≤ levelCount k ∧ (k < targetLevel φ ∨
        (k = targetLevel φ ∧ ∃ p ∈ φ.varSet, varRank φ p = r ∧ y ∉ V.val w p)) := Iff.rfl

/-- `ActiveWorld` is upward-closed under `gadgetEdge`. -/
theorem activeWorld_of_gadgetEdge {F : FSFrame W Δ} {V : FSValuation F ℕ}
    {φ : IntModalFormula ℕ} {w : W} {y : Δ} {u v : GadgetWorld}
    (hu : ActiveWorld F V φ w y u) (h : gadgetEdge u v) : ActiveWorld F V φ w y v := by
  cases u with
  | g1 | g2 | g3' => simp at h
  | g3 => rw [gadgetEdge_g3_iff] at h; subst h; simp
  | a0 i => rcases i with ⟨_ | _ | _, hi⟩ <;> [rcases h with rfl | rfl <;> simp;
      rcases h with rfl | rfl <;> simp; omega]
  | b0 i => rcases i with ⟨_ | _ | _, hi⟩ <;> [rcases h with rfl | rfl <;> simp;
      rcases h with rfl | rfl | rfl <;> simp; omega]
  | lvl k isA r =>
    rcases k with _ | _ | k
    · simp at hu
    · rcases (gadgetEdge_lvl_one_elim h).2 with rfl | rfl | rfl | rfl <;> simp
    · rw [activeWorld_lvl] at hu
      have hktgt : k + 1 < targetLevel φ := by rcases hu.2.2.2 with hlt | ⟨heq, _⟩ <;> omega
      have h2 := two_le_levelCount (k + 1)
      have hdec_lo := gridDecode_bounds hu.2.1
      have hdec_hi := gridDecode_le_of_le_sq hu.2.1 h2 (levelCount_add_two k ▸ hu.2.2.1)
      rw [gadgetEdge_lvl_add_two] at h; rcases h with rfl | rfl | rfl
      · exact ⟨by omega, le_rfl, Nat.le_trans (by decide) h2, Or.inl hktgt⟩
      · exact ⟨by omega, by omega, hdec_hi.1, Or.inl hktgt⟩
      · exact ⟨by omega, by omega, hdec_hi.2, Or.inl hktgt⟩

/-- `ActiveWorld` is upward-closed under `gadgetLe`. -/
theorem activeWorld_of_gadgetLe {F : FSFrame W Δ} {V : FSValuation F ℕ}
    {φ : IntModalFormula ℕ} {w : W} {y : Δ} {u v : GadgetWorld}
    (hu : ActiveWorld F V φ w y u) (h : gadgetLe u v) : ActiveWorld F V φ w y v :=
  h.rec hu fun _ hstep ih ↦ activeWorld_of_gadgetEdge ih hstep

/-- World poset of the gadget-extended Kripke frame `gadgetFrame F V φ`. -/
inductive GadgetExt (F : FSFrame W Δ) (V : FSValuation F ℕ) (φ : IntModalFormula ℕ) :
    Type (max w d)
  | base (w : W) : GadgetExt F V φ
  | gadget (w : W) (y : Δ) (hneed : NeedsGadget F V φ w y) (u : GadgetWorld)
      (hu : ActiveWorld F V φ w y u) : GadgetExt F V φ

/-- World order relation on `GadgetExt F V φ`. -/
def gadgetExtLe {F : FSFrame W Δ} {V : FSValuation F ℕ} {φ : IntModalFormula ℕ} :
    GadgetExt F V φ → GadgetExt F V φ → Prop
  | .base w₁, .base w₂ => w₁ ≤ w₂
  | .base w₁, .gadget w₂ _ _ _ _ => w₁ ≤ w₂
  | .gadget _ _ _ _ _, .base _ => False
  | .gadget w₁ y₁ _ u₁ _, .gadget w₂ y₂ _ u₂ _ => w₁ = w₂ ∧ y₁ = y₂ ∧ gadgetLe u₁ u₂

/-- Definitional unfolding lemma for `gadgetExtLe`. -/
theorem gadgetExtLe_def {F : FSFrame W Δ} {V : FSValuation F ℕ} {φ : IntModalFormula ℕ}
    (a b : GadgetExt F V φ) : gadgetExtLe a b = match a, b with
      | .base w₁, .base w₂ => w₁ ≤ w₂ | .base w₁, .gadget w₂ _ _ _ _ => w₁ ≤ w₂
      | .gadget _ _ _ _ _, .base _ => False
      | .gadget w₁ y₁ _ u₁ _, .gadget w₂ y₂ _ u₂ _ =>
          w₁ = w₂ ∧ y₁ = y₂ ∧ gadgetLe u₁ u₂ := by cases a <;> cases b <;> rfl

/-- Partial order instance on `GadgetExt F V φ`. -/
instance instPartialOrderGadgetExt (F : FSFrame W Δ) (V : FSValuation F ℕ)
    (φ : IntModalFormula ℕ) : PartialOrder (GadgetExt F V φ) where
  le := gadgetExtLe
  le_refl a := match a with | .base _ => le_rfl | .gadget _ _ _ u _ => ⟨rfl, rfl, gadgetLe_refl u⟩
  le_trans a b c hab hbc := match a, b, c with
    | .base _, .base _, .base _ | .base _, .base _, .gadget _ _ _ _ _ => le_trans hab hbc
    | .base _, .gadget _ _ _ _ _, .base _ | .gadget _ _ _ _ _, .base _, _
    | .gadget _ _ _ _ _, .gadget _ _ _ _ _, .base _ => False.elim (by assumption)
    | .base _, .gadget _ _ _ _ _, .gadget _ _ _ _ _ => hbc.1 ▸ hab
    | .gadget _ _ _ _ _, .gadget _ _ _ _ _, .gadget _ _ _ _ _ =>
      ⟨hab.1.trans hbc.1, hab.2.1.trans hbc.2.1, gadgetLe_trans hab.2.2 hbc.2.2⟩
  le_antisymm a b hab hba := match a, b with
    | .base _, .base _ => congrArg GadgetExt.base (le_antisymm hab hba)
    | .base _, .gadget _ _ _ _ _ => False.elim hba | .gadget _ _ _ _ _, .base _ => False.elim hab
    | .gadget _ _ _ _ _, .gadget _ _ _ _ _ => by
      rcases hab with ⟨rfl, rfl, hu1⟩; cases gadgetLe_antisymm hu1 hba.2.2; rfl

@[simp, grind =] theorem gadgetExtLe_base_base {F : FSFrame W Δ} {V : FSValuation F ℕ}
    {φ : IntModalFormula ℕ} (w₁ w₂ : W) :
    (GadgetExt.base w₁ : GadgetExt F V φ) ≤ .base w₂ ↔ w₁ ≤ w₂ := Iff.rfl
@[simp, grind =] theorem gadgetExtLe_base_gadget {F : FSFrame W Δ} {V : FSValuation F ℕ}
    {φ : IntModalFormula ℕ} (w₁ w₂ : W) (y : Δ) (hneed : NeedsGadget F V φ w₂ y)
    (u : GadgetWorld) (hu : ActiveWorld F V φ w₂ y u) :
    (GadgetExt.base w₁ : GadgetExt F V φ) ≤ .gadget w₂ y hneed u hu ↔ w₁ ≤ w₂ := Iff.rfl
@[simp, grind =] theorem gadgetExtLe_gadget_base {F : FSFrame W Δ} {V : FSValuation F ℕ}
    {φ : IntModalFormula ℕ} (w₁ w₂ : W) (y : Δ) (hneed : NeedsGadget F V φ w₁ y)
    (u : GadgetWorld) (hu : ActiveWorld F V φ w₁ y u) :
    (GadgetExt.gadget w₁ y hneed u hu : GadgetExt F V φ) ≤ .base w₂ ↔ False := Iff.rfl
@[simp, grind =] theorem gadgetExtLe_gadget_gadget {F : FSFrame W Δ} {V : FSValuation F ℕ}
    {φ : IntModalFormula ℕ} (w₁ w₂ : W) (y₁ y₂ : Δ)
    (hneed₁ : NeedsGadget F V φ w₁ y₁) (hneed₂ : NeedsGadget F V φ w₂ y₂)
    (u₁ u₂ : GadgetWorld) (hu₁ : ActiveWorld F V φ w₁ y₁ u₁)
    (hu₂ : ActiveWorld F V φ w₂ y₂ u₂) :
    (GadgetExt.gadget w₁ y₁ hneed₁ u₁ hu₁ : GadgetExt F V φ) ≤ .gadget w₂ y₂ hneed₂ u₂ hu₂ ↔
      w₁ = w₂ ∧ y₁ = y₂ ∧ gadgetLe u₁ u₂ := Iff.rfl

/-- Extra domain elements `Sum.inr 0` and `Sum.inr 1` added at top gadget worlds. -/
def gadgetExtraPts : GadgetWorld → Set (Δ ⊕ Fin 2)
  | .b0 0 | .g2 | .g3 => {Sum.inr 0}
  | .g3' => {Sum.inr 0, Sum.inr 1}
  | _ => ∅

/-- Definitional unfolding lemma for `gadgetExtraPts`. -/
theorem gadgetExtraPts_def (u : GadgetWorld) :
    gadgetExtraPts (Δ := Δ) u = match u with
      | .b0 0 | .g2 | .g3 => {Sum.inr 0}
      | .g3' => {Sum.inr 0, Sum.inr 1}
      | _ => ∅ := by cases u <;> rfl

/-- Monotonicity of `gadgetExtraPts` along `gadgetLe`. -/
theorem gadgetExtraPts_mono {u v : GadgetWorld} (h : gadgetLe u v) :
    gadgetExtraPts (Δ := Δ) u ⊆ gadgetExtraPts (Δ := Δ) v := by
  induction h with
  | refl => exact Set.Subset.rfl
  | @tail b c _ hbc ih =>
    refine ih.trans ?_; cases b with
    | g1 | g2 | g3' => simp at hbc
    | g3 => rw [gadgetEdge_g3_iff] at hbc; subst hbc; intro z hz
            simp only [gadgetExtraPts, Set.mem_singleton_iff] at hz; simp [gadgetExtraPts, hz]
    | a0 _ | lvl _ _ _ => exact Set.empty_subset _
    | b0 i => rcases i with ⟨_ | _ | _, hi⟩ <;>
        [exact (by rcases hbc with rfl | rfl <;> exact Set.Subset.rfl);
         exact Set.empty_subset _; omega]

/-- Domain assignment for `gadgetFrame F V φ`. -/
def gadgetDomain (F : FSFrame W Δ) (V : FSValuation F ℕ) (φ : IntModalFormula ℕ) :
    GadgetExt F V φ → Set (Δ ⊕ Fin 2)
  | .base w => Sum.inl '' F.domain w
  | .gadget w _ _ u _ => (Sum.inl '' F.domain w) ∪ gadgetExtraPts u

/-- Definitional unfolding lemma for `gadgetDomain`. -/
theorem gadgetDomain_def (F : FSFrame W Δ) (V : FSValuation F ℕ) (φ : IntModalFormula ℕ)
    (a : GadgetExt F V φ) :
    gadgetDomain F V φ a = match a with
      | .base w => Sum.inl '' F.domain w
      | .gadget w _ _ u _ => (Sum.inl '' F.domain w) ∪ gadgetExtraPts u := by cases a <;> rfl

/-- Accessibility relation for `gadgetFrame F V φ`. -/
def gadgetRel (F : FSFrame W Δ) (V : FSValuation F ℕ) (φ : IntModalFormula ℕ) :
    GadgetExt F V φ → Δ ⊕ Fin 2 → Δ ⊕ Fin 2 → Prop
  | .base w, a, b => ∃ x y, a = Sum.inl x ∧ b = Sum.inl y ∧ F.rel w x y
  | .gadget w y hneed u hu, a, b =>
      a ∈ gadgetDomain F V φ (.gadget w y hneed u hu) ∧
        b ∈ gadgetDomain F V φ (.gadget w y hneed u hu)

/-- Definitional unfolding lemma for `gadgetRel`. -/
theorem gadgetRel_def (F : FSFrame W Δ) (V : FSValuation F ℕ) (φ : IntModalFormula ℕ)
    (e : GadgetExt F V φ) (a b : Δ ⊕ Fin 2) : gadgetRel F V φ e a b = match e with
      | .base w => ∃ x y, a = Sum.inl x ∧ b = Sum.inl y ∧ F.rel w x y
      | .gadget w y hneed u hu => a ∈ gadgetDomain F V φ (.gadget w y hneed u hu) ∧
          b ∈ gadgetDomain F V φ (.gadget w y hneed u hu) := by cases e <;> rfl

/-- Gadget-extended Fischer Servi frame `gadgetFrame F V φ`. -/
def gadgetFrame (F : FSFrame W Δ) (V : FSValuation F ℕ) (φ : IntModalFormula ℕ) :
    FSFrame (GadgetExt F V φ) (Δ ⊕ Fin 2) where
  nonemptyW := let ⟨w⟩ := F.nonemptyW; ⟨.base w⟩
  domain := gadgetDomain F V φ
  domain_nonempty a := by cases a with
    | base w => obtain ⟨x, hx⟩ := F.domain_nonempty w; exact ⟨.inl x, x, hx, rfl⟩
    | gadget w _ _ _ _ => obtain ⟨x, hx⟩ := F.domain_nonempty w; exact ⟨.inl x, Or.inl ⟨x, hx, rfl⟩⟩
  domain_mono a b hab z hz := by cases a <;> cases b <;> first | exact False.elim hab |
    (rcases hz with ⟨x, hx, rfl⟩; exact ⟨x, F.domain_mono hab hx, rfl⟩) |
    (rcases hz with ⟨x, hx, rfl⟩; exact Or.inl ⟨x, F.domain_mono hab hx, rfl⟩) |
    (simp only [gadgetExtLe_gadget_gadget] at hab; rcases hab with ⟨rfl, rfl, hle⟩
     exact hz.elim Or.inl fun hex ↦ Or.inr (gadgetExtraPts_mono hle hex))
  relSet a := {p : (Δ ⊕ Fin 2) × (Δ ⊕ Fin 2) | gadgetRel F V φ a p.1 p.2}
  relSet_subset_left a _ _ hrel := by cases a with
    | base _ => rcases hrel with ⟨x, _, rfl, rfl, hxy⟩; exact ⟨x, F.rel_subset_left hxy, rfl⟩
    | gadget _ _ _ _ _ => exact hrel.1
  relSet_subset_right a _ _ hrel := by cases a with
    | base _ => rcases hrel with ⟨_, y, rfl, rfl, hxy⟩; exact ⟨y, F.rel_subset_right hxy, rfl⟩
    | gadget _ _ _ _ _ => exact hrel.2
  relSet_mono a b hab := by
    rintro ⟨x, y⟩ hrel
    cases a <;> cases b <;> first | exact False.elim hab |
      (rcases hrel with ⟨x', y', rfl, rfl, hxy⟩; exact ⟨x', y', rfl, rfl, F.rel_mono hab hxy⟩) |
      (rcases hrel with ⟨x', y', rfl, rfl, hxy⟩
       exact ⟨Or.inl ⟨x', F.domain_mono hab (F.rel_subset_left hxy), rfl⟩,
         Or.inl ⟨y', F.domain_mono hab (F.rel_subset_right hxy), rfl⟩⟩) |
      (simp only [gadgetExtLe_gadget_gadget] at hab; rcases hab with ⟨rfl, rfl, hle⟩
       exact ⟨hrel.1.elim Or.inl fun h ↦ Or.inr (gadgetExtraPts_mono hle h),
         hrel.2.elim Or.inl fun h ↦ Or.inr (gadgetExtraPts_mono hle h)⟩)

@[simp, grind =] theorem gadgetFrame_domain_base (F : FSFrame W Δ) (V : FSValuation F ℕ)
    (φ : IntModalFormula ℕ) (w : W) :
    (gadgetFrame F V φ).domain (.base w) = Sum.inl '' F.domain w := rfl
@[simp, grind =] theorem gadgetFrame_domain_gadget (F : FSFrame W Δ) (V : FSValuation F ℕ)
    (φ : IntModalFormula ℕ) (w : W) (y : Δ) (hneed : NeedsGadget F V φ w y)
    (u : GadgetWorld) (hu : ActiveWorld F V φ w y u) :
    (gadgetFrame F V φ).domain (.gadget w y hneed u hu) =
      (Sum.inl '' F.domain w) ∪ gadgetExtraPts u := rfl
@[simp, grind =] theorem gadgetFrame_rel_base (F : FSFrame W Δ) (V : FSValuation F ℕ)
    (φ : IntModalFormula ℕ) (w : W) (a b : Δ ⊕ Fin 2) :
    (gadgetFrame F V φ).rel (.base w) a b ↔
      ∃ x y, a = Sum.inl x ∧ b = Sum.inl y ∧ F.rel w x y := Iff.rfl
@[simp, grind =] theorem gadgetFrame_rel_gadget (F : FSFrame W Δ) (V : FSValuation F ℕ)
    (φ : IntModalFormula ℕ) (w : W) (y : Δ) (hneed : NeedsGadget F V φ w y)
    (u : GadgetWorld) (hu : ActiveWorld F V φ w y u) (a b : Δ ⊕ Fin 2) :
    (gadgetFrame F V φ).rel (.gadget w y hneed u hu) a b ↔
      a ∈ (gadgetFrame F V φ).domain (.gadget w y hneed u hu) ∧
        b ∈ (gadgetFrame F V φ).domain (.gadget w y hneed u hu) := Iff.rfl

/-- `gadgetFrame F V φ` preserves the `MIPC` property whenever `F.IsMIPC` holds. -/
theorem isMIPC_gadgetFrame {F : FSFrame W Δ} (hMIPC : F.IsMIPC)
    (V : FSValuation F ℕ) (φ : IntModalFormula ℕ) : (gadgetFrame F V φ).IsMIPC := by
  intro a x y hx hy; cases a with
  | base w => rw [gadgetFrame_domain_base] at hx hy
              rcases hx with ⟨x', hx', rfl⟩; rcases hy with ⟨y', hy', rfl⟩
              exact ⟨x', y', rfl, rfl, hMIPC hx' hy'⟩
  | gadget _ _ _ _ _ => exact ⟨hx, hy⟩

/-- Atomic truth set of variable `0` inside the gadget attached to `(w, y)` at world `u`. -/
def gadgetValSet (F : FSFrame W Δ) (w : W) (y : Δ) : GadgetWorld → Set (Δ ⊕ Fin 2)
  | .g2 | .b0 0 => (Sum.inl '' (F.domain w \ {y})) ∪ {Sum.inr 0}
  | .g3 | .g3' => (Sum.inl '' F.domain w) ∪ {Sum.inr 0}
  | _ => ∅

/-- Definitional unfolding lemma for `gadgetValSet`. -/
theorem gadgetValSet_def (F : FSFrame W Δ) (w : W) (y : Δ) (u : GadgetWorld) :
    gadgetValSet F w y u = match u with
      | .g2 | .b0 0 => (Sum.inl '' (F.domain w \ {y})) ∪ {Sum.inr 0}
      | .g3 | .g3' => (Sum.inl '' F.domain w) ∪ {Sum.inr 0} | _ => ∅ := by cases u <;> rfl

/-- Monotonicity of `gadgetValSet` along `gadgetLe`. -/
theorem gadgetValSet_mono {F : FSFrame W Δ} {w : W} {y : Δ} {u v : GadgetWorld}
    (h : gadgetLe u v) : gadgetValSet F w y u ⊆ gadgetValSet F w y v := by
  induction h with
  | refl => exact Set.Subset.rfl
  | @tail b c _ hbc ih => refine ih.trans ?_; cases b with
    | g1 | g2 | g3' => simp at hbc
    | g3 => rw [gadgetEdge_g3_iff] at hbc; subst hbc; exact Set.Subset.rfl
    | a0 _ | lvl _ _ _ => exact Set.empty_subset _
    | b0 i =>
      rcases i with ⟨_ | _ | _, hi⟩
      · rcases hbc with rfl | rfl
        · exact Set.Subset.rfl
        · exact fun z hz ↦ hz.elim (fun ⟨x, hx, h⟩ ↦ Or.inl ⟨x, hx.1, h⟩) Or.inr
      · exact Set.empty_subset _
      · omega

/-- Persistent single-variable valuation `gadgetValuation F V φ` on `gadgetFrame F V φ`. -/
def gadgetValuation (F : FSFrame W Δ) (V : FSValuation F ℕ) (φ : IntModalFormula ℕ) :
    FSValuation (gadgetFrame F V φ) ℕ where
  val a p := if p = 0 then
    match a with | .base _ => ∅ | .gadget w y _ u _ => gadgetValSet F w y u else ∅
  subset_domain a p z hz := by
    split_ifs at hz with hp
    · cases a with
      | base _ => exact hz.elim
      | gadget w y hneed u hu =>
        dsimp only at hz
        cases u with
        | g1 | a0 _ | lvl _ _ _ => exact hz.elim
        | g2 => exact hz.elim (fun ⟨x, hx, h⟩ ↦ Or.inl ⟨x, hx.1, h⟩) Or.inr
        | b0 i => rcases i with ⟨_ | _ | _, hi⟩ <;>
            [exact hz.elim (fun ⟨x, hx, h⟩ ↦ Or.inl ⟨x, hx.1, h⟩) Or.inr; exact hz.elim; omega]
        | g3 => exact hz
        | g3' => exact hz.elim Or.inl fun h0 ↦ Or.inr (by
            simp [gadgetExtraPts, Set.mem_singleton_iff.mp h0])
    · exact hz.elim
  mono a b hab p := by
    split_ifs with hp
    · cases a <;> cases b
      · exact Set.Subset.rfl
      · exact Set.empty_subset _
      · exact False.elim hab
      · simp only [gadgetExtLe_gadget_gadget] at hab; rcases hab with ⟨rfl, rfl, hle⟩
        exact gadgetValSet_mono hle
    · exact Set.Subset.rfl

@[simp, grind =] theorem gadgetValuation_val_base (F : FSFrame W Δ) (V : FSValuation F ℕ)
    (φ : IntModalFormula ℕ) (w : W) (p : ℕ) :
    (gadgetValuation F V φ).val (.base w) p = ∅ := by simp [gadgetValuation]
@[simp, grind =] theorem gadgetValuation_val_gadget_zero (F : FSFrame W Δ) (V : FSValuation F ℕ)
    (φ : IntModalFormula ℕ) (w : W) (y : Δ) (hneed : NeedsGadget F V φ w y)
    (u : GadgetWorld) (hu : ActiveWorld F V φ w y u) :
    (gadgetValuation F V φ).val (.gadget w y hneed u hu) 0 = gadgetValSet F w y u := rfl
@[simp] theorem gadgetValuation_val_ne (F : FSFrame W Δ) (V : FSValuation F ℕ)
    (φ : IntModalFormula ℕ) (a : GadgetExt F V φ) {p : ℕ} (hp : p ≠ 0) :
    (gadgetValuation F V φ).val a p = ∅ := by simp [gadgetValuation, hp]

end GadgetModelDefs

/-! ### Semantic Verification Inside Gadgets -/

section GadgetSemantics
open IntModalFormula
local notation "gF" => gadgetFrame
local notation "gV" => gadgetValuation
variable {W : Type w} {Δ : Type d} [PartialOrder W]
variable {F : FSFrame W Δ} {V : FSValuation F ℕ} {φ : IntModalFormula ℕ}

private abbrev gAt {w : W} {y : Δ} (hneed : NeedsGadget F V φ w y) {u : GadgetWorld}
    (hu : ActiveWorld F V φ w y u) (ψ : IntModalFormula ℕ) : Prop :=
  Forces (gF F V φ) (gV F V φ) (.gadget w y hneed u hu) (.inl y) ψ

private theorem gAt_imp_of_step {w : W} {y : Δ} {hneed : NeedsGadget F V φ w y}
    {u : GadgetWorld} {hu : ActiveWorld F V φ w y u} {ant cons : IntModalFormula ℕ}
    (hself : gAt hneed hu ant → gAt hneed hu cons)
    (hedge : ∀ (m : GadgetWorld) (hm : ActiveWorld F V φ w y m),
      gadgetEdge u m → gAt hneed hm (ant.imp cons)) : gAt hneed hu (ant.imp cons) := by
  intro v' hv' hv_ant; cases v' with
  | base _ => exact False.elim hv'
  | gadget _ _ _ v hv =>
    simp only [gadgetExtLe_gadget_gadget] at hv'; rcases hv' with ⟨rfl, rfl, hle⟩
    rcases gadgetLe_eq_or_exists_edge hle with rfl | ⟨m, hume, hmv⟩
    · exact hself hv_ant
    · exact hedge m (activeWorld_of_gadgetEdge hu hume) hume ⟨rfl, rfl, hmv⟩ hv_ant

private theorem gAt_imp_iff_edge {w : W} {y : Δ} {hneed : NeedsGadget F V φ w y}
    {u : GadgetWorld} {hu : ActiveWorld F V φ w y u} {ant cons : IntModalFormula ℕ}
    (hant : ¬ gAt hneed hu ant) :
    gAt hneed hu (ant.imp cons) ↔
      ∀ (m : GadgetWorld) (hm : ActiveWorld F V φ w y m),
        gadgetEdge u m → gAt hneed hm (ant.imp cons) :=
  ⟨fun h _ _ hume ↦ h.mono ((gadgetExtLe_gadget_gadget _ _ _ _ _ _ _ _ _ _).mpr
    ⟨rfl, rfl, gadgetLe_single hume⟩), fun hedge ↦ gAt_imp_of_step (fun h ↦ (hant h).elim) hedge⟩

private theorem gAt_imp_iff_eval {w : W} {y : Δ} {hneed : NeedsGadget F V φ w y}
    {u : GadgetWorld} {hu : ActiveWorld F V φ w y u} {ant cons : IntModalFormula ℕ}
    (hedge : ∀ (m : GadgetWorld) (hm : ActiveWorld F V φ w y m),
      gadgetEdge u m → gAt hneed hm (ant.imp cons)) :
    gAt hneed hu (ant.imp cons) ↔ (gAt hneed hu ant → gAt hneed hu cons) :=
  ⟨fun h hant ↦ h le_rfl hant, fun hself ↦ gAt_imp_of_step hself hedge⟩

private theorem forces_gadget_non_designated
    {w : W} {y : Δ} {hneed : NeedsGadget F V φ w y}
    {u : GadgetWorld} {hu : ActiveWorld F V φ w y u} {z : Δ ⊕ Fin 2}
    (hz : z ∈ (gadgetFrame F V φ).domain (.gadget w y hneed u hu))
    (hne : z ≠ Sum.inl y) {k : ℕ} (hk : 1 ≤ k) (r : ℕ) :
    Forces (gF F V φ) (gV F V φ) (.gadget w y hneed u hu) z (formulaA k r) ∧
      Forces (gF F V φ) (gV F V φ) (.gadget w y hneed u hu) z (formulaB k r) := by
  by_cases h1 : z = Sum.inr 1
  · subst h1
    have hug3' : u = .g3' := by
      rw [gadgetFrame_domain_gadget] at hz
      rcases hz with ⟨_, _, hx⟩ | hextra
      · cases hx
      · cases u with
        | g1 | g2 | g3 | a0 _ | lvl _ _ _ => simp [gadgetExtraPts] at hextra
        | g3' => rfl
        | b0 i => rcases i with ⟨_ | _ | _, hi⟩ <;>
            [simp [gadgetExtraPts] at hextra; simp [gadgetExtraPts] at hextra; omega]
    subst hug3'
    have hg1 : Forces (gF F V φ) (gV F V φ) (.gadget w y hneed .g3' hu) (Sum.inr 1) g1 := by
      rw [g1_def, forces_dia]; exact ⟨Sum.inr 0, by simp [gadgetExtraPts], by simp [gadgetValSet]⟩
    have hg3 : Forces (gF F V φ) (gV F V φ) (.gadget w y hneed .g3' hu) (Sum.inr 1) g3 := by
      rw [g3_def, forces_imp]; intro v' hv' h0; cases v' with
      | base _ => exact False.elim hv'
      | gadget _ _ _ v hv =>
        simp only [gadgetExtLe_gadget_gadget] at hv'; rcases hv' with ⟨rfl, rfl, hle⟩
        rw [gadgetLe_g3'_iff] at hle; subst hle
        simp only [forces_var, gadgetValuation_val_gadget_zero, gadgetValSet] at h0
        rcases h0 with ⟨_, _, h⟩ | h0
        · cases h
        · cases h0
    exact forces_formulaAB_of_forces_level0
      ⟨a0One_def ▸ forces_imp_of_forall_ge fun _ hv' ↦ Or.inl (hg1.mono hv'),
       a0Two_def ▸ forces_imp_of_forall_ge fun _ hv' ↦ Or.inl (hg1.mono hv'),
       b0One_def ▸ forces_imp_of_forall_ge fun _ hv' ↦ Or.inr (hg3.mono hv'),
       b0Two_def ▸ forces_imp_of_forall_ge fun _ hv' ↦ Or.inl (Or.inl (hg1.mono hv'))⟩ hk r
  · have hg2 : Forces (gF F V φ) (gV F V φ) (.gadget w y hneed u hu) z g2 := by
      rw [g2_def, forces_imp]; intro v' hv' hdia
      have hzv' := (gadgetFrame F V φ).domain_mono hv' hz; cases v' with
      | base _ => exact False.elim hv'
      | gadget _ _ _ v hv =>
        simp only [gadgetExtLe_gadget_gadget] at hv'; rcases hv' with ⟨rfl, rfl, _⟩
        rw [forces_dia] at hdia; rcases hdia with ⟨_, _, hz'⟩
        simp only [forces_var, gadgetValuation_val_gadget_zero] at hz'
        rw [forces_var, gadgetValuation_val_gadget_zero]
        rw [gadgetFrame_domain_gadget] at hzv'
        cases v with
        | g1 | a0 _ | lvl _ _ _ => simp [gadgetValSet] at hz'
        | g2 =>
          rcases hzv' with ⟨x, hx, rfl⟩ | he
          · exact Or.inl ⟨x, ⟨hx, fun e ↦ hne (congrArg Sum.inl e)⟩, rfl⟩
          · simp only [gadgetExtraPts] at he; exact Or.inr he
        | b0 i =>
          rcases i with ⟨_ | _ | _, hi⟩
          · rcases hzv' with ⟨x, hx, rfl⟩ | he
            · exact Or.inl ⟨x, ⟨hx, fun e ↦ hne (congrArg Sum.inl e)⟩, rfl⟩
            · simp only [gadgetExtraPts] at he; exact Or.inr he
          · simp [gadgetValSet] at hz'
          · omega
        | g3 => exact hzv'
        | g3' =>
          rcases hzv' with hbase | hextra
          · exact Or.inl hbase
          · simp only [gadgetExtraPts, Set.mem_insert_iff, Set.mem_singleton_iff] at hextra
            rcases hextra with h0 | h1'
            · exact Or.inr h0
            · exact (h1 h1').elim
    exact forces_formulaAB_of_forces_g2 hg2 hk r

private theorem gadget_forces_g1_iff {w : W} {y : Δ} {hneed : NeedsGadget F V φ w y}
    {u : GadgetWorld} {hu : ActiveWorld F V φ w y u} :
    gAt hneed hu g1 ↔ u = .g2 ∨ u = .g3 ∨ u = .g3' ∨ u = .b0 0 := by
  dsimp only [gAt]; rw [g1_def, forces_dia]; constructor
  · rintro ⟨_, _, hz'⟩; simp only [forces_var, gadgetValuation_val_gadget_zero] at hz'
    cases u with
    | g1 | a0 _ | lvl _ _ _ => simp [gadgetValSet] at hz'
    | g2 => exact Or.inl rfl
    | g3 => exact Or.inr (Or.inl rfl)
    | g3' => exact Or.inr (Or.inr (Or.inl rfl))
    | b0 i => rcases i with ⟨_ | _ | _, hi⟩ <;>
        [exact Or.inr (Or.inr (Or.inr rfl)); simp [gadgetValSet] at hz'; omega]
  · intro hu_eq; refine ⟨Sum.inr 0, (gadgetFrame_rel_gadget _ _ _ _ _ _ _ _ _ _).mpr
      ⟨Or.inl ⟨y, hneed.1, rfl⟩, Or.inr (by rcases hu_eq with rfl | rfl | rfl | rfl <;>
        simp [gadgetExtraPts])⟩, (by
          rw [forces_var, gadgetValuation_val_gadget_zero]
          rcases hu_eq with rfl | rfl | rfl | rfl <;> simp [gadgetValSet])⟩

private theorem gadget_not_forces_g2_of_le {w : W} {y : Δ} {hneed : NeedsGadget F V φ w y}
    {u : GadgetWorld} {hu : ActiveWorld F V φ w y u}
    (hle : gadgetLe u .g2 ∨ gadgetLe u (.b0 0)) : ¬ gAt hneed hu g2 := by
  intro hg2; dsimp only [gAt] at hg2; rw [g2_def, forces_imp] at hg2
  have chk : ∀ (t : GadgetWorld) (ht : ActiveWorld F V φ w y t), gadgetLe u t →
      (t = .g2 ∨ t = .b0 0) → False := fun t ht hut hteq ↦ by
    have h0 := hg2 (v := .gadget w y hneed t ht) ⟨rfl, rfl, hut⟩ (by
      rw [← g1_def]
      exact gadget_forces_g1_iff.mpr (hteq.elim Or.inl fun e ↦ Or.inr (Or.inr (Or.inr e))))
    simp only [forces_var, gadgetValuation_val_gadget_zero] at h0
    rcases hteq with rfl | rfl <;>
      [rcases h0 with ⟨x, hx, hxy⟩ | h0; rcases h0 with ⟨x, hx, hxy⟩ | h0] <;>
      first | exact hx.2 (Sum.inl.inj hxy) | cases h0
  rcases hle with h | h <;>
    [exact chk .g2 (by simp) h (Or.inl rfl); exact chk (.b0 0) (by simp) h (Or.inr rfl)]

private theorem gadget_not_forces_g3_of_le {w : W} {y : Δ} {hneed : NeedsGadget F V φ w y}
    {u : GadgetWorld} {hu : ActiveWorld F V φ w y u} (hle : gadgetLe u .g3') :
    ¬ gAt hneed hu g3 := by
  intro hg3; dsimp only [gAt] at hg3; rw [g3_def, forces_imp] at hg3
  have h1 := hg3 (v := .gadget w y hneed .g3' (by simp)) ⟨rfl, rfl, hle⟩
    (by simp only [forces_var, gadgetValuation_val_gadget_zero, gadgetValSet]
        exact Or.inl ⟨y, hneed.1, rfl⟩) le_rfl
    ((gadgetFrame_rel_gadget F V φ w y hneed .g3' (by simp) (.inl y) (Sum.inr 1)).mpr
      ⟨Or.inl ⟨y, hneed.1, rfl⟩, Or.inr (by simp [gadgetExtraPts])⟩)
  simp only [forces_var, gadgetValuation_val_gadget_zero, gadgetValSet] at h1
  rcases h1 with ⟨_, _, h⟩ | h1
  · cases h
  · cases h1

private theorem gadget_forces_g2_of_top {w : W} {y : Δ} {hneed : NeedsGadget F V φ w y}
    {u : GadgetWorld} {hu : ActiveWorld F V φ w y u}
    (htop : u = .g1 ∨ u = .g3 ∨ u = .g3' ∨ u = .a0 0) : gAt hneed hu g2 := by
  dsimp only [gAt]; rw [g2_def, forces_imp]; intro v' hv' hdia; cases v' with
  | base _ => exact False.elim hv'
  | gadget _ _ _ v hv =>
    simp only [gadgetExtLe_gadget_gadget] at hv'; rcases hv' with ⟨rfl, rfl, hle⟩
    rw [← g1_def] at hdia; have hdia' := gadget_forces_g1_iff.mp hdia
    have hvg3 : v = .g3 ∨ v = .g3' := by
      rcases htop with rfl | rfl | rfl | rfl
      · rw [gadgetLe_g1_iff] at hle; subst hle; simp at hdia'
      · exact gadgetLe_g3_iff.mp hle
      · rw [gadgetLe_g3'_iff] at hle; exact Or.inr hle
      · rcases gadgetLe_a0_zero_iff.mp hle with rfl | rfl | rfl | rfl <;>
          [simp at hdia'; simp at hdia'; exact Or.inl rfl; exact Or.inr rfl]
    rcases hvg3 with rfl | rfl <;> exact Or.inl ⟨y, hneed.1, rfl⟩

private theorem gadget_forces_g3_of_top {w : W} {y : Δ} {hneed : NeedsGadget F V φ w y}
    {u : GadgetWorld} {hu : ActiveWorld F V φ w y u}
    (htop : u = .g1 ∨ u = .g2 ∨ u = .a0 1) : gAt hneed hu g3 := by
  dsimp only [gAt]; rw [g3_def, forces_imp]; intro v' hv' h0; cases v' with
  | base _ => exact False.elim hv'
  | gadget _ _ _ v hv =>
    simp only [gadgetExtLe_gadget_gadget] at hv'; rcases hv' with ⟨rfl, rfl, hle⟩
    simp only [forces_var, gadgetValuation_val_gadget_zero] at h0
    have hvc : v = .g1 ∨ v = .g2 ∨ v = .a0 1 := by
      rcases htop with rfl | rfl | rfl
      · exact Or.inl (gadgetLe_g1_iff.mp hle)
      · exact Or.inr (Or.inl (gadgetLe_g2_iff.mp hle))
      · rcases gadgetLe_a0_one_iff.mp hle with rfl | rfl | rfl <;> simp
    rcases hvc with rfl | rfl | rfl
    · simp [gadgetValSet] at h0
    · simp only [gadgetValSet, Set.mem_union, Set.mem_image, Set.mem_sdiff,
        Set.mem_singleton_iff] at h0
      rcases h0 with ⟨_, ⟨_, hne⟩, hxy⟩ | h0
      · exact (hne (Sum.inl.inj hxy)).elim
      · cases h0
    · simp [gadgetValSet] at h0

private theorem gadget_forces_g123_of_rank_lt_three
    {w : W} {y : Δ} {hneed : NeedsGadget F V φ w y}
    {u : GadgetWorld} (hu : ActiveWorld F V φ w y u) (hrk : gadgetRank u < 3) :
    (gAt hneed hu g1 ↔ u = .g2 ∨ u = .g3 ∨ u = .g3' ∨ u = .b0 0) ∧
    (gAt hneed hu g2 ↔ u = .g1 ∨ u = .g3 ∨ u = .g3' ∨ u = .a0 0) ∧
    (gAt hneed hu g3 ↔ u = .g1 ∨ u = .g2 ∨ u = .a0 1) := by
  refine ⟨gadget_forces_g1_iff, ?_, ?_⟩
  · cases u with
    | g1 | g3 | g3' => simp [gadget_forces_g2_of_top]
    | g2 => simp [gadget_not_forces_g2_of_le (Or.inl (gadgetLe_refl _))]
    | lvl _ _ _ => simp only [activeWorld_lvl, gadgetRank_lvl] at hu hrk; omega
    | a0 i => rcases i with ⟨_ | _ | _, hi⟩ <;> [simp [gadget_forces_g2_of_top];
        simp [gadget_not_forces_g2_of_le (Or.inl (gadgetLe_a0_one_iff.mpr (by simp)))]; omega]
    | b0 i => rcases i with ⟨_ | _ | _, hi⟩ <;>
        [simp [gadget_not_forces_g2_of_le (Or.inr (gadgetLe_refl _))];
         simp [gadget_not_forces_g2_of_le (Or.inl (gadgetLe_b0_one_iff.mpr (by simp)))]; omega]
  · cases u with
    | g1 | g2 => simp [gadget_forces_g3_of_top]
    | g3 => simp [gadget_not_forces_g3_of_le (gadgetLe_g3_iff.mpr (Or.inr rfl))]
    | g3' => simp [gadget_not_forces_g3_of_le (gadgetLe_refl _)]
    | lvl _ _ _ => simp only [activeWorld_lvl, gadgetRank_lvl] at hu hrk; omega
    | a0 i => rcases i with ⟨_ | _ | _, hi⟩ <;>
        [simp [gadget_not_forces_g3_of_le (gadgetLe_a0_zero_iff.mpr (by simp))];
         simp [gadget_forces_g3_of_top]; omega]
    | b0 i => rcases i with ⟨_ | _ | _, hi⟩ <;>
        [simp [gadget_not_forces_g3_of_le (gadgetLe_b0_zero_iff.mpr (by simp))];
         simp [gadget_not_forces_g3_of_le (gadgetLe_b0_one_iff.mpr (by simp))]; omega]

private theorem gadget_forces_level0_of_rank_lt_three
    {w : W} {y : Δ} {hneed : NeedsGadget F V φ w y}
    {u : GadgetWorld} (hu : ActiveWorld F V φ w y u) (hrk : gadgetRank u < 3) :
    (gAt hneed hu a0One ↔ u ≠ .a0 0) ∧ (gAt hneed hu a0Two ↔ u ≠ .a0 1) ∧
    (gAt hneed hu b0One ↔ u ≠ .b0 0) ∧ (gAt hneed hu b0Two ↔ u ≠ .b0 1) := by
  have hg123 : ∀ {v : GadgetWorld} (hv : ActiveWorld F V φ w y v) (hrkv : gadgetRank v < 3),
      (v ≠ .a0 0 → gAt hneed hv g2 → gAt hneed hv (g1.or g3)) ∧
      (v ≠ .a0 1 → gAt hneed hv g3 → gAt hneed hv (g1.or g2)) ∧
      (v ≠ .b0 0 → gAt hneed hv g1 → gAt hneed hv (g2.or g3)) ∧
      (v ≠ .b0 1 → gAt hneed hv ((g1.or g2).or g3)) := by
    intro v hv hrkv; have h := gadget_forces_g123_of_rank_lt_three (hneed := hneed) hv hrkv
    simp only [gAt, forces_or] at *; rw [h.1, h.2.1, h.2.2]; cases v with
    | g1 | g2 | g3 | g3' => simp
    | lvl _ _ _ => simp only [activeWorld_lvl, gadgetRank_lvl] at hv hrkv; omega
    | a0 i => rcases i with ⟨_ | _ | _, hi⟩ <;> [simp; simp; omega]
    | b0 i => rcases i with ⟨_ | _ | _, hi⟩ <;> [simp; simp; omega]
  have hno_reach : ∀ {v : GadgetWorld}, gadgetLe u v →
      (u ≠ .a0 0 → v ≠ .a0 0) ∧ (u ≠ .a0 1 → v ≠ .a0 1) ∧
      (u ≠ .b0 0 → v ≠ .b0 0) ∧ (u ≠ .b0 1 → v ≠ .b0 1) := by
    intro v hle; refine ⟨?_, ?_, ?_, ?_⟩
    all_goals
      intro hne rfl; rcases gadgetLe_eq_or_exists_edge hle with rfl | ⟨m, hm, hmv⟩
      · exact hne rfl
      · have hle_m := gadgetRank_le_of_gadgetLe hmv; have hlt_u := gadgetRank_lt_of_gadgetEdge hm
        simp only [gadgetRank_a0, gadgetRank_b0] at hle_m; omega
  have himp : ∀ {target : GadgetWorld} {ant cons : IntModalFormula ℕ},
      (∀ {v : GadgetWorld} (hv : ActiveWorld F V φ w y v), gadgetRank v < 3 → v ≠ target →
        gAt hneed hv ant → gAt hneed hv cons) →
      (u = target → gAt hneed hu ant ∧ ¬ gAt hneed hu cons) →
      (u ≠ target → ∀ {v : GadgetWorld}, gadgetLe u v → v ≠ target) →
      (gAt hneed hu (ant.imp cons) ↔ u ≠ target) := fun hstep hfail hreach ↦
    ⟨fun h hu_eq ↦ (hfail hu_eq).2 (h le_rfl (hfail hu_eq).1), fun hne v' hv' hant ↦ by
      cases v' with
      | base _ => exact False.elim hv'
      | gadget _ _ _ v hv => simp only [gadgetExtLe_gadget_gadget] at hv'
                             rcases hv' with ⟨rfl, rfl, hle⟩; exact hstep hv
                               (lt_of_le_of_lt (gadgetRank_le_of_gadgetLe hle) hrk)
                               (hreach hne hle) hant⟩
  have h123 := gadget_forces_g123_of_rank_lt_three (hneed := hneed) hu hrk
  dsimp only [gAt] at h123
  have ha1 : gAt hneed hu a0One ↔ u ≠ .a0 0 := a0One_def ▸ himp (fun hv hk ↦ (hg123 hv hk).1)
    (fun h ↦ ⟨h123.2.1.mpr (by simp [h]), fun hd ↦ by
      rcases hd with hg | hg <;> [rw [h123.1, h] at hg; rw [h123.2.2, h] at hg] <;> simp at *⟩)
    (fun hne _ hle ↦ (hno_reach hle).1 hne)
  have ha2 : gAt hneed hu a0Two ↔ u ≠ .a0 1 := a0Two_def ▸ himp (fun hv hk ↦ (hg123 hv hk).2.1)
    (fun h ↦ ⟨h123.2.2.mpr (by simp [h]), fun hd ↦ by
      rcases hd with hg | hg <;> [rw [h123.1, h] at hg; rw [h123.2.1, h] at hg] <;> simp at *⟩)
    (fun hne _ hle ↦ (hno_reach hle).2.1 hne)
  have hb1 : gAt hneed hu b0One ↔ u ≠ .b0 0 := b0One_def ▸ himp (fun hv hk ↦ (hg123 hv hk).2.2.1)
    (fun h ↦ ⟨h123.1.mpr (by simp [h]), fun hd ↦ by
      rcases hd with hg | hg <;> [rw [h123.2.1, h] at hg; rw [h123.2.2, h] at hg] <;> simp at *⟩)
    (fun hne _ hle ↦ (hno_reach hle).2.2.1 hne)
  have hb2 : gAt hneed hu b0Two ↔ u ≠ .b0 1 := b0Two_def ▸ himp
    (fun hv hk hne _ ↦ (hg123 hv hk).2.2.2 hne) (fun h ↦
      ⟨⟨⟨ha1.mpr (by simp [h]), ha2.mpr (by simp [h])⟩, hb1.mpr (by simp [h])⟩, fun hd ↦ by
        rcases hd with (hg | hg) | hg <;> [rw [h123.1, h] at hg; rw [h123.2.1, h] at hg;
          rw [h123.2.2, h] at hg] <;> simp at hg⟩) (fun hne _ hle ↦ (hno_reach hle).2.2.2 hne)
  exact ⟨ha1, ha2, hb1, hb2⟩

private theorem gadget_forces_level1_of_rank_lt_three
    {w : W} {y : Δ} {hneed : NeedsGadget F V φ w y}
    {u : GadgetWorld} (hu : ActiveWorld F V φ w y u) (hrk : gadgetRank u < 3)
    {r : ℕ} (hr1 : 1 ≤ r) (hr3 : r ≤ 3) :
    gAt hneed hu (formulaA 1 r) ∧ gAt hneed hu (formulaB 1 r) := by
  have hpair : ∀ (ant c₁ c₂ : IntModalFormula ℕ) (f : IntModalFormula ℕ),
      f = ant.imp (c₁.or c₂) →
      (∀ (v : GadgetWorld) (hv : ActiveWorld F V φ w y v) (_hk : gadgetRank v < 3),
        (gAt hneed hv a0One ↔ v ≠ .a0 0) ∧ (gAt hneed hv a0Two ↔ v ≠ .a0 1) ∧
          (gAt hneed hv b0One ↔ v ≠ .b0 0) ∧ (gAt hneed hv b0Two ↔ v ≠ .b0 1) →
        gAt hneed hv c₁ ∨ gAt hneed hv c₂) → gAt hneed hu f := by
    intro ant c₁ c₂ f hEq hdisj
    rw [hEq]; dsimp only [gAt]; refine forces_imp_of_forall_ge fun v' hv' ↦ ?_
    cases v' with
    | base _ => exact False.elim hv'
    | gadget _ _ _ v hv =>
      simp only [gadgetExtLe_gadget_gadget] at hv'; rcases hv' with ⟨rfl, rfl, hle⟩
      have hlt := lt_of_le_of_lt (gadgetRank_le_of_gadgetLe hle) hrk
      exact hdisj v hv hlt (gadget_forces_level0_of_rank_lt_three (hneed := hneed) hv hlt)
  rcases (by omega : r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl <;> refine ⟨?_, ?_⟩
  · exact hpair _ _ _ _ (formulaA_one_one ▸ a1One_def) fun v _ _ h0 ↦
      (em (v = .b0 0)).elim (fun e ↦ Or.inr (h0.2.2.2.mpr (by simp [e]))) (Or.inl ∘ h0.2.2.1.mpr)
  · exact hpair _ _ _ _ (formulaB_one_one ▸ b1One_def) fun v _ _ h0 ↦
      (em (v = .a0 0)).elim (fun e ↦ Or.inr (h0.2.2.2.mpr (by simp [e]))) (Or.inl ∘ h0.1.mpr)
  · exact hpair _ _ _ _ (formulaA_one_two ▸ a1Two_def) fun v _ _ h0 ↦
      (em (v = .a0 1)).elim (fun e ↦ Or.inr (h0.2.2.2.mpr (by simp [e]))) (Or.inl ∘ h0.2.1.mpr)
  · exact hpair _ _ _ _ (formulaB_one_two ▸ b1Two_def) fun v _ _ h0 ↦
      (em (v = .a0 0)).elim (fun e ↦ Or.inr (h0.2.2.1.mpr (by simp [e]))) (Or.inl ∘ h0.1.mpr)
  · exact hpair _ _ _ _ (formulaA_one_three ▸ a1Three_def) fun v _ _ h0 ↦
      (em (v = .a0 1)).elim (fun e ↦ Or.inr (h0.2.2.1.mpr (by simp [e]))) (Or.inl ∘ h0.2.1.mpr)
  · exact hpair _ _ _ _ (formulaB_one_three ▸ b1Three_def) fun v _ _ h0 ↦
      (em (v = .a0 0)).elim (fun e ↦ Or.inr (h0.2.1.mpr (by simp [e]))) (Or.inl ∘ h0.1.mpr)

private theorem gadget_forces_level1 {w : W} {y : Δ} {hneed : NeedsGadget F V φ w y}
    {isA₀ : Bool} {r₀ : ℕ} (hu : ActiveWorld F V φ w y (.lvl 1 isA₀ r₀))
    {r : ℕ} (hr1 : 1 ≤ r) (hr3 : r ≤ 3) :
    (gAt hneed hu (formulaA 1 r) ↔ ¬ (isA₀ = true ∧ r₀ = r)) ∧
    (gAt hneed hu (formulaB 1 r) ↔ ¬ (isA₀ = false ∧ r₀ = r)) := by
  have hr₀1 : 1 ≤ r₀ := ((activeWorld_lvl _ _ _ _ _ _ _ _).mp hu).2.1
  have hr₀3 : r₀ ≤ 3 := by
    simpa [levelCount_one] using ((activeWorld_lvl _ _ _ _ _ _ _ _).mp hu).2.2.1
  have hle_g23 := gadgetLe_lvl_one_g2_g3' isA₀ hr₀1 hr₀3
  have hng1 : ¬ gAt hneed hu g1 := by simp [gadget_forces_g1_iff]
  have hng2 : ¬ gAt hneed hu g2 := gadget_not_forces_g2_of_le (Or.inl hle_g23.1)
  have hng3 : ¬ gAt hneed hu g3 := gadget_not_forces_g3_of_le hle_g23.2
  have hl0 : ∀ {ant cons : IntModalFormula ℕ} {t : GadgetWorld}, ¬ gAt hneed hu ant →
      (∀ {m : GadgetWorld} (hm : ActiveWorld F V φ w y m), gadgetRank m < 3 →
        (gAt hneed hm (ant.imp cons) ↔ m ≠ t)) →
      (gAt hneed hu (ant.imp cons) ↔ ∀ m, gadgetEdge (.lvl 1 isA₀ r₀) m → m ≠ t) := fun hn hmi ↦ by
    rw [gAt_imp_iff_edge hn]; refine ⟨fun h m he ↦ (hmi (activeWorld_of_gadgetEdge hu he)
      (lt_of_lt_of_le (gadgetRank_lt_of_gadgetEdge he) (by simp))).mp (h m _ he), fun h m hm he ↦
      (hmi hm (lt_of_lt_of_le (gadgetRank_lt_of_gadgetEdge he) (by simp))).mpr (h m he)⟩
  have ha01_iff : gAt hneed hu a0One ↔ ∀ m, gadgetEdge (.lvl 1 isA₀ r₀) m → m ≠ .a0 0 := a0One_def ▸
    hl0 hng2 fun hm hk ↦ (gadget_forces_level0_of_rank_lt_three (hneed := hneed) hm hk).1
  have ha02_iff : gAt hneed hu a0Two ↔ ∀ m, gadgetEdge (.lvl 1 isA₀ r₀) m → m ≠ .a0 1 := a0Two_def ▸
    hl0 hng3 fun hm hk ↦ (gadget_forces_level0_of_rank_lt_three (hneed := hneed) hm hk).2.1
  have hb01_iff : gAt hneed hu b0One ↔ ∀ m, gadgetEdge (.lvl 1 isA₀ r₀) m → m ≠ .b0 0 := b0One_def ▸
    hl0 hng1 fun hm hk ↦ (gadget_forces_level0_of_rank_lt_three (hneed := hneed) hm hk).2.2.1
  have hb02_iff : gAt hneed hu b0Two ↔ ∀ m, gadgetEdge (.lvl 1 isA₀ r₀) m → m ≠ .b0 1 := by
    have hn : ¬ gAt hneed hu ((a0One.and a0Two).and b0One) := by
      intro ⟨⟨h1, h2⟩, h3⟩; dsimp only [gAt] at ha01_iff ha02_iff hb01_iff
      rw [ha01_iff] at h1; rw [ha02_iff] at h2; rw [hb01_iff] at h3
      cases isA₀ <;> rcases (by omega : r₀ = 1 ∨ r₀ = 2 ∨ r₀ = 3) with rfl | rfl | rfl <;>
        first | exact h1 (.a0 0) (Or.inl rfl) rfl | exact h2 (.a0 1) (Or.inl rfl) rfl |
          exact h3 (.b0 0) (Or.inl rfl) rfl
    exact b0Two_def ▸ hl0 hn fun hm hk ↦
      (gadget_forces_level0_of_rank_lt_three (hneed := hneed) hm hk).2.2.2
  have heval : (gAt hneed hu a0One ↔ isA₀ = true) ∧
      (gAt hneed hu a0Two ↔ (isA₀ = true ∧ r₀ = 1) ∨ (isA₀ = false ∧ r₀ ≠ 3)) ∧
      (gAt hneed hu b0One ↔ (isA₀ = true ∧ r₀ = 2) ∨ (isA₀ = false ∧ r₀ ≠ 2)) ∧
      (gAt hneed hu b0Two ↔ (isA₀ = true ∧ r₀ = 3) ∨ (isA₀ = false ∧ r₀ ≠ 1)) := by
    rw [ha01_iff, ha02_iff, hb01_iff, hb02_iff]
    cases isA₀ <;> rcases (by omega : r₀ = 1 ∨ r₀ = 2 ∨ r₀ = 3) with rfl | rfl | rfl <;>
      refine ⟨?_, ?_, ?_, ?_⟩ <;> first
      | exact ⟨fun h ↦ False.elim (h _ (Or.inl rfl) rfl), by simp⟩
      | exact ⟨fun h ↦ False.elim (h _ (Or.inr rfl) rfl), by simp⟩
      | exact ⟨fun _ ↦ by simp, fun _ m hm ↦ by rcases hm with rfl | rfl <;> decide⟩
  have hedge_lvl1 : ∀ r', 1 ≤ r' → r' ≤ 3 →
      ∀ m (hm : ActiveWorld F V φ w y m), gadgetEdge (.lvl 1 isA₀ r₀) m →
        gAt hneed hm (formulaA 1 r') ∧ gAt hneed hm (formulaB 1 r') :=
    fun r' hr'1 hr'3 m hm hedge ↦ gadget_forces_level1_of_rank_lt_three (hneed := hneed) hm
      (lt_of_lt_of_le (gadgetRank_lt_of_gadgetEdge hedge) (by simp)) hr'1 hr'3
  have hrc₀ : r₀ = 1 ∨ r₀ = 2 ∨ r₀ = 3 := by omega
  have he1 := heval.1; have he2 := heval.2.1; have he3 := heval.2.2.1; have he4 := heval.2.2.2
  dsimp only [gAt] at he1 he2 he3 he4
  have hl1s : ∀ {a₁ a₂ c₁ c₂ : IntModalFormula ℕ} (f : IntModalFormula ℕ) (P : Prop),
      f = (a₁.and a₂).imp (c₁.or c₂) →
      (∀ m (hm : ActiveWorld F V φ w y m), gadgetEdge (.lvl 1 isA₀ r₀) m → gAt hneed hm f) →
      ((Forces (gF F V φ) (gV F V φ) (.gadget w y hneed (.lvl 1 isA₀ r₀) hu) (.inl y) a₁ ∧
        Forces (gF F V φ) (gV F V φ) (.gadget w y hneed (.lvl 1 isA₀ r₀) hu) (.inl y) a₂ →
        Forces (gF F V φ) (gV F V φ) (.gadget w y hneed (.lvl 1 isA₀ r₀) hu) (.inl y) c₁ ∨
        Forces (gF F V φ) (gV F V φ) (.gadget w y hneed (.lvl 1 isA₀ r₀) hu) (.inl y) c₂) ↔ P) →
      (gAt hneed hu f ↔ P) := fun f P hEq hedge heq ↦ by
    rw [hEq, gAt_imp_iff_eval fun m hm h ↦ by simpa [← hEq] using hedge m hm h]
    simpa only [gAt, forces_and, forces_or] using heq
  rcases (by omega : r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl
  · refine ⟨formulaA_one_one ▸ hl1s _ _ a1One_def
        (fun m hm h ↦ formulaA_one_one ▸ (hedge_lvl1 1 le_rfl (by decide) m hm h).1) ?_,
      formulaB_one_one ▸ hl1s _ _ b1One_def
        (fun m hm h ↦ formulaB_one_one ▸ (hedge_lvl1 1 le_rfl (by decide) m hm h).2) ?_⟩ <;>
      (simp only [he1, he2, he3, he4]; cases isA₀ <;> rcases hrc₀ with rfl | rfl | rfl <;> simp)
  · refine ⟨formulaA_one_two ▸ hl1s _ _ a1Two_def (fun m hm h ↦ formulaA_one_two ▸
        (hedge_lvl1 2 (by decide) (by decide) m hm h).1) ?_,
      formulaB_one_two ▸ hl1s _ _ b1Two_def (fun m hm h ↦ formulaB_one_two ▸
        (hedge_lvl1 2 (by decide) (by decide) m hm h).2) ?_⟩ <;>
      (simp only [he1, he2, he3, he4]; cases isA₀ <;> rcases hrc₀ with rfl | rfl | rfl <;> simp)
  · refine ⟨formulaA_one_three ▸ hl1s _ _ a1Three_def (fun m hm h ↦ formulaA_one_three ▸
        (hedge_lvl1 3 (by decide) (by decide) m hm h).1) ?_,
      formulaB_one_three ▸ hl1s _ _ b1Three_def (fun m hm h ↦ formulaB_one_three ▸
        (hedge_lvl1 3 (by decide) (by decide) m hm h).2) ?_⟩ <;>
      (simp only [he1, he2, he3, he4]; cases isA₀ <;> rcases hrc₀ with rfl | rfl | rfl <;> simp)

private theorem gadget_forces_level_part1 {w : W} {y : Δ} {hneed : NeedsGadget F V φ w y}
    (m : ℕ)
    (hih1 : ∀ (u : GadgetWorld) (hu : ActiveWorld F V φ w y u), gadgetRank u < m + 3 →
      ∀ r, 1 ≤ r → r ≤ levelCount (m + 1) →
        gAt hneed hu (formulaA (m + 1) r) ∧ gAt hneed hu (formulaB (m + 1) r))
    (hih2 : ∀ (isA₀ : Bool) (r₀ : ℕ) (hu : ActiveWorld F V φ w y (.lvl (m + 1) isA₀ r₀))
      (r : ℕ), 1 ≤ r → r ≤ levelCount (m + 1) →
      (gAt hneed hu (formulaA (m + 1) r) ↔ ¬ (isA₀ = true ∧ r₀ = r)) ∧
      (gAt hneed hu (formulaB (m + 1) r) ↔ ¬ (isA₀ = false ∧ r₀ = r))) :
    ∀ (u : GadgetWorld) (hu : ActiveWorld F V φ w y u), gadgetRank u < m + 4 →
      ∀ r, 1 ≤ r → r ≤ levelCount (m + 2) →
        gAt hneed hu (formulaA (m + 2) r) ∧ gAt hneed hu (formulaB (m + 2) r) := by
  intro u hu hrk r hr1 hr_le; have h2 := two_le_levelCount (m + 1)
  have hdec_lo := gridDecode_bounds hr1
  have hdec_hi := gridDecode_le_of_le_sq hr1 h2 (levelCount_add_two m ▸ hr_le)
  set i := (gridDecode r).1; set j := (gridDecode r).2
  have hcons : ∀ ⦃v' : GadgetExt F V φ⦄, .gadget w y hneed u hu ≤ v' →
      (Forces (gF F V φ) (gV F V φ) v' (.inl y) (formulaB (m + 1) 1) ∨
        Forces (gF F V φ) (gV F V φ) v' (.inl y) (formulaA (m + 1) i) ∨
        Forces (gF F V φ) (gV F V φ) v' (.inl y) (formulaB (m + 1) j)) ∧
      (Forces (gF F V φ) (gV F V φ) v' (.inl y) (formulaA (m + 1) 1) ∨
        Forces (gF F V φ) (gV F V φ) v' (.inl y) (formulaA (m + 1) i) ∨
        Forces (gF F V φ) (gV F V φ) v' (.inl y) (formulaB (m + 1) j)) := by
    intro v' hv'; cases v' with
    | base _ => exact False.elim hv'
    | gadget _ _ _ v hv =>
      simp only [gadgetExtLe_gadget_gadget] at hv'; rcases hv' with ⟨rfl, rfl, hle⟩
      have hrkv := Nat.lt_succ_iff.mp (lt_of_le_of_lt (gadgetRank_le_of_gadgetLe hle) hrk)
      rcases Nat.lt_or_eq_of_le hrkv with hlt | heq
      · have hAB := hih1 v hv hlt i (by omega) hdec_hi.1
        exact ⟨Or.inr (Or.inl hAB.1), Or.inr (Or.inl hAB.1)⟩
      · cases v with
        | g1 | g2 | g3 | g3' | a0 _ | b0 _ => simp at heq
        | lvl k₁ isA₁ r₁ =>
          simp only [gadgetRank_lvl] at heq; have hk₁ : k₁ = m + 1 := by omega
          subst hk₁; cases isA₁
          · exact ⟨Or.inr (Or.inl ((hih2 false r₁ hv i (by omega) hdec_hi.1).1.mpr (by simp))),
              Or.inl ((hih2 false r₁ hv 1 le_rfl (by omega)).1.mpr (by simp))⟩
          · exact ⟨Or.inl ((hih2 true r₁ hv 1 le_rfl (by omega)).2.mpr (by simp)),
              Or.inr (Or.inr ((hih2 true r₁ hv j (by omega) hdec_hi.2).2.mpr (by simp)))⟩
  exact ⟨formulaA_add_two m r ▸ forces_imp_of_forall_ge fun _ hv' ↦ (hcons hv').1,
    formulaB_add_two m r ▸ forces_imp_of_forall_ge fun _ hv' ↦ (hcons hv').2⟩

private theorem gadget_forces_level_prev_ant {w : W} {y : Δ} {hneed : NeedsGadget F V φ w y}
    (m : ℕ) (hm_le : m + 2 ≤ targetLevel φ)
    {isA₀ : Bool} {r₀ : ℕ} (hu : ActiveWorld F V φ w y (.lvl (m + 2) isA₀ r₀))
    (hprev : ∀ (m' : ℕ), m = m' + 1 → ∀ (isA₁ : Bool)
      (hu₁ : ActiveWorld F V φ w y (.lvl (m' + 1) isA₁ 1)),
      ¬ gAt hneed hu₁ (if isA₁ then formulaA (m' + 1) 1 else formulaB (m' + 1) 1)) :
    ∀ t, 1 ≤ t → t ≤ levelCount (m + 1) →
      (∃ ant cons, formulaA (m + 1) t = ant.imp cons ∧ ¬ gAt hneed hu ant) ∧
      (∃ ant cons, formulaB (m + 1) t = ant.imp cons ∧ ¬ gAt hneed hu ant) := by
  have hr₀1 : 1 ≤ r₀ := ((activeWorld_lvl _ _ _ _ _ _ _ _).mp hu).2.1
  have hr₀_le : r₀ ≤ levelCount (m + 2) := ((activeWorld_lvl _ _ _ _ _ _ _ _).mp hu).2.2.1
  intro t ht1 ht_le; rcases m with _ | m'
  · have hr := gadgetLe_lvl_two_a0_b0 isA₀ hr₀1 (by simpa [levelCount_two] using hr₀_le)
    have hna : ∀ {v : GadgetWorld} {f : IntModalFormula ℕ}, ActiveWorld F V φ w y v →
        gadgetLe (.lvl 2 isA₀ r₀) v →
        (∀ hv : ActiveWorld F V φ w y v, gAt hneed hv f → False) → ¬ gAt hneed hu f :=
      fun hv hle hf h ↦ hf hv (h.mono
        ((gadgetExtLe_gadget_gadget _ _ _ _ _ _ _ _ _ _).mpr ⟨rfl, rfl, hle⟩))
    have hl0 := fun {v : GadgetWorld} (hv : ActiveWorld F V φ w y v) (hk : gadgetRank v < 3) ↦
      gadget_forces_level0_of_rank_lt_three (hneed := hneed) hv hk
    have hna01 : ¬ gAt hneed hu a0One :=
      hna (by simp) hr.1 fun hv h ↦ ((hl0 hv (by simp)).1.mp h) rfl
    have hna02 : ¬ gAt hneed hu a0Two :=
      hna (by simp) hr.2.1 fun hv h ↦ ((hl0 hv (by simp)).2.1.mp h) rfl
    have hnb02 : ¬ gAt hneed hu b0Two :=
      hna (by simp) hr.2.2 fun hv h ↦ ((hl0 hv (by simp)).2.2.2.mp h) rfl
    rw [Nat.zero_add, levelCount_one] at ht_le
    rcases (by omega : t = 1 ∨ t = 2 ∨ t = 3) with rfl | rfl | rfl
    · exact ⟨⟨_, _, a1One_def, fun h ↦ hna01 h.1⟩, ⟨_, _, b1One_def, fun h ↦ hna02 h.1⟩⟩
    · exact ⟨⟨_, _, a1Two_def, fun h ↦ hna01 h.1⟩, ⟨_, _, b1Two_def, fun h ↦ hna02 h.1⟩⟩
    · exact ⟨⟨_, _, a1Three_def, fun h ↦ hna01 h.1⟩, ⟨_, _, b1Three_def, fun h ↦ hnb02 h.2⟩⟩
  · have hr := gadgetLe_lvl_add_three_one (k := m') isA₀ hr₀1
    have h2' := two_le_levelCount (m' + 1)
    exact ⟨⟨_, _, formulaA_add_two m' t, fun h ↦ hprev m' rfl true
        ⟨by omega, le_rfl, by omega, Or.inl (by omega)⟩
        (h.mono ((gadgetExtLe_gadget_gadget _ _ _ _ _ _ _ _ _ _).mpr ⟨rfl, rfl, hr.1⟩))⟩,
      ⟨_, _, formulaB_add_two m' t, fun h ↦ hprev m' rfl false
        ⟨by omega, le_rfl, by omega, Or.inl (by omega)⟩
        (h.mono ((gadgetExtLe_gadget_gadget _ _ _ _ _ _ _ _ _ _).mpr ⟨rfl, rfl, hr.2⟩))⟩⟩

private theorem gadget_forces_level_prev_iff {w : W} {y : Δ} {hneed : NeedsGadget F V φ w y}
    (m : ℕ) (hm_le : m + 2 ≤ targetLevel φ)
    {isA₀ : Bool} {r₀ : ℕ} (hu : ActiveWorld F V φ w y (.lvl (m + 2) isA₀ r₀))
    (hih2 : ∀ (isA₁ : Bool) (r₁ : ℕ) (hu₁ : ActiveWorld F V φ w y (.lvl (m + 1) isA₁ r₁))
      (r : ℕ), 1 ≤ r → r ≤ levelCount (m + 1) →
      (gAt hneed hu₁ (formulaA (m + 1) r) ↔ ¬ (isA₁ = true ∧ r₁ = r)) ∧
      (gAt hneed hu₁ (formulaB (m + 1) r) ↔ ¬ (isA₁ = false ∧ r₁ = r)))
    (hprev_ant : ∀ t, 1 ≤ t → t ≤ levelCount (m + 1) →
      (∃ ant cons, formulaA (m + 1) t = ant.imp cons ∧ ¬ gAt hneed hu ant) ∧
      (∃ ant cons, formulaB (m + 1) t = ant.imp cons ∧ ¬ gAt hneed hu ant)) :
    ∀ t, 1 ≤ t → t ≤ levelCount (m + 1) →
      (gAt hneed hu (formulaA (m + 1) t) ↔ ¬ (isA₀ = false ∧ t = 1) ∧ t ≠ (gridDecode r₀).1) ∧
      (gAt hneed hu (formulaB (m + 1) t) ↔ ¬ (isA₀ = true ∧ t = 1) ∧ t ≠ (gridDecode r₀).2) := by
  have hr₀1 : 1 ≤ r₀ := ((activeWorld_lvl _ _ _ _ _ _ _ _).mp hu).2.1
  have hr₀_le : r₀ ≤ levelCount (m + 2) := ((activeWorld_lvl _ _ _ _ _ _ _ _).mp hu).2.2.1
  have hdec₀_lo := gridDecode_bounds hr₀1
  have hdec₀_hi := gridDecode_le_of_le_sq hr₀1 (two_le_levelCount (m + 1))
    (levelCount_add_two m ▸ hr₀_le)
  set i₀ := (gridDecode r₀).1; set j₀ := (gridDecode r₀).2
  intro t ht1 ht_le
  obtain ⟨⟨antA, consA, hEqA, hnA⟩, ⟨antB, consB, hEqB, hnB⟩⟩ := hprev_ant t ht1 ht_le
  have hm1 : ActiveWorld F V φ w y (.lvl (m + 1) (!isA₀) 1) :=
    ⟨by omega, le_rfl, by omega, Or.inl (by omega)⟩
  have hmi : ActiveWorld F V φ w y (.lvl (m + 1) true i₀) :=
    ⟨by omega, by omega, hdec₀_hi.1, Or.inl (by omega)⟩
  have hmj : ActiveWorld F V φ w y (.lvl (m + 1) false j₀) :=
    ⟨by omega, by omega, hdec₀_hi.2, Or.inl (by omega)⟩
  refine ⟨?_, ?_⟩
  · rw [hEqA, gAt_imp_iff_edge hnA]; simp only [← hEqA]
    refine ⟨fun hedge ↦ ?_, fun ⟨h1, h2⟩ m₀ hm₀ hedge ↦ ?_⟩
    · have h2 := (hih2 true i₀ hmi t ht1 ht_le).1.mp (hedge _ hmi (Or.inr (Or.inl rfl)))
      cases isA₀
      · have h1 := (hih2 true 1 hm1 t ht1 ht_le).1.mp (hedge _ hm1 (Or.inl rfl))
        exact ⟨fun h ↦ h1 ⟨rfl, h.2.symm⟩, fun h ↦ h2 ⟨rfl, h.symm⟩⟩
      · exact ⟨fun ⟨hf, _⟩ ↦ Bool.noConfusion hf, fun h ↦ h2 ⟨rfl, h.symm⟩⟩
    · rw [gadgetEdge_lvl_add_two] at hedge; rcases hedge with rfl | rfl | rfl
      · refine (hih2 (!isA₀) 1 hm₀ t ht1 ht_le).1.mpr ?_; cases isA₀ <;>
          [exact fun ⟨_, e⟩ ↦ h1 ⟨rfl, e.symm⟩; exact fun ⟨h, _⟩ ↦ Bool.noConfusion h]
      · exact (hih2 true i₀ hm₀ t ht1 ht_le).1.mpr fun ⟨_, e⟩ ↦ h2 e.symm
      · exact (hih2 false j₀ hm₀ t ht1 ht_le).1.mpr fun ⟨h, _⟩ ↦ by cases h
  · rw [hEqB, gAt_imp_iff_edge hnB]; simp only [← hEqB]
    refine ⟨fun hedge ↦ ?_, fun ⟨h1, h2⟩ m₀ hm₀ hedge ↦ ?_⟩
    · have h2 := (hih2 false j₀ hmj t ht1 ht_le).2.mp (hedge _ hmj (Or.inr (Or.inr rfl)))
      cases isA₀
      · exact ⟨fun ⟨hf, _⟩ ↦ Bool.noConfusion hf, fun h ↦ h2 ⟨rfl, h.symm⟩⟩
      · have h1 := (hih2 false 1 hm1 t ht1 ht_le).2.mp (hedge _ hm1 (Or.inl rfl))
        exact ⟨fun h ↦ h1 ⟨rfl, h.2.symm⟩, fun h ↦ h2 ⟨rfl, h.symm⟩⟩
    · rw [gadgetEdge_lvl_add_two] at hedge; rcases hedge with rfl | rfl | rfl
      · refine (hih2 (!isA₀) 1 hm₀ t ht1 ht_le).2.mpr ?_; cases isA₀ <;>
          [exact fun ⟨h, _⟩ ↦ Bool.noConfusion h; exact fun ⟨_, e⟩ ↦ h1 ⟨rfl, e.symm⟩]
      · exact (hih2 true i₀ hm₀ t ht1 ht_le).2.mpr fun ⟨h, _⟩ ↦ by cases h
      · exact (hih2 false j₀ hm₀ t ht1 ht_le).2.mpr fun ⟨_, e⟩ ↦ h2 e.symm

private theorem gadget_forces_level_aux {w : W} {y : Δ} (hneed : NeedsGadget F V φ w y) :
    ∀ k : ℕ, 1 ≤ k → k ≤ targetLevel φ →
      (∀ (u : GadgetWorld) (hu : ActiveWorld F V φ w y u), gadgetRank u < k + 2 →
        ∀ r, 1 ≤ r → r ≤ levelCount k →
          gAt hneed hu (formulaA k r) ∧ gAt hneed hu (formulaB k r)) ∧
      (∀ (isA₀ : Bool) (r₀ : ℕ) (hu : ActiveWorld F V φ w y (.lvl k isA₀ r₀))
        (r : ℕ), 1 ≤ r → r ≤ levelCount k →
        (gAt hneed hu (formulaA k r) ↔ ¬ (isA₀ = true ∧ r₀ = r)) ∧
        (gAt hneed hu (formulaB k r) ↔ ¬ (isA₀ = false ∧ r₀ = r))) := by
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk1 hktgt; rcases k with _ | _ | m
    · omega
    · exact ⟨fun u hu hrk r hr1 hr3 ↦ gadget_forces_level1_of_rank_lt_three hu hrk hr1
        (by simpa [levelCount_one] using hr3), fun isA₀ r₀ hu r hr1 hr3 ↦
        gadget_forces_level1 hu hr1 (by simpa [levelCount_one] using hr3)⟩
    · have hih := ih (m + 1) (by omega) (by omega) (by omega)
      have hcnt : levelCount (m + 2) = (levelCount (m + 1) - 1) ^ 2 := levelCount_add_two m
      have h2 : 2 ≤ levelCount (m + 1) := two_le_levelCount (m + 1)
      have hpart1 := gadget_forces_level_part1 m hih.1 hih.2
      refine ⟨hpart1, fun isA₀ r₀ hu r hr1 hr_le ↦ ?_⟩
      have hr₀1 : 1 ≤ r₀ := ((activeWorld_lvl _ _ _ _ _ _ _ _).mp hu).2.1
      have hr₀_le : r₀ ≤ levelCount (m + 2) := ((activeWorld_lvl _ _ _ _ _ _ _ _).mp hu).2.2.1
      have hdec₀_lo := gridDecode_bounds hr₀1; have hdec_lo := gridDecode_bounds hr1
      have hdec_hi := gridDecode_le_of_le_sq hr1 h2 (hcnt ▸ hr_le)
      have hprev_ant := gadget_forces_level_prev_ant m hktgt hu fun m' hm isA₁ hu₁ h ↦ by
        subst hm; have hih_p := (ih (m' + 1) (by omega) (by omega) (by omega)).2
        have hle : 1 ≤ levelCount (m' + 1) := Nat.le_trans (by decide) (two_le_levelCount _)
        cases isA₁ <;> [exact (hih_p false 1 hu₁ 1 le_rfl hle).2.mp h ⟨rfl, rfl⟩;
          exact (hih_p true 1 hu₁ 1 le_rfl hle).1.mp h ⟨rfl, rfl⟩]
      have hprev_iff := gadget_forces_level_prev_iff m hktgt hu hih.2 hprev_ant
      set i := (gridDecode r).1; set j := (gridDecode r).2
      set i₀ := (gridDecode r₀).1; set j₀ := (gridDecode r₀).2
      have hi1 : i ≠ 1 := (by omega); have hj1 : j ≠ 1 := (by omega)
      have hi₀1 : (1 : ℕ) ≠ i₀ := (by omega); have hj₀1 : (1 : ℕ) ≠ j₀ := (by omega)
      have hA1 := hprev_iff 1 le_rfl (by omega); have hAi := hprev_iff i (by omega) hdec_hi.1
      have hBj := hprev_iff j (by omega) hdec_hi.2
      have hpe : (i = i₀ ∧ j = j₀) ↔ r = r₀ := ⟨fun ⟨hi, hj⟩ ↦ by
          simpa [gridEncode_gridDecode hr1, gridEncode_gridDecode hr₀1] using
            congrArg (fun p : ℕ × ℕ ↦ gridEncode p.1 p.2) (Prod.ext hi hj),
        by rintro rfl; exact ⟨rfl, rfl⟩⟩
      have hpair_ne : (i ≠ i₀ ∨ j ≠ j₀) ↔ r₀ ≠ r := by rw [← not_and_or, hpe, eq_comm]
      refine ⟨?_, ?_⟩
      · rw [formulaA_add_two, gAt_imp_iff_eval fun m₀ hm₀ h ↦ by simpa [formulaA_add_two] using
          (hpart1 m₀ hm₀ (lt_of_lt_of_le (gadgetRank_lt_of_gadgetEdge h) (by simp)) r hr1 hr_le).1]
        change (gAt hneed hu (formulaA (m + 1) 1) → gAt hneed hu ((formulaB (m + 1) 1).or
          ((formulaA (m + 1) i).or (formulaB (m + 1) j)))) ↔ _
        simp only [gAt, forces_or] at *; rw [hA1.1, hA1.2, hAi.1, hBj.2]; cases isA₀ <;>
          simp [hi₀1, hi1, hj1, hpair_ne]
      · rw [formulaB_add_two, gAt_imp_iff_eval fun m₀ hm₀ h ↦ by simpa [formulaB_add_two] using
          (hpart1 m₀ hm₀ (lt_of_lt_of_le (gadgetRank_lt_of_gadgetEdge h) (by simp)) r hr1 hr_le).2]
        change (gAt hneed hu (formulaB (m + 1) 1) → gAt hneed hu ((formulaA (m + 1) 1).or
          ((formulaA (m + 1) i).or (formulaB (m + 1) j)))) ↔ _
        simp only [gAt, forces_or] at *; rw [hA1.1, hA1.2, hAi.1, hBj.2]; cases isA₀ <;>
          simp [hj₀1, hi1, hj1, hpair_ne]

end GadgetSemantics

/-! ### Global Saturation, Base-World Equivalence, and Main Lemma -/

section MainReduction
open IntModalFormula
local notation "gF" => gadgetFrame
local notation "gV" => gadgetValuation
variable {W : Type w} {Δ : Type d} [PartialOrder W]

private theorem gadget_forces_target_A
    {F : FSFrame W Δ} {V : FSValuation F ℕ} {φ : IntModalFormula ℕ} {w : W} {y : Δ}
    {hneed : NeedsGadget F V φ w y} {u : GadgetWorld} (hu : ActiveWorld F V φ w y u)
    {r : ℕ} (hr1 : 1 ≤ r) (hr_le : r ≤ levelCount (targetLevel φ))
    (hne : u ≠ .lvl (targetLevel φ) true r) :
    IntModalFormula.Forces (gadgetFrame F V φ) (gadgetValuation F V φ)
      (.gadget w y hneed u hu) (.inl y) (formulaA (targetLevel φ) r) := by
  have haux := gadget_forces_level_aux hneed (targetLevel φ)
    (Nat.le_trans (by decide) (k0_le_targetLevel φ)) le_rfl
  rcases lt_or_ge (gadgetRank u) (targetLevel φ + 2) with hlt | hge
  · exact (haux.1 u hu hlt r hr1 hr_le).1
  · cases u with
    | g1 | g2 | g3 | g3' | a0 _ | b0 _ =>
      have hk0 := k0_le_targetLevel φ; rw [k0_eq] at hk0; simp only [gadgetRank] at hge; omega
    | lvl k isA₀ r₀ =>
      have hkt : k = targetLevel φ := by
        rcases ((activeWorld_lvl _ _ _ _ _ _ _ _).mp hu).2.2.2 with hlt | ⟨heq, _⟩
        · simp only [gadgetRank_lvl] at hge; omega
        · exact heq
      subst hkt; refine (haux.2 isA₀ r₀ hu r hr1 hr_le).1.mpr ?_; rintro ⟨rfl, rfl⟩; exact hne rfl

/-- Every positive formula `ψ` with `ψ.varSet ⊆ φ.varSet` holds after `starSubst φ` at every
world and point inside every attached gadget of `gadgetFrame F V φ`. -/
theorem forces_gadgetExt_gadget (F : FSFrame W Δ) (V : FSValuation F ℕ) (φ : IntModalFormula ℕ) :
    ∀ {ψ : IntModalFormula ℕ}, ψ.IsPositive → ψ.varSet ⊆ φ.varSet →
      ∀ {w : W} {y : Δ} (hneed : NeedsGadget F V φ w y) (u : GadgetWorld)
        (hu : ActiveWorld F V φ w y u) {z : Δ ⊕ Fin 2},
        z ∈ (gadgetFrame F V φ).domain (.gadget w y hneed u hu) →
        IntModalFormula.Forces (gadgetFrame F V φ) (gadgetValuation F V φ)
          (.gadget w y hneed u hu) z (ψ.bind (starSubst φ)) := by
  intro ψ hψ hsub; induction ψ with
  | bot => exact hψ.elim
  | var p =>
    intro w y hneed u hu z hz; have hp : p ∈ φ.varSet := hsub (Set.mem_singleton p)
    rw [bind_var, starSubst_def, forces_or]; by_cases hzy : z = Sum.inl y
    · subst hzy; have hk1 : 1 ≤ targetLevel φ := Nat.le_trans (by decide) (k0_le_targetLevel φ)
      have hr1 := one_le_varRank φ p; have hr_le := varRank_le_levelCount_targetLevel hp
      by_cases heq : u = .lvl (targetLevel φ) true (varRank φ p)
      · subst heq; exact Or.inr (((gadget_forces_level_aux hneed (targetLevel φ) hk1 le_rfl).2
          true (varRank φ p) hu (varRank φ p) hr1 hr_le).2.mpr (by simp))
      · exact Or.inl (gadget_forces_target_A hu hr1 hr_le heq)
    · exact Or.inl (forces_gadget_non_designated hz hzy
        (Nat.le_trans (by decide) (k0_le_targetLevel φ)) (varRank φ p)).1
  | and _ _ ih₁ ih₂ =>
    intro w y hneed u hu z hz
    exact ⟨ih₁ hψ.1 (Set.Subset.trans Set.subset_union_left hsub) hneed u hu hz,
      ih₂ hψ.2 (Set.Subset.trans Set.subset_union_right hsub) hneed u hu hz⟩
  | or _ _ ih₁ _ =>
    intro w y hneed u hu z hz
    exact Or.inl (ih₁ hψ.1 (Set.Subset.trans Set.subset_union_left hsub) hneed u hu hz)
  | imp _ _ _ ih₂ =>
    intro w y hneed u hu z hz v' hv' _; cases v' with
    | base _ => exact False.elim hv'
    | gadget _ _ _ v hv =>
      exact ih₂ hψ.2 (Set.Subset.trans Set.subset_union_right hsub)
        _ v hv ((gF F V φ).domain_mono hv' hz)
  | dia _ ih =>
    intro w y hneed u hu z hz
    exact ⟨z, (gadgetFrame_rel_gadget F V φ w y hneed u hu z z).mpr ⟨hz, hz⟩,
      ih hψ hsub hneed u hu hz⟩
  | box ψ₁ ih =>
    intro w y hneed u hu z hz v' hv' z' hrel; cases v' with
    | base _ => exact False.elim hv'
    | gadget _ _ _ v hv =>
      exact ih (show ψ₁.IsPositive from hψ) hsub _ v hv
        ((gF F V φ).rel_subset_right hrel)

/-- At every base world `w : W` and point `x ∈ F.domain w`, `starSubst φ p` is forced in
`(gadgetFrame F V φ, gadgetValuation F V φ)` iff `x ∈ V.val w p`. -/
theorem forces_gadgetExt_base_starSubst_iff {F : FSFrame W Δ} {V : FSValuation F ℕ}
    {φ : IntModalFormula ℕ} {w : W} {x : Δ} (hx : x ∈ F.domain w) {p : ℕ} (hp : p ∈ φ.varSet) :
    IntModalFormula.Forces (gadgetFrame F V φ) (gadgetValuation F V φ)
      (.base w) (.inl x) (starSubst φ p) ↔ x ∈ V.val w p := by
  have hk8 : 8 ≤ targetLevel φ := k0_eq ▸ k0_le_targetLevel φ
  set K := targetLevel φ; set r := varRank φ p
  have hr1 := one_le_varRank φ p; have hr_le := varRank_le_levelCount_targetLevel hp
  refine ⟨fun h ↦ by_contra fun hnx ↦ ?_, fun hxV ↦ ?_⟩
  · have hneed : NeedsGadget F V φ w x := ⟨hx, p, hp, hnx⟩
    have huA : ActiveWorld F V φ w x (.lvl K true r) :=
      ⟨by omega, hr1, hr_le, Or.inr ⟨rfl, p, hp, rfl, hnx⟩⟩
    have huB : ActiveWorld F V φ w x (.lvl K false r) :=
      ⟨by omega, hr1, hr_le, Or.inr ⟨rfl, p, hp, rfl, hnx⟩⟩
    have haux := (gadget_forces_level_aux hneed K (by omega) le_rfl).2
    rw [starSubst_def, forces_or] at h; rcases h with hA | hB
    · exact ((haux true r huA r hr1 hr_le).1.mp (hA.mono
        ((gadgetExtLe_base_gadget w w x hneed (.lvl K true r) huA).mpr le_rfl))) ⟨rfl, rfl⟩
    · exact ((haux false r huB r hr1 hr_le).2.mp (hB.mono
        ((gadgetExtLe_base_gadget w w x hneed (.lvl K false r) huB).mpr le_rfl))) ⟨rfl, rfl⟩
  · rw [starSubst_def, forces_or]; refine Or.inl ?_
    obtain ⟨m, hm⟩ : ∃ m, K = m + 2 := ⟨K - 2, by omega⟩
    change Forces (gF F V φ) (gV F V φ) (.base w) (.inl x) (formulaA K r)
    rw [hm, formulaA_add_two, forces_imp]; intro v' hv' hA1; cases v' with
    | base v =>
      rw [gadgetExtLe_base_base] at hv'; have hxv := F.domain_mono hv' hx
      by_cases hneed : NeedsGadget F V φ v x
      · have h2' := two_le_levelCount (m + 1)
        have hm1 : ActiveWorld F V φ v x (.lvl (m + 1) true 1) :=
          ⟨by omega, le_rfl, by omega, Or.inl (by omega)⟩
        exact ((((gadget_forces_level_aux hneed (m + 1) (by omega) (by omega)).2 true 1 hm1 1
          le_rfl (by omega)).1.mp (hA1.mono ((gadgetExtLe_base_gadget v v x hneed
            (.lvl (m + 1) true 1) hm1).mpr le_rfl))) ⟨rfl, rfl⟩).elim
      · have hg2 : Forces (gF F V φ) (gV F V φ) (.base v) (.inl x) g2 := by
          rw [g2_def, forces_imp]; intro u' hu' hdia; cases u' with
          | base _ => rw [forces_dia] at hdia; rcases hdia with ⟨_, _, hz'⟩; simp at hz'
          | gadget v₂ y hneed₂ u _ =>
            rw [gadgetExtLe_base_gadget] at hu'
            have hyx : y ≠ x := fun hyx ↦ not_needsGadget_of_le hu' hxv hneed (hyx ▸ hneed₂)
            rw [forces_dia] at hdia; rcases hdia with ⟨_, _, hz'⟩
            simp only [forces_var, gadgetValuation_val_gadget_zero] at hz'
            rw [forces_var, gadgetValuation_val_gadget_zero]; cases u with
            | g1 | a0 _ | lvl _ _ _ => simp [gadgetValSet] at hz'
            | g2 => exact Or.inl ⟨x, ⟨F.domain_mono hu' hxv, hyx.symm⟩, rfl⟩
            | b0 i => rcases i with ⟨_ | _ | _, hi⟩ <;> [exact Or.inl ⟨x,
                ⟨F.domain_mono hu' hxv, hyx.symm⟩, rfl⟩; simp [gadgetValSet] at hz'; omega]
            | g3 | g3' => exact Or.inl ⟨x, F.domain_mono hu' hxv, rfl⟩
        exact Or.inl (forces_formulaAB_of_forces_g2 hg2 (by omega) 1).2
    | gadget v y hneed u hu =>
      rw [gadgetExtLe_base_gadget] at hv'; have hxv := F.domain_mono hv' hx
      by_cases hyx : y = x
      · subst hyx; have hne_tr : u ≠ .lvl K true r := by
          rintro rfl; rcases ((activeWorld_lvl _ _ _ _ _ _ _ _).mp hu).2.2.2 with
            hlt | ⟨_, q, hq, hqr, hnq⟩
          · omega
          · have hqp := varRank_injOn φ hq hp hqr; subst hqp; exact hnq (V.mono hv' q hxV)
        have hAK := gadget_forces_target_A (hneed := hneed) hu hr1 hr_le hne_tr
        rw [show targetLevel φ = K from rfl, hm, formulaA_add_two] at hAK; exact hAK le_rfl hA1
      · exact Or.inl (forces_gadget_non_designated (Or.inl ⟨x, hxv, rfl⟩)
          (fun h ↦ hyx (Sum.inl.inj h).symm) (by omega) 1).2

/-- Substitution semantic equivalence on base worlds of `gadgetFrame F V φ` for every positive
formula `ψ` with `ψ.varSet ⊆ φ.varSet`. -/
theorem forces_gadgetExt_base_bind_iff (F : FSFrame W Δ) (V : FSValuation F ℕ)
    (φ : IntModalFormula ℕ) :
    ∀ {ψ : IntModalFormula ℕ}, ψ.IsPositive → ψ.varSet ⊆ φ.varSet →
      ∀ {w : W} {x : Δ}, x ∈ F.domain w →
        (IntModalFormula.Forces (gadgetFrame F V φ) (gadgetValuation F V φ)
          (.base w) (.inl x) (ψ.bind (starSubst φ)) ↔ IntModalFormula.Forces F V w x ψ) := by
  intro ψ hψ hsub; induction ψ with
  | bot => exact hψ.elim
  | var p => intro w x hx; exact forces_gadgetExt_base_starSubst_iff hx (hsub (Set.mem_singleton p))
  | and _ _ ih₁ ih₂ =>
    intro _ _ hx; exact and_congr (ih₁ hψ.1 (Set.Subset.trans Set.subset_union_left hsub) hx)
      (ih₂ hψ.2 (Set.Subset.trans Set.subset_union_right hsub) hx)
  | or _ _ ih₁ ih₂ =>
    intro _ _ hx; exact or_congr (ih₁ hψ.1 (Set.Subset.trans Set.subset_union_left hsub) hx)
      (ih₂ hψ.2 (Set.Subset.trans Set.subset_union_right hsub) hx)
  | imp _ _ ih₁ ih₂ =>
    intro w x hx; refine ⟨fun h v hwv hv₁ ↦ ?_, fun h v' hv' hv₁' ↦ ?_⟩
    · have hxv := F.domain_mono hwv hx; exact (ih₂ hψ.2
        (Set.Subset.trans Set.subset_union_right hsub) hxv).mp (h ((gadgetExtLe_base_base w v).mpr
          hwv) ((ih₁ hψ.1 (Set.Subset.trans Set.subset_union_left hsub) hxv).mpr hv₁))
    · cases v' with
      | base v =>
        have hxv := F.domain_mono (by simpa using hv' : w ≤ v) hx
        exact (ih₂ hψ.2 (Set.Subset.trans Set.subset_union_right hsub) hxv).mpr
          (h hv' ((ih₁ hψ.1 (Set.Subset.trans Set.subset_union_left hsub) hxv).mp hv₁'))
      | gadget v y hneed u hu =>
        exact forces_gadgetExt_gadget F V φ hψ.2
          (Set.Subset.trans Set.subset_union_right hsub) hneed u hu
          (Or.inl ⟨x, F.domain_mono (by simpa using hv' : w ≤ v) hx, rfl⟩)
  | dia _ ih =>
    intro w x hx; refine ⟨?_, ?_⟩
    · rintro ⟨_, hrel, hz'⟩; rw [gadgetFrame_rel_base] at hrel
      rcases hrel with ⟨_, y, hxx', rfl, hxy⟩; cases hxx'
      exact ⟨y, hxy, (ih hψ hsub (F.rel_subset_right hxy)).mp hz'⟩
    · rintro ⟨y, hrel, hy⟩; exact ⟨.inl y, (gadgetFrame_rel_base F V φ w (.inl x) (.inl y)).mpr
        ⟨x, y, rfl, rfl, hrel⟩, (ih hψ hsub (F.rel_subset_right hrel)).mpr hy⟩
  | box ψ₁ ih =>
    intro w x hx; refine ⟨fun h v hwv y hrel ↦ ?_, fun h v' hv' z' hrel ↦ ?_⟩
    · exact (ih hψ hsub (F.rel_subset_right hrel)).mp (h ((gadgetExtLe_base_base w v).mpr hwv)
        ((gadgetFrame_rel_base F V φ v (.inl x) (.inl y)).mpr ⟨x, y, rfl, rfl, hrel⟩))
    · cases v' with
      | base v =>
        rw [gadgetExtLe_base_base] at hv'; rw [gadgetFrame_rel_base] at hrel
        rcases hrel with ⟨_, y, hxx', rfl, hxy⟩; cases hxx'
        exact (ih hψ hsub (F.rel_subset_right hxy)).mpr (h hv' hxy)
      | gadget v y hneed u hu =>
        exact forces_gadgetExt_gadget F V φ (show ψ₁.IsPositive from hψ) hsub hneed u hu
          ((gF F V φ).rel_subset_right hrel)

end MainReduction

/-- Countermodel lifting for positive formulas: any countermodel `(F, V, w₀, x₀)` to `φ` lifts
to a countermodel to `starFormula φ` on `(gadgetFrame F V φ, gadgetValuation F V φ)`, preserving
the `MIPC` frame condition. -/
theorem exists_countermodel_starFormula {W : Type w} {Δ : Type d} [PartialOrder W]
    {F : FSFrame W Δ} (V : FSValuation F ℕ) {φ : IntModalFormula ℕ} (hφ : φ.IsPositive)
    {w₀ : W} {x₀ : Δ} (hx₀ : x₀ ∈ F.domain w₀)
    (hnot : ¬ IntModalFormula.Forces F V w₀ x₀ φ) :
    ∃ (W' : Type (max w d)) (Δ' : Type d) (_ : PartialOrder W') (F' : FSFrame W' Δ')
      (V' : FSValuation F' ℕ) (w'₀ : W') (x'₀ : Δ'), x'₀ ∈ F'.domain w'₀ ∧
        (F.IsMIPC → F'.IsMIPC) ∧ ¬ IntModalFormula.Forces F' V' w'₀ x'₀ (starFormula φ) :=
  ⟨GadgetExt F V φ, Δ ⊕ Fin 2, inferInstance, gadgetFrame F V φ, gadgetValuation F V φ,
   .base w₀, .inl x₀, ⟨x₀, hx₀, rfl⟩, fun hMIPC ↦ isMIPC_gadgetFrame hMIPC V φ,
   (forces_gadgetExt_base_bind_iff F V φ hφ Set.Subset.rfl hx₀).not.mpr hnot⟩

/-- Equiconsistency of positive formulas and their single-variable translations in $\mathbf{FS}$. -/
theorem starFormula_mem_fsLogic_iff {φ : IntModalFormula ℕ} (hφ : φ.IsPositive) :
    φ ∈ fsLogic ℕ ↔ starFormula φ ∈ fsLogic ℕ :=
  ⟨fun hmem ↦ by rw [starFormula_def]; exact fsLogic.bind hmem (starSubst φ),
   fun hstar ↦ mem_fsLogic_iff.mpr fun W Δ _ F V w₀ x₀ hx₀ ↦ by_contra fun hnot ↦
     have ⟨_, _, _, _, _, _, _, hx'₀, _, hnot'⟩ := exists_countermodel_starFormula V hφ hx₀ hnot
     hnot' (hstar _ _ _ _ _ _ hx'₀)⟩

/-- Equiconsistency of positive formulas and their single-variable translations in
$\mathbf{MIPC}$. -/
theorem starFormula_mem_mipcLogic_iff {φ : IntModalFormula ℕ} (hφ : φ.IsPositive) :
    φ ∈ mipcLogic ℕ ↔ starFormula φ ∈ mipcLogic ℕ :=
  ⟨fun hmem ↦ by rw [starFormula_def]; exact mipcLogic.bind hmem (starSubst φ),
   fun hstar ↦ mem_mipcLogic_iff.mpr fun W Δ _ F hMIPC V w₀ x₀ hx₀ ↦ by_contra fun hnot ↦
     have ⟨_, _, _, _, _, _, _, hx'₀, hMIPC', hnot'⟩ :=
       exists_countermodel_starFormula V hφ hx₀ hnot
     hnot' (hstar _ _ _ (hMIPC' hMIPC) _ _ _ hx'₀)⟩

end Papers.arxiv_2306_15202
