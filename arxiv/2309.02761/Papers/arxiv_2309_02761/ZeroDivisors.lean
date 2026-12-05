module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreea-Teodora Nász, "Solving the Weighted
   HOM-Problem With the Help of Unambiguity", arXiv:2309.02761,
   https://arxiv.org/abs/2309.02761, DOI: https://doi.org/10.4204/EPTCS.386.16. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_02761.WTAh
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.WellQuasiOrder

/-!
# Zero-Divisor Elimination via Dickson's Lemma

This file formalizes Lemma `lm:zero-divizors` (`main.tex:591-631`) of Andreea-Teodora Nász,
*Solving the Weighted HOM-Problem With the Help of Unambiguity* (`arXiv:2309.02761`):

* `exists_dickson_zero_bound`: Using Dickson's lemma (`Pi.wellQuasiOrderedLE` on `Fin n → ℕ`),
  the set of minimal elements of `h⁻¹(0)` for `h(m) = ∏_i s_i^{m_i}` is finite, yielding a
  truncation bound `u ≥ 1` such that `h(min(m, u)) = 0 ↔ h(m) = 0`.
* `removeZeroDivisors_eqRestricted` (Lemma `lm:zero-divizors`): Every eq-restricted `WTAh` `A`
  over a nontrivial commutative semiring `S` admits an equivalent eq-restricted `WTAh` `A'`
  avoiding zero-divisors, with a weight-preserving bijection between accepting runs of `A` and
  accepting runs of `A'` for every ground tree `t` (in particular preserving unambiguity).
* `removeZeroDivisors_isWTA`: The corresponding zero-divisor elimination for classical `WTA`s
  (without needing `[Nontrivial S]`), used in Lemma `lm:booleanization` and Theorem
  `thm:regularity`.

## Main results

* `Papers.arxiv_2309_02761.exists_dickson_zero_bound`
* `Papers.arxiv_2309_02761.removeZeroDivisors_eqRestricted` (Lemma `lm:zero-divizors`)
* `Papers.arxiv_2309_02761.removeZeroDivisors_isWTA`
-/

public section

namespace Papers.arxiv_2309_02761

universe u v w

section Dickson

variable {S : Type w} [CommSemiring S]

/-- Monoid homomorphism `h(m) = ∏_{i : Fin n} s_i^{m_i}` (`main.tex:603-605`). -/
@[expose]
def monoidHom {n : ℕ} (s : Fin n → S) (m : Fin n → ℕ) : S :=
  ∏ i : Fin n, s i ^ m i

private theorem monoidHom_add {n : ℕ} (s : Fin n → S) (m₁ m₂ : Fin n → ℕ) :
    monoidHom s (m₁ + m₂) = monoidHom s m₁ * monoidHom s m₂ := by
  simp only [monoidHom, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

private theorem monoidHom_eq_zero_of_le {n : ℕ} (s : Fin n → S) {m₁ m₂ : Fin n → ℕ}
    (hle : m₁ ≤ m₂) (h0 : monoidHom s m₁ = 0) : monoidHom s m₂ = 0 := by
  have heq : m₂ = m₁ + (m₂ - m₁) := by
    funext i
    exact (Nat.add_sub_of_le (hle i)).symm
  rw [heq, monoidHom_add, h0, zero_mul]

/-- Dickson's Lemma truncation bound (`main.tex:606-609`): for any finite tuple `s : Fin n → S` in
a commutative semiring `S`, there exists `u ≥ 1` such that `h(min(m, u)) = 0 ↔ h(m) = 0` for
every exponent vector `m : Fin n → ℕ`. -/
theorem exists_dickson_zero_bound {n : ℕ} (s : Fin n → S) :
    ∃ u : ℕ, 1 ≤ u ∧ ∀ m : Fin n → ℕ,
      monoidHom s (fun i ↦ min (m i) u) = 0 ↔ monoidHom s m = 0 := by
  let Z : Set (Fin n → ℕ) := { m | monoidHom s m = 0 }
  let M : Set (Fin n → ℕ) := { m ∈ Z | ∀ m' ∈ Z, m' ≤ m → m' = m }
  have hM_anti : IsAntichain (· ≤ ·) M := by
    intro a ha b hb hne hle
    exact hne (hb.2 a ha.1 hle)
  have hM_fin : M.Finite := WellQuasiOrderedLE.finite_of_isAntichain hM_anti
  let M_fin : Finset (Fin n → ℕ) := hM_fin.toFinset
  let u : ℕ := max 1 (M_fin.sup fun m ↦ Finset.univ.sup fun i : Fin n ↦ m i)
  have hu_ge : 1 ≤ u := le_max_left 1 _
  have hM_le : ∀ m ∈ M, ∀ i : Fin n, m i ≤ u := by
    intro m hm i
    have hm_fin : m ∈ M_fin := hM_fin.mem_toFinset.mpr hm
    have h1 : m i ≤ Finset.univ.sup fun j : Fin n ↦ m j :=
      Finset.le_sup (f := fun j : Fin n ↦ m j) (Finset.mem_univ i)
    have h2 : (Finset.univ.sup fun j : Fin n ↦ m j) ≤
        M_fin.sup fun m' ↦ Finset.univ.sup fun j : Fin n ↦ m' j :=
      Finset.le_sup (f := fun m' ↦ Finset.univ.sup fun j : Fin n ↦ m' j) hm_fin
    exact (h1.trans h2).trans (le_max_right 1 _)
  refine ⟨u, hu_ge, fun m ↦ ?_⟩
  constructor
  · intro hmin
    exact monoidHom_eq_zero_of_le s (fun i ↦ Nat.min_le_left (m i) u) hmin
  · intro hm
    let Z_le : Set (Fin n → ℕ) := { m' | m' ∈ Z ∧ m' ≤ m }
    have hwf : WellFounded ((· < ·) : (Fin n → ℕ) → (Fin n → ℕ) → Prop) := wellFounded_lt
    obtain ⟨m₀, ⟨hm₀_Z, hm₀_le⟩, hm₀_min⟩ := hwf.has_min Z_le ⟨m, hm, le_rfl⟩
    have hm₀_M : m₀ ∈ M := by
      refine ⟨hm₀_Z, fun m' hm'_Z hle ↦ ?_⟩
      by_contra hne
      have hlt : m' < m₀ := lt_of_le_of_ne hle hne
      exact hm₀_min m' ⟨hm'_Z, hle.trans hm₀_le⟩ hlt
    have hm₀_le_min : m₀ ≤ fun i ↦ min (m i) u :=
      fun i ↦ le_min (hm₀_le i) (hM_le m₀ hm₀_M i)
    exact monoidHom_eq_zero_of_le s hm₀_le_min hm₀_Z

private theorem min_add_sum_min {ι : Type*} (u a : ℕ) (t : Finset ι) (g : ι → ℕ) :
    min (min a u + ∑ x ∈ t, min (g x) u) u = min (a + ∑ x ∈ t, g x) u := by
  apply le_antisymm
  · refine le_min ?_ (Nat.min_le_right _ _)
    have h1 : min a u + ∑ x ∈ t, min (g x) u ≤ a + ∑ x ∈ t, g x :=
      Nat.add_le_add (Nat.min_le_left a u) (Finset.sum_le_sum fun x _ ↦ Nat.min_le_left (g x) u)
    exact (Nat.min_le_left _ _).trans h1
  · by_cases ha : u ≤ a
    · have h1 : u ≤ min a u + ∑ x ∈ t, min (g x) u := by
        rw [Nat.min_eq_right ha]
        exact Nat.le_add_right u _
      exact (Nat.min_le_right _ _).trans (le_min h1 le_rfl)
    · by_cases hex : ∃ x ∈ t, u ≤ g x
      · obtain ⟨x, hx, hux⟩ := hex
        have hsum : u ≤ ∑ y ∈ t, min (g y) u := by
          have hle := Finset.single_le_sum (f := fun y ↦ min (g y) u) (fun _ _ ↦ Nat.zero_le _) hx
          rw [Nat.min_eq_right hux] at hle
          exact hle
        exact (Nat.min_le_right _ _).trans (le_min (hsum.trans (Nat.le_add_left _ _)) le_rfl)
      · push Not at hex
        have ha' : min a u = a := Nat.min_eq_left (Nat.le_of_not_ge ha)
        have hsum : ∑ x ∈ t, min (g x) u = ∑ x ∈ t, g x :=
          Finset.sum_congr rfl fun x hx ↦ Nat.min_eq_left (hex x hx).le
        rw [ha', hsum]

end Dickson

section ZeroDivisorRemoval

variable {S : Type w} [CommSemiring S] {Γ : Type u} {rk : Γ → ℕ} {Q : Type v}

private theorem posVar_substAtVars_var_zd {Z₁ : Type*} {Z₂ : Type*} :
    ∀ (t : RankedTree rk Z₁) (f : Pos → Z₂),
      (t.substAtVars fun p ↦ .var (f p)).posVar = t.posVar
  | .var _, _ => rfl
  | .node σ ch, f => by
    simp only [RankedTree.substAtVars_node, RankedTree.posVar_node]
    congr 1
    funext i
    rw [posVar_substAtVars_var_zd (ch i) (fun p ↦ f (i.val :: p))]

private theorem isVar_substAtVars_var_zd {Z₁ : Type*} {Z₂ : Type*} :
    ∀ (t : RankedTree rk Z₁) (f : Pos → Z₂),
      (t.substAtVars fun p ↦ .var (f p)).isVar = t.isVar
  | .var _, _ => rfl
  | .node _ _, _ => rfl

private theorem varAt_substAtVars_var_zd {Z₁ : Type*} {Z₂ : Type*} :
    ∀ (t : RankedTree rk Z₁) (f : Pos → Z₂) (p : Pos),
      (t.substAtVars fun q ↦ .var (f q)).varAt p = if p ∈ t.posVar then some (f p) else none
  | .var _, _, [] => by simp
  | .var _, _, _ :: _ => by simp [RankedTree.varAt]
  | .node _ _, _, [] => by simp
  | .node σ ch, f, a :: p => by
    simp only [RankedTree.substAtVars_node, RankedTree.varAt_node_cons,
      RankedTree.cons_mem_posVar_node_iff]
    by_cases ha : a < rk σ
    · simp only [ha, ↓reduceDIte, exists_true_left]
      exact varAt_substAtVars_var_zd (ch ⟨a, ha⟩) (fun q ↦ f (a :: q)) p
    · simp [ha]

private theorem mapVar_substAtVars_var_zd {Z₁ : Type*} {Z₂ : Type*} {Z₃ : Type*} :
    ∀ (t : RankedTree rk Z₁) (f : Pos → Z₂) (g : Z₂ → Z₃),
      (t.substAtVars fun p ↦ .var (f p)).mapVar g = t.substAtVars fun p ↦ .var (g (f p))
  | .var _, _, _ => rfl
  | .node σ ch, f, g => by
    simp only [RankedTree.substAtVars_node, RankedTree.mapVar_node]
    congr 1
    funext i
    exact mapVar_substAtVars_var_zd (ch i) (fun p ↦ f (i.val :: p)) g

private theorem substAtVars_varAt_eq_self {Z : Type*} :
    ∀ (t : RankedTree rk Z) (f : Pos → Z),
      (∀ p ∈ t.posVar, t.varAt p = some (f p)) →
      (t.substAtVars fun p ↦ .var (f p)) = t
  | .var z, f, h => by
    have h0 := h [] (Finset.mem_singleton_self [])
    simp only [RankedTree.varAt_var_nil, Option.some.injEq] at h0
    simp [h0]
  | .node σ ch, f, h => by
    simp only [RankedTree.substAtVars_node]
    congr 1
    funext i
    refine substAtVars_varAt_eq_self (ch i) (fun p ↦ f (i.val :: p)) fun p hp ↦ ?_
    have hm := h (i.val :: p) ((RankedTree.cons_mem_posVar_node_iff σ ch i.val p).mpr ⟨i.isLt, hp⟩)
    simpa [i.isLt] using hm

private abbrev substRuleVarsZD {Z₁ Z₂ : Type*} (r : Rule rk Z₁) (f : Pos → Z₂) (q : Z₂) :
    Rule rk Z₂ where
  lhs := r.lhs.substAtVars fun p ↦ .var (f p)
  lhs_not_var := by rw [isVar_substAtVars_var_zd]; exact r.lhs_not_var
  target := q
  equiv := r.equiv
  equiv_mem := by intro pair hp; rw [posVar_substAtVars_var_zd]; exact r.equiv_mem pair hp
  equiv_refl := by intro p hp; rw [posVar_substAtVars_var_zd] at hp; exact r.equiv_refl p hp
  equiv_symm := r.equiv_symm
  equiv_trans := r.equiv_trans

private theorem isDepthOne_substAtVars_var_zd {Z₁ : Type*} {Z₂ : Type*}
    (r : Rule rk Z₁) (f : Pos → Z₂) (q : Z₂) :
    r.IsDepthOne → (substRuleVarsZD r f q).IsDepthOne := by
  intro hd
  rw [Rule.isDepthOne_iff] at hd ⊢
  obtain ⟨σ, qs, hl⟩ := hd
  refine ⟨σ, fun i ↦ f [i.val], ?_⟩
  dsimp only [substRuleVarsZD]
  rw [hl]
  rfl

private theorem rule_mapState_injective {Q₁ Q₂ : Type*} {f : Q₁ → Q₂}
    (hf : Function.Injective f) : Function.Injective (Rule.mapState (rk := rk) f) := by
  intro r₁ r₂ heq
  have htg : r₁.target = r₂.target := hf (congrArg Rule.target heq)
  have hev : r₁.equiv = r₂.equiv := by simpa [Rule.mapState_equiv] using congrArg Rule.equiv heq
  have hlhs : r₁.lhs = r₂.lhs := by
    have h := congrArg Rule.lhs heq
    have aux : ∀ (t₁ t₂ : RankedTree rk Q₁), t₁.mapVar f = t₂.mapVar f → t₁ = t₂ := by
      intro t₁
      induction t₁ with
      | var q₁ =>
        intro t₂ h
        cases t₂ with
        | var q₂ => exact congrArg RankedTree.var (hf (RankedTree.var.inj h))
        | node _ _ => cases h
      | node σ₁ ch₁ ih =>
        intro t₂ h; cases t₂ with
        | var _ => simp at h
        | node σ₂ ch₂ =>
          simp only [RankedTree.mapVar_node] at h
          have hσ : σ₁ = σ₂ := by injection h
          subst hσ
          have hch : (fun i ↦ (ch₁ i).mapVar f) = fun i ↦ (ch₂ i).mapVar f := by injection h
          congr 1; funext i; exact ih i (ch₂ i) (congrFun hch i)
    exact aux r₁.lhs r₂.lhs h
  exact Rule.ext hlhs htg hev

private theorem preRun_mapState_injective {Q₁ Q₂ : Type*} {f : Q₁ → Q₂}
    (hf : Function.Injective f) : Function.Injective (PreRun.mapState (rk := rk) f) := by
  intro ρ₁ ρ₂
  induction ρ₁ generalizing ρ₂ with
  | mk r₁ sub₁ ih =>
    intro heq
    cases ρ₂ with
    | mk r₂ sub₂ =>
      have hr : r₁ = r₂ := rule_mapState_injective hf (congrArg PreRun.rootRule heq)
      subst hr
      refine PreRun.mk_eq_of_eq rfl fun p hp₁ hp₂ ↦ ?_
      have hch : ∀ {r_a r_b : Rule rk Q₂}
          {s_a : (p : Pos) → p ∈ r_a.lhs.posVar → PreRun rk Q₂}
          {s_b : (p : Pos) → p ∈ r_b.lhs.posVar → PreRun rk Q₂},
          PreRun.mk r_a s_a = PreRun.mk r_b s_b →
          ∀ p (ha : p ∈ r_a.lhs.posVar) (hb : p ∈ r_b.lhs.posVar), s_a p ha = s_b p hb := by
        intro _ _ _ _ h _ _ _; cases h; rfl
      have hp' : p ∈ (r₁.mapState f).lhs.posVar := by
        simpa [Rule.mapState_lhs, RankedTree.posVar_mapVar] using hp₁
      exact ih p hp₁ (ρ₂ := sub₂ p hp₂) (hch heq p hp' hp')

/-- Exponent vector of a pre-run with respect to an enumeration `s` of rule weights. -/
private def runWeightVec {n : ℕ} (wtVec : Rule rk Q → Fin n → ℕ) : PreRun rk Q → (Fin n → ℕ)
  | .mk r sub => fun i ↦ wtVec r i + ∑ p ∈ r.lhs.posVar.attach, runWeightVec wtVec (sub p.1 p.2) i

private theorem monoidHom_runWeightVec {n : ℕ} (s : Fin n → S) (A : WTAh S rk Q)
    (wtVec : Rule rk Q → Fin n → ℕ)
    (hwt : ∀ r ∈ A.rules, monoidHom s (wtVec r) = A.wt r) :
    ∀ ρ : PreRun rk Q, PreRun.IsValidRun A.rules ρ →
      monoidHom s (runWeightVec wtVec ρ) = A.runWeight ρ
  | .mk r sub, hval => by
    have hmk := (PreRun.isValidRun_mk A.rules r sub).mp hval
    rw [WTAh.runWeight_mk, ← hwt r hmk.1]
    have hsum_hom : ∀ {ι : Type} (t : Finset ι) (g : ι → Fin n → ℕ),
        monoidHom s (fun i ↦ ∑ x ∈ t, g x i) = ∏ x ∈ t, monoidHom s (g x) := by
      intro ι t g; classical
      induction t using Finset.induction with
      | empty => simp [monoidHom]
      | insert a t ha ih =>
        rw [Finset.prod_insert ha, ← ih, ← monoidHom_add]
        congr 1; funext i; simp [Finset.sum_insert ha]
    have hadd : (fun i ↦ wtVec r i +
          ∑ p ∈ r.lhs.posVar.attach, runWeightVec wtVec (sub p.1 p.2) i) =
        wtVec r + fun i ↦ ∑ p ∈ r.lhs.posVar.attach, runWeightVec wtVec (sub p.1 p.2) i := rfl
    rw [runWeightVec, hadd, monoidHom_add]
    congr 1
    exact (hsum_hom r.lhs.posVar.attach (fun p ↦ runWeightVec wtVec (sub p.1 p.2))).trans
      (Finset.prod_congr rfl fun p _ ↦
        monoidHom_runWeightVec s A wtVec hwt (sub p.1 p.2) (hmk.2.2.2 p.1 p.2))

private theorem removeZeroDivisors_eqRestricted_full [Nontrivial S] [Finite Γ] [Finite Q]
    [DecidableEq Γ] [DecidableEq Q]
    (A : WTAh S rk Q) (bot : Q) (hEqR : A.IsEqRestricted bot) :
    ∃ (Q' : Type v) (_ : Fintype Q') (_ : DecidableEq Q') (A' : WTAh S rk Q') (bot' : Q'),
      A'.IsEqRestricted bot' ∧
      A'.AvoidsZeroDivisors ∧
      A'.series = A.series ∧
      (∀ t : GroundTree rk,
        ∃ e : { ρ : PreRun rk Q // A.IsAcceptingRun ρ ∧ ρ.yield = t } ≃
              { ρ' : PreRun rk Q' // A'.IsAcceptingRun ρ' ∧ ρ'.yield = t },
          ∀ x, A'.runWeight (e x).1 = A.runWeight x.1) ∧
      (A.IsUnambiguous → A'.IsUnambiguous) ∧
      ((∀ r ∈ A.rules, r.target ≠ bot →
          r.IsLinear ∧ r.IsDepthOne ∧ ∀ p ∈ r.lhs.posVar, r.lhs.varAt p ≠ some bot) →
        ∀ r' ∈ A'.rules, r'.target ≠ bot' →
          r'.IsLinear ∧ r'.IsDepthOne ∧ ∀ p ∈ r'.lhs.posVar, r'.lhs.varAt p ≠ some bot') := by
  classical
  have : Fintype Γ := Fintype.ofFinite Γ
  have : Fintype Q := Fintype.ofFinite Q
  let S_wt : Finset S := (A.rules.image A.wt).erase 1
  let n : ℕ := S_wt.card
  have hcard : Fintype.card { x : S // x ∈ S_wt } = n := Fintype.card_coe S_wt
  let s : Fin n → S := fun i ↦
    ((Fintype.equivFin { x : S // x ∈ S_wt }).symm (Fin.cast hcard.symm i)).1
  obtain ⟨u, hu_ge, hu_zero⟩ := exists_dickson_zero_bound s
  let wtVec : Rule rk Q → Fin n → ℕ := fun r ↦
    if h : A.wt r ∈ S_wt then
      let i₀ : Fin n := Fin.cast hcard (Fintype.equivFin { x : S // x ∈ S_wt } ⟨A.wt r, h⟩)
      fun i ↦ if i = i₀ then 1 else 0
    else fun _ ↦ 0
  have hwtVec_hom : ∀ r ∈ A.rules, monoidHom s (wtVec r) = A.wt r := by
    intro r hr
    dsimp only [wtVec]
    split_ifs with hmem
    · let i₀ : Fin n := Fin.cast hcard (Fintype.equivFin { x : S // x ∈ S_wt } ⟨A.wt r, hmem⟩)
      have hprod : monoidHom s (fun i ↦ if i = i₀ then 1 else 0) = s i₀ := by
        unfold monoidHom
        rw [Finset.prod_eq_single i₀]
        · simp
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ i₀) h
      rw [hprod]
      simp [s, i₀]
    · have h1 : A.wt r = 1 := by
        by_contra hne1
        exact hmem (Finset.mem_erase.mpr ⟨hne1, Finset.mem_image.mpr ⟨r, hr, rfl⟩⟩)
      rw [h1]
      simp [monoidHom]
  have hwtVec_sink : ∀ σ : Γ, wtVec (Rule.mkWTA σ (fun _ ↦ bot) bot) = 0 := by
    intro σ
    dsimp only [wtVec]
    have hnot : A.wt (Rule.mkWTA σ (fun _ ↦ bot) bot) ∉ S_wt := by
      rw [hEqR.sink_rule_wt σ]
      exact Finset.notMem_erase 1 _
    simp [hnot]
    rfl
  let TruncVec := Fin n → Fin (u + 1)
  let ValidVec := { v : TruncVec // monoidHom s (fun i ↦ (v i).val) ≠ 0 }
  let Q' := Option ({ q : Q // q ≠ bot } × ValidVec)
  let forgetState : Q' → Q := fun
    | none => bot
    | some (q, _) => q.1
  let P_ns : Rule rk Q → Finset Pos := fun r ↦
    r.lhs.posVar.filter fun p ↦ r.lhs.varAt p ≠ some bot
  let truncOfNat : (Fin n → ℕ) → TruncVec := fun m i ↦
    ⟨min (m i) u, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  let sumVec (r : Rule rk Q) (assign : (p : Pos) → p ∈ P_ns r → ValidVec) : TruncVec :=
    fun i ↦ ⟨min (wtVec r i + ∑ p ∈ (P_ns r).attach, ((assign p.1 p.2).1 i).val) u,
      Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  let mkLhsState (r : Rule rk Q) (assign : (p : Pos) → p ∈ P_ns r → ValidVec) (p : Pos) : Q' :=
    if hp : p ∈ P_ns r then
      match hv_p : r.lhs.varAt p with
      | some q_p =>
        some (⟨q_p, fun hbot ↦ (Finset.mem_filter.mp hp).2 (hv_p.trans (congrArg some hbot))⟩,
          assign p hp)
      | none =>
        False.elim (by
          have hsome := (RankedTree.mem_posVar_iff_isSome_varAt r.lhs p).mp
            (Finset.mem_filter.mp hp).1
          rw [hv_p] at hsome; cases hsome)
    else none
  let mkRule' (r : Rule rk Q) (hr_ne : r.target ≠ bot)
      (assign : (p : Pos) → p ∈ P_ns r → ValidVec)
      (hv : monoidHom s (fun i ↦ (sumVec r assign i).val) ≠ 0) : Rule rk Q' :=
    substRuleVarsZD r (mkLhsState r assign) (some (⟨r.target, hr_ne⟩, ⟨sumVec r assign, hv⟩))
  have hmkRule'_forget : ∀ (r : Rule rk Q) (hr_ne : r.target ≠ bot)
      (assign : (p : Pos) → p ∈ P_ns r → ValidVec)
      (hv : monoidHom s (fun i ↦ (sumVec r assign i).val) ≠ 0),
      (mkRule' r hr_ne assign hv).mapState forgetState = r := by
    intro r hr_ne assign hv
    refine Rule.ext ?_ rfl rfl
    simp only [Rule.mapState_lhs, mkRule', mapVar_substAtVars_var_zd]
    refine substAtVars_varAt_eq_self r.lhs _ fun p hp ↦ ?_
    dsimp only [mkLhsState]
    by_cases hns : p ∈ P_ns r
    · simp only [hns, ↓reduceDIte]
      split
      · rename_i q_p hvp; exact hvp
      · rename_i hnone
        have hsome := (RankedTree.mem_posVar_iff_isSome_varAt r.lhs p).mp hp
        rw [hnone] at hsome; cases hsome
    · simp only [hns, ↓reduceDIte, forgetState]
      simp only [P_ns, Finset.mem_filter, hp, true_and, Classical.not_not] at hns
      exact hns
  let nonSinkRules : Finset (Rule rk Q') :=
    (A.rules.filter fun r ↦ r.target ≠ bot).attach.biUnion fun ⟨r, hr⟩ ↦
      have hr_ne : r.target ≠ bot := (Finset.mem_filter.mp hr).2
      ((P_ns r).pi fun _ ↦ (Finset.univ : Finset ValidVec)).biUnion fun assign ↦
        if hv : monoidHom s (fun i ↦ (sumVec r assign i).val) ≠ 0 then
          {mkRule' r hr_ne assign hv}
        else ∅
  let sinkRules : Finset (Rule rk Q') :=
    Finset.univ.image fun σ : Γ ↦ Rule.mkWTA σ (fun _ ↦ none) none
  let A' : WTAh S rk Q' :=
    { final := Finset.univ.filter fun x : Q' ↦
        match x with
        | none => false
        | some (q, _) => decide (q.1 ∈ A.final)
      rules := nonSinkRules ∪ sinkRules
      wt := fun r' ↦
        match r'.target with
        | none => 1
        | some _ => A.wt (r'.mapState forgetState) }
  have hmem_nonSink : ∀ r' : Rule rk Q', r' ∈ nonSinkRules ↔
      ∃ (r : Rule rk Q) (hr : r ∈ A.rules) (hr_ne : r.target ≠ bot)
        (assign : (p : Pos) → p ∈ P_ns r → ValidVec)
        (hv : monoidHom s (fun i ↦ (sumVec r assign i).val) ≠ 0),
        r' = mkRule' r hr_ne assign hv := by
    intro r'
    simp only [nonSinkRules, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists,
      Finset.mem_filter]
    constructor
    · rintro ⟨r, ⟨hr, hr_ne⟩, assign, _, hif⟩
      split_ifs at hif with hv
      · exact ⟨r, hr, hr_ne, assign, hv, Finset.mem_singleton.mp hif⟩
      · exact (Finset.notMem_empty _ hif).elim
    · rintro ⟨r, hr, hr_ne, assign, hv, rfl⟩
      refine ⟨r, ⟨hr, hr_ne⟩, assign, Finset.mem_pi.mpr fun _ _ ↦ Finset.mem_univ _, ?_⟩
      simp [hv]
  have hEqR' : A'.IsEqRestricted none :=
    { bot_not_final := by simp [A']
      sink_rule_mem := fun σ ↦
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨σ, Finset.mem_univ σ, rfl⟩)
      sink_rule_wt := fun _ ↦ rfl
      target_bot_only_sink := fun r' hr' htg ↦ by
        rcases Finset.mem_union.mp hr' with hns | hsk
        · obtain ⟨r, _, hr_ne, assign, hv, rfl⟩ := (hmem_nonSink r').mp hns
          cases htg
        · obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hsk
          exact ⟨σ, rfl⟩
      unique_non_sink := fun r' hr' htg p hp ↦ by
        rcases Finset.mem_union.mp hr' with hns | hsk
        · obtain ⟨r, hr, hr_ne, assign, hv, rfl⟩ := (hmem_nonSink r').mp hns
          have hp_r : p ∈ r.lhs.posVar := by simpa [mkRule', posVar_substAtVars_var_zd] using hp
          obtain ⟨p₀, ⟨hrel₀, hne₀⟩, huniq⟩ := hEqR.unique_non_sink r hr hr_ne p hp_r
          refine ⟨p₀, ⟨?_, ?_⟩, ?_⟩
          · rw [Rule.mem_equivClass_iff] at hrel₀ ⊢
            exact ⟨by simpa [mkRule', posVar_substAtVars_var_zd] using hrel₀.1, hrel₀.2⟩
          · have hp₀_pos : p₀ ∈ r.lhs.posVar := (Rule.mem_equivClass_iff r p p₀).mp hrel₀ |>.1
            have hp₀_ns : p₀ ∈ P_ns r := Finset.mem_filter.mpr ⟨hp₀_pos, hne₀⟩
            dsimp only [mkRule']
            rw [varAt_substAtVars_var_zd]
            simp only [hp₀_pos, ↓reduceIte, mkLhsState, hp₀_ns, ↓reduceDIte]
            split
            · simp
            · rename_i hnone
              have hsome := (RankedTree.mem_posVar_iff_isSome_varAt r.lhs p₀).mp hp₀_pos
              rw [hnone] at hsome; cases hsome
          · rintro p₁ ⟨hrel₁, hne₁⟩
            rw [Rule.mem_equivClass_iff] at hrel₁
            have hp₁_pos : p₁ ∈ r.lhs.posVar := by
              simpa [mkRule', posVar_substAtVars_var_zd] using hrel₁.1
            refine huniq p₁ ⟨(Rule.mem_equivClass_iff r p p₁).mpr ⟨hp₁_pos, hrel₁.2⟩, ?_⟩
            intro hbot₁
            apply hne₁
            have hp₁_not_ns : p₁ ∉ P_ns r := by simp [P_ns, hbot₁]
            dsimp only [mkRule']
            rw [varAt_substAtVars_var_zd]
            simp [hp₁_pos, mkLhsState, hp₁_not_ns]
        · obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hsk
          exact (htg rfl).elim }
  -- Shared helper: every sink run of `A` has zero exponent vector.
  have hvec_sink : ∀ ρ₀ : PreRun rk Q, PreRun.IsValidRun A.rules ρ₀ →
      ρ₀.target = bot → runWeightVec wtVec ρ₀ = 0 := by
    intro ρ₀ hval₀ hbot₀
    rw [WTAh.eq_sinkRun_of_target_eq_bot hEqR hval₀ hbot₀]
    have aux : ∀ t : GroundTree rk, runWeightVec wtVec (WTAh.sinkRun bot t) = 0 := by
      intro t
      induction t with
      | var e => exact Empty.elim e
      | node σ ch iht =>
        funext i
        rw [WTAh.sinkRun_node, runWeightVec, hwtVec_sink σ]
        simp only [Pi.zero_apply, zero_add]
        refine Finset.sum_eq_zero fun ⟨p, hp⟩ _ ↦ ?_
        cases p with
        | nil => rw [Rule.mkWTA_lhs] at hp; exact (RankedTree.nil_notMem_posVar_node _ _ hp).elim
        | cons a q' =>
          have ha : a < rk σ := ((RankedTree.cons_mem_posVar_node_iff σ _ a q').mp hp).1
          have hq' : q' = [] := Finset.mem_singleton.mp
            ((RankedTree.cons_mem_posVar_node_iff σ _ a q').mp hp).2
          subst hq'
          simp [ha, iht ⟨a, ha⟩]
    exact aux ρ₀.yield
  -- Core invariant of `forgetRun := PreRun.mapState forgetState`.
  have hforget_inv : ∀ ρ' : PreRun rk Q', PreRun.IsValidRun A'.rules ρ' →
      PreRun.IsValidRun A.rules (ρ'.mapState forgetState) ∧
      A'.runWeight ρ' = A.runWeight (ρ'.mapState forgetState) ∧
      (∀ (q : { q : Q // q ≠ bot }) (v : ValidVec), ρ'.target = some (q, v) →
        truncOfNat (runWeightVec wtVec (ρ'.mapState forgetState)) = v.1) ∧
      A'.runWeight ρ' ≠ 0 := by
    intro ρ'
    induction ρ' with
    | mk r' sub' ih =>
      intro hval'
      have hmk' := (PreRun.isValidRun_mk A'.rules r' sub').mp hval'
      rcases Finset.mem_union.mp hmk'.1 with hns | hsk
      · obtain ⟨r, hr, hr_ne, assign, hv, rfl⟩ := (hmem_nonSink r').mp hns
        have hfg_r : (mkRule' r hr_ne assign hv).mapState forgetState = r :=
          hmkRule'_forget r hr_ne assign hv
        have hih : ∀ p (hp : p ∈ (mkRule' r hr_ne assign hv).lhs.posVar),
            PreRun.IsValidRun A.rules ((sub' p hp).mapState forgetState) ∧
            A'.runWeight (sub' p hp) = A.runWeight ((sub' p hp).mapState forgetState) ∧
            (∀ q v, (sub' p hp).target = some (q, v) →
              truncOfNat (runWeightVec wtVec ((sub' p hp).mapState forgetState)) = v.1) ∧
            A'.runWeight (sub' p hp) ≠ 0 :=
          fun p hp ↦ ih p hp (hmk'.2.2.2 p hp)
        have hval_fg : PreRun.IsValidRun A.rules
            ((PreRun.mk (mkRule' r hr_ne assign hv) sub').mapState forgetState) := by
          rw [PreRun.mapState_mk, PreRun.isValidRun_mk]
          refine ⟨by rw [hfg_r]; exact hr, ?_, ?_, fun p _ ↦ (hih p _).1⟩
          · intro p hp
            have hp' : p ∈ (mkRule' r hr_ne assign hv).lhs.posVar := by
              simpa [Rule.mapState_lhs, RankedTree.posVar_mapVar] using hp
            rw [Rule.mapState_lhs, RankedTree.varAt_mapVar, hmk'.2.1 p hp', Option.map_some,
              PreRun.target_mapState]
          · intro p₁ hp₁ p₂ hp₂ hrel
            rw [PreRun.yield_mapState, PreRun.yield_mapState]
            exact hmk'.2.2.1 p₁ _ p₂ _ hrel
        have hwt_fg : A'.runWeight (PreRun.mk (mkRule' r hr_ne assign hv) sub') =
            A.runWeight ((PreRun.mk (mkRule' r hr_ne assign hv) sub').mapState forgetState) := by
          rw [PreRun.mapState_mk, WTAh.runWeight_mk, WTAh.runWeight_mk]
          have hwt_r : A'.wt (mkRule' r hr_ne assign hv) =
              A.wt ((mkRule' r hr_ne assign hv).mapState forgetState) := rfl
          rw [hwt_r]; congr 1
          refine Finset.prod_bij (fun p _ ↦
              ⟨p.1, by simp [Rule.mapState_lhs, RankedTree.posVar_mapVar]⟩)
            (fun _ _ ↦ Finset.mem_attach _ _) (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
            (fun ⟨p, hp⟩ _ ↦ ⟨⟨p, by simpa [Rule.mapState_lhs, RankedTree.posVar_mapVar] using hp⟩,
              Finset.mem_attach _ _, rfl⟩)
            (fun ⟨p, hp⟩ _ ↦ (hih p hp).2.1)
        have htrunc : truncOfNat (runWeightVec wtVec
            ((PreRun.mk (mkRule' r hr_ne assign hv) sub').mapState forgetState)) =
            sumVec r assign := by
          funext i
          apply Fin.ext
          rw [PreRun.mapState_mk]
          dsimp only [truncOfNat, sumVec, runWeightVec]
          have hwt_r : wtVec ((mkRule' r hr_ne assign hv).mapState forgetState) i = wtVec r i :=
            congrArg (fun x ↦ wtVec x i) hfg_r
          rw [hwt_r]
          have hpos_r : ((mkRule' r hr_ne assign hv).mapState forgetState).lhs.posVar =
              r.lhs.posVar := congrArg (fun x : Rule rk Q ↦ x.lhs.posVar) hfg_r
          have hbij :
              (∑ p ∈ ((mkRule' r hr_ne assign hv).mapState forgetState).lhs.posVar.attach,
                runWeightVec wtVec ((sub' p.1 _).mapState forgetState) i) =
              ∑ p ∈ r.lhs.posVar.attach,
                runWeightVec wtVec ((sub' p.1 (by
                  dsimp only [mkRule']; rw [posVar_substAtVars_var_zd]; exact p.2)).mapState
                  forgetState) i :=
            Finset.sum_bij (fun p _ ↦ ⟨p.1, hpos_r ▸ p.2⟩) (fun _ _ ↦ Finset.mem_attach _ _)
              (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
              (fun ⟨p, hp⟩ _ ↦ ⟨⟨p, hpos_r.symm ▸ hp⟩, Finset.mem_attach _ _, rfl⟩)
              (fun _ _ ↦ rfl)
          rw [hbij]
          have hwt_min : min (wtVec r i) u = wtVec r i := by
            refine Nat.min_eq_left ?_
            dsimp only [wtVec]
            by_cases h : A.wt r ∈ S_wt
            · simp only [h, ↓reduceDIte]; split_ifs <;> omega
            · simp only [h, ↓reduceDIte]; exact Nat.zero_le u
          rw [← min_add_sum_min u (wtVec r i) r.lhs.posVar.attach
            (fun p ↦ runWeightVec wtVec ((sub' p.1 (by
              dsimp only [mkRule']; rw [posVar_substAtVars_var_zd]; exact p.2)).mapState
              forgetState) i), hwt_min]
          congr 2
          let emb : { p // p ∈ P_ns r } → { p // p ∈ r.lhs.posVar } :=
            fun p ↦ ⟨p.1, (Finset.mem_filter.mp p.2).1⟩
          have hemb_inj : Function.Injective emb := fun a b h ↦ Subtype.ext (Subtype.mk.inj h)
          have hsub_sum :
              ∑ p ∈ r.lhs.posVar.attach,
                min (runWeightVec wtVec ((sub' p.1 (by
                  dsimp only [mkRule']; rw [posVar_substAtVars_var_zd]
                  exact p.2)).mapState forgetState) i) u =
              ∑ p ∈ (P_ns r).attach,
                min (runWeightVec wtVec ((sub' p.1 (by
                  dsimp only [mkRule']; rw [posVar_substAtVars_var_zd]
                  exact (Finset.mem_filter.mp p.2).1)).mapState forgetState) i) u := by
            symm
            rw [← Finset.sum_image (f := fun p : { p // p ∈ r.lhs.posVar } ↦
              min (runWeightVec wtVec ((sub' p.1 (by
                dsimp only [mkRule']; rw [posVar_substAtVars_var_zd]
                exact p.2)).mapState forgetState) i) u)
              (fun _ _ _ _ h ↦ hemb_inj h)]
            refine Finset.sum_subset (Finset.subset_univ _) ?_
            intro ⟨p, hp⟩ _ hnot
            have hp_not_ns : p ∉ P_ns r := fun hmem ↦
              hnot (Finset.mem_image.mpr ⟨⟨p, hmem⟩, Finset.mem_attach _ _, rfl⟩)
            have hp' : p ∈ (mkRule' r hr_ne assign hv).lhs.posVar := by
              dsimp only [mkRule']; rw [posVar_substAtVars_var_zd]; exact hp
            have hbot_p : (sub' p hp').target = none := by
              have hv' := hmk'.2.1 p hp'
              dsimp only [mkRule'] at hv'
              rw [varAt_substAtVars_var_zd] at hv'
              simp only [hp, ↓reduceIte, mkLhsState, hp_not_ns, ↓reduceDIte] at hv'
              exact Option.some.inj hv'.symm
            have htg_bot : ((sub' p hp').mapState forgetState).target = bot := by
              rw [PreRun.target_mapState, hbot_p]
            rw [hvec_sink _ (hih p hp').1 htg_bot]
            simp
          rw [hsub_sum]
          refine Finset.sum_congr rfl fun ⟨p, hp_ns⟩ _ ↦ ?_
          have hp_r : p ∈ r.lhs.posVar := (Finset.mem_filter.mp hp_ns).1
          have hp' : p ∈ (mkRule' r hr_ne assign hv).lhs.posVar := by
            dsimp only [mkRule']; rw [posVar_substAtVars_var_zd]; exact hp_r
          have hv' := hmk'.2.1 p hp'
          dsimp only [mkRule'] at hv'
          rw [varAt_substAtVars_var_zd] at hv'
          simp only [hp_r, ↓reduceIte, mkLhsState, hp_ns, ↓reduceDIte] at hv'
          split at hv'
          · rename_i q_p hvp
            have htg' : (sub' p hp').target =
                some (⟨q_p, fun hbot ↦ (Finset.mem_filter.mp hp_ns).2
                  (hvp.trans (congrArg some hbot))⟩, assign p hp_ns) := Option.some.inj hv'.symm
            have heq_v := (hih p hp').2.2.1 _ _ htg'
            exact congrArg (fun f : TruncVec ↦ (f i).val) heq_v
          · rename_i hnone
            have hsome := (RankedTree.mem_posVar_iff_isSome_varAt r.lhs p).mp hp_r
            rw [hnone] at hsome; cases hsome
        refine ⟨hval_fg, hwt_fg, ?_, ?_⟩
        · intro q v htg
          have hqv : (⟨r.target, hr_ne⟩, ⟨sumVec r assign, hv⟩) = (q, v) := Option.some.inj htg
          have hv_eq : ⟨sumVec r assign, hv⟩ = v := congrArg Prod.snd hqv
          rw [← hv_eq]
          exact htrunc
        · rw [hwt_fg, ← monoidHom_runWeightVec s A wtVec hwtVec_hom _ hval_fg, ne_eq, ← hu_zero]
          have h1 : (fun i ↦ min (runWeightVec wtVec
              ((PreRun.mk (mkRule' r hr_ne assign hv) sub').mapState forgetState) i) u) =
              fun i ↦ (sumVec r assign i).val := by
            funext i
            exact congrArg (fun f : TruncVec ↦ (f i).val) htrunc
          rw [h1]
          exact hv
      · obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hsk
        have hsink' : PreRun.mk (Rule.mkWTA σ (fun _ ↦ none) none) sub' =
            WTAh.sinkRun none (PreRun.mk (Rule.mkWTA σ (fun _ ↦ none) none) sub').yield :=
          WTAh.eq_sinkRun_of_target_eq_bot hEqR' hval' rfl
        have hfg_sink : ((PreRun.mk (Rule.mkWTA σ (fun _ ↦ none) none) sub').mapState forgetState) =
            WTAh.sinkRun bot (PreRun.mk (Rule.mkWTA σ (fun _ ↦ none) none) sub').yield := by
          have hval_fg : PreRun.IsValidRun A.rules
              ((PreRun.mk (Rule.mkWTA σ (fun _ ↦ none) none) sub').mapState forgetState) := by
            rw [PreRun.mapState_mk, PreRun.isValidRun_mk]
            refine ⟨?_, ?_, ?_, ?_⟩
            · have heq : (Rule.mkWTA (rk := rk) σ (fun _ ↦ (none : Q')) none).mapState
                  forgetState = Rule.mkWTA (rk := rk) σ (fun _ ↦ bot) bot := by
                have hpv :
                    (RankedTree.node (rk := rk) σ fun _ ↦ RankedTree.var (none : Q')).posVar =
                    (RankedTree.node (rk := rk) σ fun _ ↦ RankedTree.var bot).posVar := by
                  simp [RankedTree.posVar_node, RankedTree.posVar_var]
                exact Rule.ext (by simp [Rule.mapState_lhs, Rule.mkWTA_lhs, forgetState]) rfl
                  (by rw [Rule.mapState_equiv, Rule.mkWTA_equiv, Rule.mkWTA_equiv]
                      exact Rule.diagEquiv_congr hpv)
              rw [heq]; exact hEqR.sink_rule_mem σ
            · intro p hp
              have hp' : p ∈ (Rule.mkWTA (rk := rk) σ (fun _ ↦ (none : Q')) none).lhs.posVar := by
                simpa [Rule.mapState_lhs, RankedTree.posVar_mapVar] using hp
              rw [Rule.mapState_lhs, RankedTree.varAt_mapVar, hmk'.2.1 p hp', Option.map_some,
                PreRun.target_mapState]
            · intro p₁ _ p₂ _ hrel
              have h12 : p₁ = p₂ :=
                (Rule.isLinear_iff _).mp (Rule.isLinear_mkLinear _ _ _) (p₁, p₂) hrel
              subst h12; rfl
            · intro p hp; exact (ih p _ (hmk'.2.2.2 p _)).1
          rw [WTAh.eq_sinkRun_of_target_eq_bot hEqR hval_fg rfl, PreRun.yield_mapState]
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hfg_sink]; exact WTAh.isValidRun_sinkRun hEqR _
        · rw [hfg_sink, hsink', WTAh.runWeight_sinkRun hEqR', WTAh.runWeight_sinkRun hEqR]
        · intro _ _ htg
          rw [PreRun.target_mk, Rule.mkWTA_target] at htg
          cases htg
        · rw [hsink', WTAh.runWeight_sinkRun hEqR']; exact one_ne_zero
  -- Now construct the inverse lift from valid nonzero-weight runs of `A` to valid runs of `A'`.
  have hlift : ∀ ρ : PreRun rk Q, PreRun.IsValidRun A.rules ρ → A.runWeight ρ ≠ 0 →
      ∃ ρ' : PreRun rk Q',
        PreRun.IsValidRun A'.rules ρ' ∧
        ρ'.mapState forgetState = ρ := by
    intro ρ
    induction ρ with
    | mk r sub ih =>
      intro hval hne
      have hmk := (PreRun.isValidRun_mk A.rules r sub).mp hval
      by_cases hbot : r.target = bot
      · have hsink := WTAh.eq_sinkRun_of_target_eq_bot hEqR hval hbot
        refine ⟨WTAh.sinkRun none (PreRun.mk r sub).yield, WTAh.isValidRun_sinkRun hEqR' _, ?_⟩
        have hfg_val := (hforget_inv (WTAh.sinkRun none (PreRun.mk r sub).yield)
          (WTAh.isValidRun_sinkRun hEqR' _)).1
        have hfg_tg :
            ((WTAh.sinkRun none (PreRun.mk r sub).yield).mapState forgetState).target = bot := by
          rw [PreRun.target_mapState, WTAh.target_sinkRun]
        rw [WTAh.eq_sinkRun_of_target_eq_bot hEqR hfg_val hfg_tg, PreRun.yield_mapState,
          WTAh.yield_sinkRun, ← hsink]
      · have hsub_ne : ∀ p (hp : p ∈ r.lhs.posVar), A.runWeight (sub p hp) ≠ 0 := by
          intro p hp hzero
          apply hne
          rw [WTAh.runWeight_mk]
          have hp0 : ∏ q ∈ r.lhs.posVar.attach, A.runWeight (sub q.1 q.2) = 0 :=
            Finset.prod_eq_zero (Finset.mem_attach _ ⟨p, hp⟩) hzero
          rw [hp0, mul_zero]
        have hsub_lift : ∀ p (hp : p ∈ r.lhs.posVar),
            ∃ ρ'_p : PreRun rk Q', PreRun.IsValidRun A'.rules ρ'_p ∧
              ρ'_p.mapState forgetState = sub p hp :=
          fun p hp ↦ ih p hp (hmk.2.2.2 p hp) (hsub_ne p hp)
        -- For each `p ∈ P_ns r`, extract the valid vector from `(hsub_lift p _).choose`.
        have hsub_vec : ∀ p (hp : p ∈ P_ns r),
            ∃ (q_p : { q : Q // q ≠ bot }) (v_p : ValidVec),
              (hsub_lift p (Finset.mem_filter.mp hp).1).choose.target = some (q_p, v_p) := by
          intro p hp
          have hp_pos := (Finset.mem_filter.mp hp).1
          have hfg_p := (hsub_lift p hp_pos).choose_spec.2
          have htg_fg : forgetState (hsub_lift p hp_pos).choose.target = (sub p hp_pos).target := by
            rw [← PreRun.target_mapState (f := forgetState), hfg_p]
          cases htg' : (hsub_lift p hp_pos).choose.target with
          | none =>
            rw [htg'] at htg_fg
            have hvar := hmk.2.1 p hp_pos
            rw [← htg_fg] at hvar
            exact absurd hvar (Finset.mem_filter.mp hp).2
          | some qv => exact ⟨qv.1, qv.2, rfl⟩
        let assign : (p : Pos) → p ∈ P_ns r → ValidVec := fun p hp ↦
          (hsub_vec p hp).choose_spec.choose
        -- Show `sumVec r assign = truncOfNat (runWeightVec wtVec (PreRun.mk r sub))`.
        have hsum_eq : sumVec r assign = truncOfNat (runWeightVec wtVec (PreRun.mk r sub)) := by
          funext i
          apply Fin.ext
          dsimp only [sumVec, truncOfNat, runWeightVec]
          have hassign_eq : ∀ p (hp : p ∈ P_ns r),
              ((assign p hp).1 i).val =
                min (runWeightVec wtVec (sub p (Finset.mem_filter.mp hp).1) i) u := by
            intro p hp
            have hp_pos := (Finset.mem_filter.mp hp).1
            have hinv := (hforget_inv _ (hsub_lift p hp_pos).choose_spec.1).2.2.1
              (hsub_vec p hp).choose (assign p hp) (hsub_vec p hp).choose_spec.choose_spec
            rw [(hsub_lift p hp_pos).choose_spec.2] at hinv
            exact (congrArg (fun f : TruncVec ↦ (f i).val) hinv).symm
          have hsum_pns :
              (∑ p ∈ (P_ns r).attach, ((assign p.1 p.2).1 i).val) =
              ∑ p ∈ r.lhs.posVar.attach, min (runWeightVec wtVec (sub p.1 p.2) i) u := by
            have h1 : (∑ p ∈ (P_ns r).attach, ((assign p.1 p.2).1 i).val) =
                ∑ p ∈ (P_ns r).attach,
                  min (runWeightVec wtVec (sub p.1 (Finset.mem_filter.mp p.2).1) i) u :=
              Finset.sum_congr rfl fun ⟨p, hp⟩ _ ↦ hassign_eq p hp
            rw [h1]
            let emb : { p // p ∈ P_ns r } → { p // p ∈ r.lhs.posVar } :=
              fun p ↦ ⟨p.1, (Finset.mem_filter.mp p.2).1⟩
            have hemb_inj : Function.Injective emb := fun a b h ↦ Subtype.ext (Subtype.mk.inj h)
            rw [← Finset.sum_image (f := fun p : { p // p ∈ r.lhs.posVar } ↦
                min (runWeightVec wtVec (sub p.1 p.2) i) u) (fun _ _ _ _ h ↦ hemb_inj h)]
            refine Finset.sum_subset (Finset.subset_univ _) ?_
            intro ⟨p, hp⟩ _ hnot
            have hp_bot : r.lhs.varAt p = some bot := by
              by_contra hne_bot
              have hmem : p ∈ P_ns r := Finset.mem_filter.mpr ⟨hp, hne_bot⟩
              exact hnot (Finset.mem_image.mpr ⟨⟨p, hmem⟩, Finset.mem_attach _ _, rfl⟩)
            have htg_bot : (sub p hp).target = bot :=
              (Option.some.inj (hp_bot.symm.trans (hmk.2.1 p hp))).symm
            rw [hvec_sink (sub p hp) (hmk.2.2.2 p hp) htg_bot]
            simp
          rw [hsum_pns]
          have hwt_min : min (wtVec r i) u = wtVec r i := by
            refine Nat.min_eq_left ?_
            dsimp only [wtVec]
            by_cases h : A.wt r ∈ S_wt
            · simp only [h, ↓reduceDIte]
              split_ifs <;> omega
            · simp only [h, ↓reduceDIte]
              exact Nat.zero_le u
          conv_lhs => rw [← hwt_min]
          rw [min_add_sum_min]
        have hv_ne : monoidHom s (fun i ↦ (sumVec r assign i).val) ≠ 0 := by
          rw [hsum_eq]
          dsimp only [truncOfNat]
          rw [ne_eq, hu_zero, monoidHom_runWeightVec s A wtVec hwtVec_hom _ hval]
          exact hne
        let r' := mkRule' r hbot assign hv_ne
        let sub' : (p : Pos) → p ∈ r'.lhs.posVar → PreRun rk Q' := fun p hp ↦
          (hsub_lift p (by simpa [r', mkRule', posVar_substAtVars_var_zd] using hp)).choose
        refine ⟨PreRun.mk r' sub', ?_, ?_⟩
        · rw [PreRun.isValidRun_mk]
          refine ⟨Finset.mem_union_left _
              ((hmem_nonSink r').mpr ⟨r, hmk.1, hbot, assign, hv_ne, rfl⟩),
            ?_, ?_, fun p hp ↦ (hsub_lift p _).choose_spec.1⟩
          · intro p hp
            have hp_r : p ∈ r.lhs.posVar := by
              simpa [r', mkRule', posVar_substAtVars_var_zd] using hp
            dsimp only [r', mkRule', sub']
            rw [varAt_substAtVars_var_zd]
            simp only [hp_r, ↓reduceIte, mkLhsState]
            by_cases hns : p ∈ P_ns r
            · simp only [hns, ↓reduceDIte]
              have htg_p := (hsub_vec p hns).choose_spec.choose_spec
              rw [htg_p]
              have hfg_p := (hsub_lift p hp_r).choose_spec.2
              have hfg_t : (hsub_vec p hns).choose.1 = (sub p hp_r).target := by
                have h1 := congrArg PreRun.target hfg_p
                rw [PreRun.target_mapState, htg_p] at h1; exact h1
              split
              · rename_i q_p hvp
                have hqp_eq : q_p = (hsub_vec p hns).choose.1 := Option.some.inj
                  (hvp.symm.trans ((hmk.2.1 p hp_r).trans (congrArg some hfg_t.symm)))
                congr 2; exact Prod.ext (Subtype.ext hqp_eq) rfl
              · rename_i hnone
                have hsome := (RankedTree.mem_posVar_iff_isSome_varAt r.lhs p).mp hp_r
                rw [hnone] at hsome; cases hsome
            · simp only [hns, ↓reduceDIte]
              have hp_bot : r.lhs.varAt p = some bot := by
                simpa [P_ns, hp_r] using hns
              have htg_bot : (sub p hp_r).target = bot :=
                (Option.some.inj (hp_bot.symm.trans (hmk.2.1 p hp_r))).symm
              cases htg' : (hsub_lift p hp_r).choose.target with
              | none => rfl
              | some qv =>
                exfalso
                have h1 := congrArg PreRun.target (hsub_lift p hp_r).choose_spec.2
                rw [PreRun.target_mapState, htg'] at h1
                exact qv.1.2 (h1.trans htg_bot)
          · intro p₁ hp₁ p₂ hp₂ hrel
            have hp₁_r : p₁ ∈ r.lhs.posVar := by
              simpa [r', mkRule', posVar_substAtVars_var_zd] using hp₁
            have hp₂_r : p₂ ∈ r.lhs.posVar := by
              simpa [r', mkRule', posVar_substAtVars_var_zd] using hp₂
            rw [← PreRun.yield_mapState forgetState (sub' p₁ hp₁),
              ← PreRun.yield_mapState forgetState (sub' p₂ hp₂)]
            dsimp only [sub']
            rw [(hsub_lift p₁ hp₁_r).choose_spec.2, (hsub_lift p₂ hp₂_r).choose_spec.2]
            exact hmk.2.2.1 p₁ hp₁_r p₂ hp₂_r hrel
        · rw [PreRun.mapState_mk]
          refine PreRun.mk_eq_of_eq (hmkRule'_forget r hbot assign hv_ne) fun p hp₁ hp₂ ↦ ?_
          exact (hsub_lift p hp₂).choose_spec.2
  -- Uniqueness of `ρ'` given `ρ'.mapState forgetState = ρ`!
  have hforget_inj : ∀ (ρ'₁ ρ'₂ : PreRun rk Q'),
      PreRun.IsValidRun A'.rules ρ'₁ → PreRun.IsValidRun A'.rules ρ'₂ →
      ρ'₁.mapState forgetState = ρ'₂.mapState forgetState → ρ'₁ = ρ'₂ := by
    intro ρ'₁
    induction ρ'₁ with
    | mk r'₁ sub'₁ ih =>
      intro ρ'₂ hval₁ hval₂ hfg_eq
      cases ρ'₂ with
      | mk r'₂ sub'₂ =>
        have hmk₁ := (PreRun.isValidRun_mk A'.rules r'₁ sub'₁).mp hval₁
        have hmk₂ := (PreRun.isValidRun_mk A'.rules r'₂ sub'₂).mp hval₂
        have hr_fg : r'₁.mapState forgetState = r'₂.mapState forgetState := by
          have := congrArg PreRun.rootRule hfg_eq
          exact this
        rcases Finset.mem_union.mp hmk₁.1 with hns₁ | hsk₁
        · rcases Finset.mem_union.mp hmk₂.1 with hns₂ | hsk₂
          · obtain ⟨r₁, hr₁, hr₁_ne, assign₁, hv₁, rfl⟩ := (hmem_nonSink r'₁).mp hns₁
            obtain ⟨r₂, hr₂, hr₂_ne, assign₂, hv₂, rfl⟩ := (hmem_nonSink r'₂).mp hns₂
            rw [hmkRule'_forget, hmkRule'_forget] at hr_fg
            subst hr_fg
            have hsub_eq : ∀ p (hp₁ : p ∈ (mkRule' r₁ hr₁_ne assign₁ hv₁).lhs.posVar)
                (hp₂ : p ∈ (mkRule' r₁ hr₂_ne assign₂ hv₂).lhs.posVar),
                sub'₁ p hp₁ = sub'₂ p hp₂ := by
              intro p hp₁ hp₂
              refine ih p hp₁ (sub'₂ p hp₂) (hmk₁.2.2.2 p hp₁) (hmk₂.2.2.2 p hp₂) ?_
              have h1 : ((PreRun.mk (mkRule' r₁ hr₁_ne assign₁ hv₁) sub'₁).mapState forgetState) =
                  ((PreRun.mk (mkRule' r₁ hr₂_ne assign₂ hv₂) sub'₂).mapState forgetState) := hfg_eq
              have hp1' : p ∈ ((mkRule' r₁ hr₁_ne assign₁ hv₁).mapState
                  forgetState).lhs.posVar := by
                simpa [Rule.mapState_lhs, RankedTree.posVar_mapVar] using hp₁
              have hp2' : p ∈ ((mkRule' r₁ hr₂_ne assign₂ hv₂).mapState
                  forgetState).lhs.posVar := by
                simpa [Rule.mapState_lhs, RankedTree.posVar_mapVar] using hp₂
              have hch : ∀ {r_a r_b : Rule rk Q}
                  {s_a : (p : Pos) → p ∈ r_a.lhs.posVar → PreRun rk Q}
                  {s_b : (p : Pos) → p ∈ r_b.lhs.posVar → PreRun rk Q},
                  PreRun.mk r_a s_a = PreRun.mk r_b s_b →
                  ∀ p (ha : p ∈ r_a.lhs.posVar) (hb : p ∈ r_b.lhs.posVar), s_a p ha = s_b p hb := by
                intro _ _ _ _ heq _ _ _; cases heq; rfl
              exact hch h1 p hp1' hp2'
            have hassign_eq : assign₁ = assign₂ := by
              funext p hp
              have hp_r := (Finset.mem_filter.mp hp).1
              have hp₁ : p ∈ (mkRule' r₁ hr₁_ne assign₁ hv₁).lhs.posVar := by
                dsimp only [mkRule']; rw [posVar_substAtVars_var_zd]; exact hp_r
              have hp₂ : p ∈ (mkRule' r₁ hr₂_ne assign₂ hv₂).lhs.posVar := by
                dsimp only [mkRule']; rw [posVar_substAtVars_var_zd]; exact hp_r
              have hv1 := hmk₁.2.1 p hp₁
              rw [congrArg PreRun.target (hsub_eq p hp₁ hp₂), ← hmk₂.2.1 p hp₂] at hv1
              dsimp only [mkRule'] at hv1
              rw [varAt_substAtVars_var_zd, varAt_substAtVars_var_zd] at hv1
              simp only [hp_r, ↓reduceIte, mkLhsState, hp, ↓reduceDIte] at hv1
              split at hv1
              · exact congrArg Prod.snd (Option.some.inj (Option.some.inj hv1))
              · rename_i hnone
                have hsome := (RankedTree.mem_posVar_iff_isSome_varAt r₁.lhs p).mp
                  (Finset.mem_filter.mp hp).1
                rw [hnone] at hsome; cases hsome
            subst hassign_eq
            exact PreRun.mk_eq_of_eq rfl hsub_eq
          · obtain ⟨r₁, _, hr₁_ne, assign₁, hv₁, rfl⟩ := (hmem_nonSink r'₁).mp hns₁
            obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hsk₂
            exfalso
            have ht := congrArg Rule.target hr_fg
            rw [hmkRule'_forget] at ht
            exact hr₁_ne ht
        · rcases Finset.mem_union.mp hmk₂.1 with hns₂ | hsk₂
          · obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hsk₁
            obtain ⟨r₂, _, hr₂_ne, assign₂, hv₂, rfl⟩ := (hmem_nonSink r'₂).mp hns₂
            exfalso
            have ht := congrArg Rule.target hr_fg
            rw [hmkRule'_forget] at ht
            exact hr₂_ne ht.symm
          · obtain ⟨σ₁, _, rfl⟩ := Finset.mem_image.mp hsk₁
            obtain ⟨σ₂, _, rfl⟩ := Finset.mem_image.mp hsk₂
            have hy : (PreRun.mk (Rule.mkWTA σ₁ (fun _ ↦ none) none) sub'₁).yield =
                (PreRun.mk (Rule.mkWTA σ₂ (fun _ ↦ none) none) sub'₂).yield := by
              rw [← PreRun.yield_mapState forgetState, hfg_eq, PreRun.yield_mapState]
            rw [WTAh.eq_sinkRun_of_target_eq_bot hEqR' hval₁ rfl,
              WTAh.eq_sinkRun_of_target_eq_bot hEqR' hval₂ rfl, hy]
  -- Assemble the accepting-run bijection for every `t`.
  have hbij : ∀ t : GroundTree rk,
      ∃ e : { ρ : PreRun rk Q // A.IsAcceptingRun ρ ∧ ρ.yield = t } ≃
            { ρ' : PreRun rk Q' // A'.IsAcceptingRun ρ' ∧ ρ'.yield = t },
        ∀ x, A'.runWeight (e x).1 = A.runWeight x.1 := by
    intro t
    let hto : { ρ : PreRun rk Q // A.IsAcceptingRun ρ ∧ ρ.yield = t } →
        { ρ' : PreRun rk Q' // A'.IsAcceptingRun ρ' ∧ ρ'.yield = t } := fun x ↦
      have hacc := (WTAh.isAcceptingRun_iff A x.1).mp x.2.1
      have h := hlift x.1 hacc.1 hacc.2.1
      ⟨h.choose, (WTAh.isAcceptingRun_iff A' h.choose).mpr ⟨h.choose_spec.1,
        (hforget_inv h.choose h.choose_spec.1).2.2.2, by
          cases htg' : h.choose.target with
          | none =>
            exfalso
            have h1 := congrArg PreRun.target h.choose_spec.2
            rw [PreRun.target_mapState, htg'] at h1
            dsimp only [forgetState] at h1
            exact hEqR.bot_not_final (h1 ▸ hacc.2.2)
          | some qv =>
            have h1 := congrArg PreRun.target h.choose_spec.2
            rw [PreRun.target_mapState, htg'] at h1
            dsimp only [forgetState] at h1
            simp [A', h1, hacc.2.2]⟩,
        by rw [← PreRun.yield_mapState forgetState, h.choose_spec.2, x.2.2]⟩
    let hinv : { ρ' : PreRun rk Q' // A'.IsAcceptingRun ρ' ∧ ρ'.yield = t } →
        { ρ : PreRun rk Q // A.IsAcceptingRun ρ ∧ ρ.yield = t } := fun y ↦
      have hacc' := (WTAh.isAcceptingRun_iff A' y.1).mp y.2.1
      have hfg := hforget_inv y.1 hacc'.1
      ⟨y.1.mapState forgetState, (WTAh.isAcceptingRun_iff A _).mpr ⟨hfg.1,
        by rw [← hfg.2.1]; exact hacc'.2.1, by
          have hfin := hacc'.2.2
          simp only [A', Finset.mem_filter, Finset.mem_univ, true_and] at hfin
          cases htg' : y.1.target with
          | none => rw [htg'] at hfin; cases hfin
          | some qv =>
            rw [htg'] at hfin
            rw [PreRun.target_mapState, htg']
            exact of_decide_eq_true hfin⟩,
        by rw [PreRun.yield_mapState, y.2.2]⟩
    refine ⟨⟨hto, hinv, ?_, ?_⟩, ?_⟩
    · intro x
      apply Subtype.ext
      dsimp only [hinv, hto]
      exact (hlift x.1 ((WTAh.isAcceptingRun_iff A x.1).mp x.2.1).1
        ((WTAh.isAcceptingRun_iff A x.1).mp x.2.1).2.1).choose_spec.2
    · intro y
      apply Subtype.ext
      dsimp only [hto, hinv]
      have hacc' := (WTAh.isAcceptingRun_iff A' y.1).mp y.2.1
      have hfg := hforget_inv y.1 hacc'.1
      have hlift_spec := (hlift (y.1.mapState forgetState) hfg.1
        (by rw [← hfg.2.1]; exact hacc'.2.1)).choose_spec
      exact hforget_inj _ y.1 hlift_spec.1 hacc'.1 hlift_spec.2
    · intro x
      have hacc' := (WTAh.isAcceptingRun_iff A' (hto x).1).mp (hto x).2.1
      have hmap : (hto x).1.mapState forgetState = x.1 :=
        (hlift x.1 ((WTAh.isAcceptingRun_iff A x.1).mp x.2.1).1
          ((WTAh.isAcceptingRun_iff A x.1).mp x.2.1).2.1).choose_spec.2
      exact (hforget_inv (hto x).1 hacc'.1).2.1.trans (congrArg A.runWeight hmap)
  -- Assemble the clauses of Lemma `lm:zero-divizors`.
  refine ⟨Q', inferInstance, inferInstance, A', none, hEqR', ?_, ?_, hbij, ?_, ?_⟩
  · rw [WTAh.avoidsZeroDivisors_iff]
    intro ρ' hval'
    exact (hforget_inv ρ' hval').2.2.2
  · funext t
    rw [WTAh.series_eq_sum_acceptingRuns, WTAh.series_eq_sum_acceptingRuns]
    obtain ⟨e, he_wt⟩ := hbij t
    symm
    refine Finset.sum_bij (fun ρ hρ ↦ (e ⟨ρ, (WTAh.mem_acceptingRuns A t ρ).mp hρ⟩).1)
      ?_ ?_ ?_ ?_
    · intro ρ hρ
      exact (WTAh.mem_acceptingRuns A' t _).mpr (e ⟨ρ, (WTAh.mem_acceptingRuns A t ρ).mp hρ⟩).2
    · intro ρ₁ h₁ ρ₂ h₂ heq
      have hsub : e ⟨ρ₁, (WTAh.mem_acceptingRuns A t ρ₁).mp h₁⟩ =
          e ⟨ρ₂, (WTAh.mem_acceptingRuns A t ρ₂).mp h₂⟩ := Subtype.ext heq
      exact congrArg Subtype.val (e.injective hsub)
    · intro ρ' hρ'
      let y : { ρ' : PreRun rk Q' // A'.IsAcceptingRun ρ' ∧ ρ'.yield = t } :=
        ⟨ρ', (WTAh.mem_acceptingRuns A' t ρ').mp hρ'⟩
      refine ⟨(e.symm y).1, (WTAh.mem_acceptingRuns A t _).mpr (e.symm y).2, ?_⟩
      exact congrArg Subtype.val (e.apply_symm_apply y)
    · intro ρ hρ
      exact (he_wt ⟨ρ, (WTAh.mem_acceptingRuns A t ρ).mp hρ⟩).symm
  · intro hunamb
    rw [WTAh.isUnambiguous_iff] at hunamb ⊢
    intro t ρ'₁ ρ'₂ hacc'₁ hacc'₂ hy₁ hy₂
    obtain ⟨e, _⟩ := hbij t
    let h1 := e.symm ⟨ρ'₁, hacc'₁, hy₁⟩
    let h2 := e.symm ⟨ρ'₂, hacc'₂, hy₂⟩
    have h12 : h1 = h2 := Subtype.ext (hunamb t h1.1 h2.1 h1.2.1 h2.2.1 h1.2.2 h2.2.2)
    have happly := congrArg (fun x ↦ (e x).1) h12
    simpa [h1, h2] using happly
  · intro hA_wta r' hr' htg
    rcases Finset.mem_union.mp hr' with hns | hsk
    · obtain ⟨r, hr, hr_ne, assign, hv, rfl⟩ := (hmem_nonSink r').mp hns
      obtain ⟨hlin, hd, hnobot⟩ := hA_wta r hr hr_ne
      refine ⟨(Rule.isLinear_iff _).mpr ((Rule.isLinear_iff r).mp hlin),
        isDepthOne_substAtVars_var_zd r (mkLhsState r assign) _ hd, ?_⟩
      intro p hp
      have hp_r : p ∈ r.lhs.posVar := by simpa [mkRule', posVar_substAtVars_var_zd] using hp
      have hp_ns : p ∈ P_ns r := Finset.mem_filter.mpr ⟨hp_r, hnobot p hp_r⟩
      dsimp only [mkRule']
      rw [varAt_substAtVars_var_zd]
      simp only [hp_r, ↓reduceIte, mkLhsState, hp_ns, ↓reduceDIte]
      split
      · simp
      · rename_i hnone
        have hsome := (RankedTree.mem_posVar_iff_isSome_varAt r.lhs p).mp hp_r
        rw [hnone] at hsome; cases hsome
    · obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hsk
      exact (htg rfl).elim

/-- Lemma (`lm:zero-divizors`, `main.tex:591-631`): for every eq-restricted `WTAh` `A` over a
nontrivial commutative semiring `S`, there exists an equivalent eq-restricted `WTAh` `A'` avoiding
zero-divisors (`∀ ρ', IsValidRun A'.rules ρ' → A'.runWeight ρ' ≠ 0`), together with a
weight-preserving bijection between the accepting runs of `A` and the accepting runs of `A'` for
every ground tree `t` (in particular, `A.IsUnambiguous → A'.IsUnambiguous`). -/
theorem removeZeroDivisors_eqRestricted [Nontrivial S] [Finite Γ] [Finite Q]
    [DecidableEq Γ] [DecidableEq Q]
    (A : WTAh S rk Q) (bot : Q) (hEqR : A.IsEqRestricted bot) :
    ∃ (Q' : Type v) (_ : Fintype Q') (_ : DecidableEq Q') (A' : WTAh S rk Q') (bot' : Q'),
      A'.IsEqRestricted bot' ∧
      A'.AvoidsZeroDivisors ∧
      A'.series = A.series ∧
      (∀ t : GroundTree rk,
        ∃ e : { ρ : PreRun rk Q // A.IsAcceptingRun ρ ∧ ρ.yield = t } ≃
              { ρ' : PreRun rk Q' // A'.IsAcceptingRun ρ' ∧ ρ'.yield = t },
          ∀ x, A'.runWeight (e x).1 = A.runWeight x.1) ∧
      (A.IsUnambiguous → A'.IsUnambiguous) := by
  obtain ⟨Q', hF, hD, A', bot', h1, h2, h3, h4, h5, _⟩ :=
    removeZeroDivisors_eqRestricted_full A bot hEqR
  exact ⟨Q', hF, hD, A', bot', h1, h2, h3, h4, h5⟩

/-- Classical `WTA` version of zero-divisor elimination (does not require `[Nontrivial S]`):
every classical `WTA` `A` over a commutative semiring `S` admits an equivalent classical `WTA` `A'`
avoiding zero-divisors (preserving unambiguity). -/
theorem removeZeroDivisors_isWTA [Finite Γ] [Finite Q] [DecidableEq Γ] [DecidableEq Q]
    (A : WTAh S rk Q) (hWTA : A.IsWTA) :
    ∃ (Q' : Type v) (_ : Fintype Q') (_ : DecidableEq Q') (A' : WTAh S rk Q'),
      A'.IsWTA ∧ A'.AvoidsZeroDivisors ∧ A'.series = A.series ∧
      (A.IsUnambiguous → A'.IsUnambiguous) := by
  classical
  by_cases hnt : Nontrivial S
  · have : Fintype Γ := Fintype.ofFinite Γ
    have : Fintype Q := Fintype.ofFinite Q
    let A_ext : WTAh S rk (Option Q) :=
      { final := A.final.image some
        rules := (A.rules.image (Rule.mapState some)) ∪
          Finset.univ.image fun σ : Γ ↦ Rule.mkWTA σ (fun _ ↦ none) none
        wt := fun r' ↦
          match r'.target with
          | none => 1
          | some _ =>
            ∑ r ∈ A.rules.filter (fun r ↦ r.mapState some = r'), A.wt r }
    have hmap_inj : Function.Injective (Rule.mapState (rk := rk) (some : Q → Option Q)) :=
      rule_mapState_injective (Option.some_injective Q)
    have hEqR_ext : A_ext.IsEqRestricted none :=
      { bot_not_final := by simp [A_ext]
        sink_rule_mem := fun σ ↦
          Finset.mem_union_right _ (Finset.mem_image.mpr ⟨σ, Finset.mem_univ σ, rfl⟩)
        sink_rule_wt := fun _ ↦ rfl
        target_bot_only_sink := fun r' hr' htg ↦ by
          rcases Finset.mem_union.mp hr' with hns | hsk
          · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hns; cases htg
          · obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hsk; exact ⟨σ, rfl⟩
        unique_non_sink := fun r' hr' htg p hp ↦ by
          rcases Finset.mem_union.mp hr' with hns | hsk
          · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hns
            have hlin := ((WTAh.isWTA_iff A).mp hWTA r hr).1
            refine ⟨p, ⟨(Rule.mem_equivClass_iff _ p p).mpr ⟨hp, (r.mapState some).equiv_refl p hp⟩,
              ?_⟩, ?_⟩
            · rw [Rule.mapState_lhs, RankedTree.varAt_mapVar]
              have hsome := (RankedTree.mem_posVar_iff_isSome_varAt r.lhs p).mp
                (by simpa [Rule.mapState_lhs, RankedTree.posVar_mapVar] using hp)
              obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hsome
              simp [hq]
            · rintro p' ⟨hrel, _⟩
              exact ((Rule.isLinear_iff r).mp hlin (p, p')
                ((Rule.mem_equivClass_iff _ p p').mp hrel).2).symm
          · obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hsk; exact (htg rfl).elim }
    have hExt_wta : ∀ r' ∈ A_ext.rules, r'.target ≠ none →
        r'.IsLinear ∧ r'.IsDepthOne ∧ ∀ p ∈ r'.lhs.posVar, r'.lhs.varAt p ≠ some none := by
      intro r' hr' htg
      rcases Finset.mem_union.mp hr' with hns | hsk
      · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hns
        have hw := (WTAh.isWTA_iff A).mp hWTA r hr
        refine ⟨(Rule.mapState_isLinear some r).mpr hw.1,
          (Rule.mapState_isDepthOne some r).mpr hw.2, fun p hp ↦ ?_⟩
        rw [Rule.mapState_lhs, RankedTree.varAt_mapVar]
        have hsome := (RankedTree.mem_posVar_iff_isSome_varAt r.lhs p).mp
          (by simpa [Rule.mapState_lhs, RankedTree.posVar_mapVar] using hp)
        obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hsome
        simp [hq]
      · obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hsk; exact (htg rfl).elim
    -- Show `A_ext` has the exact same series and unambiguity as `A`.
    have hval_ext_iff : ∀ ρ : PreRun rk (Option Q),
        PreRun.IsValidRun A_ext.rules ρ → ρ.target ≠ none →
        ∃ ρ₀ : PreRun rk Q, PreRun.IsValidRun A.rules ρ₀ ∧ ρ₀.mapState some = ρ ∧
          A_ext.runWeight ρ = A.runWeight ρ₀ := by
      intro ρ
      induction ρ with
      | mk r' sub' ih =>
        intro hval htg
        have hmk := (PreRun.isValidRun_mk A_ext.rules r' sub').mp hval
        rcases Finset.mem_union.mp hmk.1 with hns | hsk
        · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hns
          have hpv : (r.mapState some).lhs.posVar = r.lhs.posVar := by
            rw [Rule.mapState_lhs, RankedTree.posVar_mapVar]
          have hsub_ex : ∀ p (hp : p ∈ r.lhs.posVar),
              ∃ ρ₀ : PreRun rk Q, PreRun.IsValidRun A.rules ρ₀ ∧
                ρ₀.mapState some = sub' p (hpv.symm ▸ hp) ∧
                A_ext.runWeight (sub' p (hpv.symm ▸ hp)) = A.runWeight ρ₀ := by
            intro p hp
            have htg_p : (sub' p (hpv.symm ▸ hp)).target ≠ none := by
              intro hbot
              exact (hExt_wta (r.mapState some) hmk.1 htg).2.2 p (hpv.symm ▸ hp)
                ((hmk.2.1 p (hpv.symm ▸ hp)).trans (congrArg some hbot))
            exact ih p (hpv.symm ▸ hp) (hmk.2.2.2 p (hpv.symm ▸ hp)) htg_p
          let sub₀ : (p : Pos) → p ∈ r.lhs.posVar → PreRun rk Q := fun p hp ↦ (hsub_ex p hp).choose
          have hval₀ : PreRun.IsValidRun A.rules (PreRun.mk r sub₀) := by
            rw [PreRun.isValidRun_mk]
            refine ⟨hr, ?_, ?_, fun p hp ↦ (hsub_ex p hp).choose_spec.1⟩
            · intro p hp
              have hv := hmk.2.1 p (hpv.symm ▸ hp)
              rw [← (hsub_ex p hp).choose_spec.2.1, PreRun.target_mapState] at hv
              have hv' : (r.lhs.varAt p).map some = some (some (sub₀ p hp).target) := by
                rw [← RankedTree.varAt_mapVar, ← Rule.mapState_lhs]; exact hv
              cases hvp : r.lhs.varAt p with
              | none => simp [hvp] at hv'
              | some q =>
                simp only [hvp, Option.map_some, Option.some.injEq] at hv'
                exact congrArg some hv'
            · intro p₁ hp₁ p₂ hp₂ hrel
              have hy := hmk.2.2.1 p₁ (hpv.symm ▸ hp₁) p₂ (hpv.symm ▸ hp₂) hrel
              rw [← (hsub_ex p₁ hp₁).choose_spec.2.1, ← (hsub_ex p₂ hp₂).choose_spec.2.1,
                PreRun.yield_mapState, PreRun.yield_mapState] at hy
              exact hy
          refine ⟨PreRun.mk r sub₀, hval₀, ?_, ?_⟩
          · rw [PreRun.mapState_mk]
            exact PreRun.mk_eq_of_eq rfl fun p _ hp₂ ↦
              (hsub_ex p (hpv ▸ hp₂)).choose_spec.2.1
          · rw [WTAh.runWeight_mk, WTAh.runWeight_mk]
            have hwt_r : A_ext.wt (r.mapState some) = A.wt r := by
              have hfilt : A.rules.filter (fun r₀ ↦ r₀.mapState some = r.mapState some) = {r} := by
                ext r₀; simp only [Finset.mem_filter, Finset.mem_singleton]
                exact ⟨fun ⟨_, h⟩ ↦ hmap_inj h, fun h ↦ by subst h; exact ⟨hr, rfl⟩⟩
              dsimp only [A_ext]; rw [Rule.mapState_target, hfilt, Finset.sum_singleton]
            rw [hwt_r]; congr 1
            refine Finset.prod_bij (fun p _ ↦ ⟨p.1, hpv ▸ p.2⟩)
              (fun _ _ ↦ Finset.mem_attach _ _) (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
              (fun ⟨p, hp⟩ _ ↦ ⟨⟨p, hpv.symm ▸ hp⟩, Finset.mem_attach _ _, rfl⟩)
              (fun ⟨p, hp⟩ _ ↦ (hsub_ex p (hpv ▸ hp)).choose_spec.2.2)
        · obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hsk; exact (htg rfl).elim
    have hmap_valid : ∀ ρ₀ : PreRun rk Q, PreRun.IsValidRun A.rules ρ₀ →
        PreRun.IsValidRun A_ext.rules (ρ₀.mapState some) ∧
        A_ext.runWeight (ρ₀.mapState some) = A.runWeight ρ₀ := by
      intro ρ₀
      induction ρ₀ with
      | mk r sub ih =>
        intro hval
        have hmk := (PreRun.isValidRun_mk A.rules r sub).mp hval
        have hval_m : PreRun.IsValidRun A_ext.rules ((PreRun.mk r sub).mapState some) := by
          rw [PreRun.mapState_mk, PreRun.isValidRun_mk]
          refine ⟨Finset.mem_union_left _ (Finset.mem_image.mpr ⟨r, hmk.1, rfl⟩), ?_, ?_, ?_⟩
          · intro p hp
            have hp' : p ∈ r.lhs.posVar := by
              simpa [Rule.mapState_lhs, RankedTree.posVar_mapVar] using hp
            rw [Rule.mapState_lhs, RankedTree.varAt_mapVar, hmk.2.1 p hp', Option.map_some,
              PreRun.target_mapState]
          · intro p₁ hp₁ p₂ hp₂ hrel
            rw [PreRun.yield_mapState, PreRun.yield_mapState]
            exact hmk.2.2.1 p₁ _ p₂ _ hrel
          · intro p hp; exact (ih p _ (hmk.2.2.2 p _)).1
        refine ⟨hval_m, ?_⟩
        rw [PreRun.mapState_mk, WTAh.runWeight_mk, WTAh.runWeight_mk]
        have hwt_r : A_ext.wt (r.mapState some) = A.wt r := by
          have hfilt : A.rules.filter (fun r₀ ↦ r₀.mapState some = r.mapState some) = {r} := by
            ext r₀; simp only [Finset.mem_filter, Finset.mem_singleton]
            exact ⟨fun ⟨_, h⟩ ↦ hmap_inj h, fun h ↦ by subst h; exact ⟨hmk.1, rfl⟩⟩
          dsimp only [A_ext]
          rw [Rule.mapState_target, hfilt, Finset.sum_singleton]
        rw [hwt_r]
        congr 1
        refine Finset.prod_bij (fun p _ ↦ ⟨p.1, by
            simpa [Rule.mapState_lhs, RankedTree.posVar_mapVar] using p.2⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_attach _ _
        · intro a _ b _ h; exact Subtype.ext (Subtype.mk.inj h)
        · intro ⟨p, hp⟩ _
          exact ⟨⟨p, by simpa [Rule.mapState_lhs, RankedTree.posVar_mapVar] using hp⟩,
            Finset.mem_attach _ _, rfl⟩
        · intro ⟨p, hp⟩ _; exact (ih p _ (hmk.2.2.2 p _)).2
    have hmap_run_inj : Function.Injective (PreRun.mapState (rk := rk) (some : Q → Option Q)) :=
      preRun_mapState_injective (Option.some_injective Q)
    have hser_ext : A_ext.series = A.series := by
      funext t
      rw [WTAh.series_eq_sum_acceptingRuns, WTAh.series_eq_sum_acceptingRuns]
      symm
      refine Finset.sum_bij (fun ρ _ ↦ ρ.mapState some) ?_ ?_ ?_ ?_
      · intro ρ hρ
        obtain ⟨hacc, hy⟩ := (WTAh.mem_acceptingRuns A t ρ).mp hρ
        obtain ⟨hval, hne, hfin⟩ := (WTAh.isAcceptingRun_iff A ρ).mp hacc
        rw [WTAh.mem_acceptingRuns, WTAh.isAcceptingRun_iff]
        refine ⟨⟨(hmap_valid ρ hval).1, by rw [(hmap_valid ρ hval).2]; exact hne,
          Finset.mem_image.mpr ⟨ρ.target, hfin, (PreRun.target_mapState (f := some) ρ).symm⟩⟩,
          by rw [PreRun.yield_mapState, hy]⟩
      · intro _ _ _ _ h; exact hmap_run_inj h
      · intro ρ' hρ'
        obtain ⟨hacc', hy'⟩ := (WTAh.mem_acceptingRuns A_ext t ρ').mp hρ'
        obtain ⟨hval', hne', hfin'⟩ := (WTAh.isAcceptingRun_iff A_ext ρ').mp hacc'
        obtain ⟨q, hq_fin, hq_tg⟩ := Finset.mem_image.mp hfin'
        obtain ⟨ρ₀, hval₀, hmap₀, hwt₀⟩ := hval_ext_iff ρ' hval' (by rw [← hq_tg]; simp)
        refine ⟨ρ₀, (WTAh.mem_acceptingRuns A t ρ₀).mpr ⟨(WTAh.isAcceptingRun_iff A ρ₀).mpr
          ⟨hval₀, by rw [← hwt₀]; exact hne', ?_⟩, ?_⟩, hmap₀⟩
        · have h1 : some ρ₀.target = some q := by
            rw [← PreRun.target_mapState (f := some), hmap₀, hq_tg]
          rw [Option.some.inj h1]; exact hq_fin
        · rw [← PreRun.yield_mapState some, hmap₀, hy']
      · intro ρ hρ
        exact (hmap_valid ρ ((WTAh.isAcceptingRun_iff A ρ).mp
          ((WTAh.mem_acceptingRuns A t ρ).mp hρ).1).1).2.symm
    have hunamb_ext : A.IsUnambiguous → A_ext.IsUnambiguous := by
      intro hu
      rw [WTAh.isUnambiguous_iff] at hu ⊢
      intro t ρ'₁ ρ'₂ hacc₁ hacc₂ hy₁ hy₂
      obtain ⟨hval₁, hne₁, hfin₁⟩ := (WTAh.isAcceptingRun_iff A_ext ρ'₁).mp hacc₁
      obtain ⟨hval₂, hne₂, hfin₂⟩ := (WTAh.isAcceptingRun_iff A_ext ρ'₂).mp hacc₂
      obtain ⟨q₁, hq₁, htg₁⟩ := Finset.mem_image.mp hfin₁
      obtain ⟨q₂, hq₂, htg₂⟩ := Finset.mem_image.mp hfin₂
      obtain ⟨ρ₁, hv₁, hm₁, hw₁⟩ := hval_ext_iff ρ'₁ hval₁ (by rw [← htg₁]; simp)
      obtain ⟨ρ₂, hv₂, hm₂, hw₂⟩ := hval_ext_iff ρ'₂ hval₂ (by rw [← htg₂]; simp)
      have ha₁ : A.IsAcceptingRun ρ₁ := (WTAh.isAcceptingRun_iff A ρ₁).mpr ⟨hv₁, hw₁ ▸ hne₁, by
        have h1 : some ρ₁.target = some q₁ := by
          rw [← PreRun.target_mapState (f := some), hm₁, htg₁]
        rw [Option.some.inj h1]; exact hq₁⟩
      have ha₂ : A.IsAcceptingRun ρ₂ := (WTAh.isAcceptingRun_iff A ρ₂).mpr ⟨hv₂, hw₂ ▸ hne₂, by
        have h2 : some ρ₂.target = some q₂ := by
          rw [← PreRun.target_mapState (f := some), hm₂, htg₂]
        rw [Option.some.inj h2]; exact hq₂⟩
      have heq := hu t ρ₁ ρ₂ ha₁ ha₂
        (by rw [← PreRun.yield_mapState some, hm₁, hy₁])
        (by rw [← PreRun.yield_mapState some, hm₂, hy₂])
      rw [← hm₁, ← hm₂, heq]
    -- Apply `removeZeroDivisors_eqRestricted_full` to `A_ext` and strip `bot_zd`!
    obtain ⟨Q_zd, hF_zd, hD_zd, A_zd, bot_zd, hEqR_zd, hzd_zd, hser_zd, _, hunamb_zd, hWTA_zd⟩ :=
      removeZeroDivisors_eqRestricted_full A_ext none hEqR_ext
    have hns_wta := hWTA_zd hExt_wta
    let Q_fin := { q : Q_zd // q ≠ bot_zd }
    let liftState (r : Rule rk Q_zd) (hr_ne : r.target ≠ bot_zd)
        (hnobot : ∀ p ∈ r.lhs.posVar, r.lhs.varAt p ≠ some bot_zd) (p : Pos) : Q_fin :=
      if hp : p ∈ r.lhs.posVar then
        match hv : r.lhs.varAt p with
        | some q => ⟨q, fun hbot ↦ hnobot p hp (hv.trans (congrArg some hbot))⟩
        | none => False.elim (by
            have hs := (RankedTree.mem_posVar_iff_isSome_varAt r.lhs p).mp hp
            rw [hv] at hs; cases hs)
      else ⟨r.target, hr_ne⟩
    let liftRule' (r : Rule rk Q_zd) (hr_ne : r.target ≠ bot_zd)
        (hnobot : ∀ p ∈ r.lhs.posVar, r.lhs.varAt p ≠ some bot_zd) : Rule rk Q_fin :=
      substRuleVarsZD r (liftState r hr_ne hnobot) ⟨r.target, hr_ne⟩
    have hliftRule'_val : ∀ (r : Rule rk Q_zd) (hr_ne : r.target ≠ bot_zd)
        (hnobot : ∀ p ∈ r.lhs.posVar, r.lhs.varAt p ≠ some bot_zd),
        (liftRule' r hr_ne hnobot).mapState Subtype.val = r := by
      intro r hr_ne hnobot
      refine Rule.ext ?_ rfl rfl
      simp only [Rule.mapState_lhs, liftRule', mapVar_substAtVars_var_zd]
      refine substAtVars_varAt_eq_self r.lhs _ fun p hp ↦ ?_
      dsimp only [liftState]
      simp only [hp, ↓reduceDIte]
      split
      · rename_i q hvp; exact hvp
      · rename_i hnone
        have hs := (RankedTree.mem_posVar_iff_isSome_varAt r.lhs p).mp hp
        rw [hnone] at hs; cases hs
    let B' : WTAh S rk Q_fin :=
      { final := Finset.univ.filter fun q : Q_fin ↦ q.1 ∈ A_zd.final
        rules := (A_zd.rules.filter fun r ↦ r.target ≠ bot_zd).attach.image fun ⟨r, hr⟩ ↦
          have hr' := Finset.mem_filter.mp hr
          liftRule' r hr'.2 (hns_wta r hr'.1 hr'.2).2.2
        wt := fun r' ↦ A_zd.wt (r'.mapState Subtype.val) }
    have hB'_wta : B'.IsWTA := by
      rw [WTAh.isWTA_iff]
      intro r' hr'
      simp only [B', Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
        Finset.mem_filter] at hr'
      obtain ⟨r, ⟨hr, hr_ne⟩, rfl⟩ := hr'
      obtain ⟨hlin, hd, hnobot⟩ := hns_wta r hr hr_ne
      exact ⟨(Rule.isLinear_iff _).mpr ((Rule.isLinear_iff r).mp hlin),
        isDepthOne_substAtVars_var_zd r (liftState r hr_ne hnobot) _ hd⟩
    have hval_B' : ∀ ρ' : PreRun rk Q_fin, PreRun.IsValidRun B'.rules ρ' →
        PreRun.IsValidRun A_zd.rules (ρ'.mapState Subtype.val) ∧
        B'.runWeight ρ' = A_zd.runWeight (ρ'.mapState Subtype.val) := by
      intro ρ'
      induction ρ' with
      | mk r' sub' ih =>
        intro hval'
        have hmk' := (PreRun.isValidRun_mk B'.rules r' sub').mp hval'
        have hr'_mem := hmk'.1
        simp only [B', Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
          Finset.mem_filter] at hr'_mem
        obtain ⟨r, ⟨hr, hr_ne⟩, rfl⟩ := hr'_mem
        have hfg := hliftRule'_val r hr_ne (hns_wta r hr hr_ne).2.2
        have hval_zd : PreRun.IsValidRun A_zd.rules ((PreRun.mk _ sub').mapState Subtype.val) := by
          rw [PreRun.mapState_mk, PreRun.isValidRun_mk]
          refine ⟨by rw [hfg]; exact hr, ?_, ?_, fun p hp ↦ (ih p _ (hmk'.2.2.2 p _)).1⟩
          · intro p hp
            have hp' : p ∈ (liftRule' r hr_ne (hns_wta r hr hr_ne).2.2).lhs.posVar := by
              simpa [Rule.mapState_lhs, RankedTree.posVar_mapVar] using hp
            rw [Rule.mapState_lhs, RankedTree.varAt_mapVar, hmk'.2.1 p hp', Option.map_some,
              PreRun.target_mapState]
          · intro p₁ hp₁ p₂ hp₂ hrel
            rw [PreRun.yield_mapState, PreRun.yield_mapState]
            exact hmk'.2.2.1 p₁ _ p₂ _ hrel
        refine ⟨hval_zd, ?_⟩
        rw [PreRun.mapState_mk, WTAh.runWeight_mk, WTAh.runWeight_mk]
        congr 1
        refine Finset.prod_bij (fun p _ ↦ ⟨p.1, by
            simp [Rule.mapState_lhs, RankedTree.posVar_mapVar]⟩)
          (fun _ _ ↦ Finset.mem_attach _ _) (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
          (fun ⟨p, hp⟩ _ ↦ ⟨⟨p, by simpa [Rule.mapState_lhs, RankedTree.posVar_mapVar] using hp⟩,
            Finset.mem_attach _ _, rfl⟩) (fun ⟨p, hp⟩ _ ↦ (ih p hp (hmk'.2.2.2 p hp)).2)
    have hB'_zd : B'.AvoidsZeroDivisors := by
      rw [WTAh.avoidsZeroDivisors_iff]
      intro ρ' hval'
      rw [(hval_B' ρ' hval').2]
      exact (WTAh.avoidsZeroDivisors_iff A_zd).mp hzd_zd _ (hval_B' ρ' hval').1
    have hval_inj : Function.Injective (PreRun.mapState (rk := rk) (Subtype.val : Q_fin → Q_zd)) :=
      preRun_mapState_injective Subtype.val_injective
    have hlift_zd : ∀ ρ : PreRun rk Q_zd, PreRun.IsValidRun A_zd.rules ρ → ρ.target ≠ bot_zd →
        ∃ ρ' : PreRun rk Q_fin, PreRun.IsValidRun B'.rules ρ' ∧ ρ'.mapState Subtype.val = ρ := by
      intro ρ
      induction ρ with
      | mk r sub ih =>
        intro hval htg
        have hmk := (PreRun.isValidRun_mk A_zd.rules r sub).mp hval
        have hnobot := (hns_wta r hmk.1 htg).2.2
        have hsub_ex : ∀ p (hp : p ∈ r.lhs.posVar),
            ∃ ρ' : PreRun rk Q_fin, PreRun.IsValidRun B'.rules ρ' ∧
              ρ'.mapState Subtype.val = sub p hp := by
          intro p hp
          have htg_p : (sub p hp).target ≠ bot_zd := by
            intro hb
            exact hnobot p hp ((hmk.2.1 p hp).trans (congrArg some hb))
          exact ih p hp (hmk.2.2.2 p hp) htg_p
        let r' := liftRule' r htg hnobot
        let sub' : (p : Pos) → p ∈ r'.lhs.posVar → PreRun rk Q_fin := fun p hp ↦
          (hsub_ex p (by simpa [r', liftRule', posVar_substAtVars_var_zd] using hp)).choose
        refine ⟨PreRun.mk r' sub', ?_, ?_⟩
        · rw [PreRun.isValidRun_mk]
          refine ⟨?_, ?_, ?_, fun p hp ↦ (hsub_ex p _).choose_spec.1⟩
          · simp only [B', Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
              Finset.mem_filter]
            exact ⟨r, ⟨hmk.1, htg⟩, rfl⟩
          · intro p hp
            have hp_r : p ∈ r.lhs.posVar := by
              simpa [r', liftRule', posVar_substAtVars_var_zd] using hp
            dsimp only [r', liftRule', sub']
            rw [varAt_substAtVars_var_zd]
            simp only [hp_r, ↓reduceIte, liftState, ↓reduceDIte]
            have hfg_t : (hsub_ex p hp_r).choose.target.1 = (sub p hp_r).target := by
              have h1 := congrArg PreRun.target (hsub_ex p hp_r).choose_spec.2
              simpa [PreRun.target_mapState] using h1
            split
            · rename_i q hvp
              congr 1
              exact Subtype.ext (Option.some.inj (hvp.symm.trans ((hmk.2.1 p hp_r).trans
                (congrArg some hfg_t.symm))))
            · rename_i hnone
              have hs := (RankedTree.mem_posVar_iff_isSome_varAt r.lhs p).mp hp_r
              rw [hnone] at hs; cases hs
          · intro p₁ hp₁ p₂ hp₂ hrel
            have hp₁_r : p₁ ∈ r.lhs.posVar := by
              simpa [r', liftRule', posVar_substAtVars_var_zd] using hp₁
            have hp₂_r : p₂ ∈ r.lhs.posVar := by
              simpa [r', liftRule', posVar_substAtVars_var_zd] using hp₂
            rw [← PreRun.yield_mapState Subtype.val (sub' p₁ hp₁),
              ← PreRun.yield_mapState Subtype.val (sub' p₂ hp₂)]
            dsimp only [sub']
            rw [(hsub_ex p₁ hp₁_r).choose_spec.2, (hsub_ex p₂ hp₂_r).choose_spec.2]
            exact hmk.2.2.1 p₁ hp₁_r p₂ hp₂_r hrel
        · rw [PreRun.mapState_mk]
          exact PreRun.mk_eq_of_eq (hliftRule'_val r htg hnobot) fun p _ hp₂ ↦
            (hsub_ex p hp₂).choose_spec.2
    refine ⟨Q_fin, inferInstance, inferInstance, B', hB'_wta, hB'_zd, ?_, ?_⟩
    · rw [← hser_ext, ← hser_zd]
      funext t
      rw [WTAh.series_eq_sum_acceptingRuns, WTAh.series_eq_sum_acceptingRuns]
      refine Finset.sum_bij (fun ρ' _ ↦ ρ'.mapState Subtype.val) ?_ ?_ ?_ ?_
      · intro ρ' hρ'
        obtain ⟨hacc', hy'⟩ := (WTAh.mem_acceptingRuns B' t ρ').mp hρ'
        obtain ⟨hval', hne', hfin'⟩ := (WTAh.isAcceptingRun_iff B' ρ').mp hacc'
        rw [WTAh.mem_acceptingRuns, WTAh.isAcceptingRun_iff]
        refine ⟨⟨(hval_B' ρ' hval').1, by rw [← (hval_B' ρ' hval').2]; exact hne', ?_⟩,
          by rw [PreRun.yield_mapState, hy']⟩
        simp only [B', Finset.mem_filter, Finset.mem_univ, true_and] at hfin'
        rw [PreRun.target_mapState]; exact hfin'
      · intro _ _ _ _ h; exact hval_inj h
      · intro ρ hρ
        obtain ⟨hacc, hy⟩ := (WTAh.mem_acceptingRuns A_zd t ρ).mp hρ
        obtain ⟨hval, hne, hfin⟩ := (WTAh.isAcceptingRun_iff A_zd ρ).mp hacc
        have htg_ne : ρ.target ≠ bot_zd := fun hb ↦ hEqR_zd.bot_not_final (hb ▸ hfin)
        obtain ⟨ρ', hval', hmap'⟩ := hlift_zd ρ hval htg_ne
        refine ⟨ρ', (WTAh.mem_acceptingRuns B' t ρ').mpr ⟨(WTAh.isAcceptingRun_iff B' ρ').mpr
          ⟨hval', by rw [(hval_B' ρ' hval').2, hmap']; exact hne, ?_⟩,
          by rw [← PreRun.yield_mapState Subtype.val, hmap', hy]⟩, hmap'⟩
        have h1 : ρ'.target.1 = ρ.target := by
          rw [← PreRun.target_mapState (f := Subtype.val), hmap']
        simp [B', h1, hfin]
      · intro ρ' hρ'
        exact (hval_B' ρ' ((WTAh.isAcceptingRun_iff B' ρ').mp
          ((WTAh.mem_acceptingRuns B' t ρ').mp hρ').1).1).2
    · intro hu
      have hu_zd := hunamb_zd (hunamb_ext hu)
      rw [WTAh.isUnambiguous_iff] at hu_zd ⊢
      intro t ρ'₁ ρ'₂ hacc₁ hacc₂ hy₁ hy₂
      obtain ⟨hval₁, hne₁, hfin₁⟩ := (WTAh.isAcceptingRun_iff B' ρ'₁).mp hacc₁
      obtain ⟨hval₂, hne₂, hfin₂⟩ := (WTAh.isAcceptingRun_iff B' ρ'₂).mp hacc₂
      simp only [B', Finset.mem_filter, Finset.mem_univ, true_and] at hfin₁ hfin₂
      have ha₁ : A_zd.IsAcceptingRun (ρ'₁.mapState Subtype.val) :=
        (WTAh.isAcceptingRun_iff A_zd _).mpr ⟨(hval_B' ρ'₁ hval₁).1,
          by rw [← (hval_B' ρ'₁ hval₁).2]; exact hne₁, by rw [PreRun.target_mapState]; exact hfin₁⟩
      have ha₂ : A_zd.IsAcceptingRun (ρ'₂.mapState Subtype.val) :=
        (WTAh.isAcceptingRun_iff A_zd _).mpr ⟨(hval_B' ρ'₂ hval₂).1,
          by rw [← (hval_B' ρ'₂ hval₂).2]; exact hne₂, by rw [PreRun.target_mapState]; exact hfin₂⟩
      exact hval_inj (hu_zd t _ _ ha₁ ha₂
        (by rw [PreRun.yield_mapState, hy₁]) (by rw [PreRun.yield_mapState, hy₂]))
  · -- `Subsingleton S`: the empty WTA with 0 states recognizes `A.series = 0`!
    rw [not_nontrivial_iff_subsingleton] at hnt
    let A0 : WTAh S rk PEmpty := { final := ∅, rules := ∅, wt := fun _ ↦ 0 }
    refine ⟨PEmpty, inferInstance, inferInstance, A0, ?_, ?_, ?_, ?_⟩
    · rw [WTAh.isWTA_iff]; intro r hr; cases hr
    · rw [WTAh.avoidsZeroDivisors_iff]
      intro ρ hval
      cases ρ with | mk r _ => cases ((PreRun.isValidRun_mk _ _ _).mp hval).1
    · funext t; exact Subsingleton.elim _ _
    · intro _; rw [WTAh.isUnambiguous_iff]
      intro _ ρ₁ _ hacc₁
      cases ρ₁ with | mk r _ => cases ((PreRun.isValidRun_mk _ _ _).mp
        ((WTAh.isAcceptingRun_iff _ _).mp hacc₁).1).1

end ZeroDivisorRemoval

end Papers.arxiv_2309_02761
