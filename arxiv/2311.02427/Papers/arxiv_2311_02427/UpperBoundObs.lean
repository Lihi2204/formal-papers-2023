module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Girish Balakrishnan, Sankardeep
   Chakraborty, Seungbum Jo, N S Narayanaswamy, Kunihiko Sadakane, "Succinct Data Structure for
   Graphs with $d$-Dimensional $t$-Representation", arXiv:2311.02427,
   https://arxiv.org/abs/2311.02427. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_02427.LowerBound

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Upper Bounds on $|\mathcal{G}_t|$ and Analysis of Observation 7 (`obs:range`)

This module proves exact combinatorial upper bounds on $|\mathcal{G}_{t,1}(n)|$ and gives a
complete analysis of Observation 7 (`obs:range`, `main.tex:307-310`) of Balakrishnan, Chakraborty,
Jo, Narayanaswamy, and Sadakane (`arXiv:2311.02427`):

* For $t = d = 1$ (interval graphs), $|\mathcal{G}_{1,1}(n)| \le (2n-1)!! < n^n$ for all $n \ge 2$,
  so $\log_2 |\mathcal{G}_{1,1}(n)| < n \log_2 n$ for every $n \ge 2$, disproving the literal
  unrestricted statement of Observation 7 at $(t, d) = (1, 1)$.
* For $d(n) t(n) \ge 2$ with $\log_2(t(n) d(n)) = o(\log_2 n)$, Observation 7 holds verbatim:
  $\log_2 |\mathcal{G}_{t(n), d(n)}| \ge d(n) t(n) n \log_2 n$ eventually.
* For ALL $t(n), d(n) \ge 1$ (including $t = d = 1$) with $\log_2(t(n) d(n)) = o(\log_2 n)$,
  $\log_2 |\mathcal{G}_{t(n), d(n)}| \ge \frac{1}{2} d(n) t(n) n \log_2 n$ eventually, which
  suffices for the succinctness proof of Theorem 4 (`thm:dssucc`).

## Main results

* `Papers.arxiv_2311_02427.cardGt_mul_le_factorial`:
  $|\mathcal{G}_{t,1}(n)| \cdot ((2t)!)^n \cdot n! \le (2tn)!$.
* `Papers.arxiv_2311_02427.cardGtd_one_one_lt_pow`: $|\mathcal{G}_{1,1}(n)| < n^n$ for $n \ge 2$.
* `Papers.arxiv_2311_02427.logb_cardGt_le`:
  $\log_2 |\mathcal{G}_t(n)| \le (2t - 1) n \log_2 n + 2 n$ for $t \ge 1, n \ge 2$.
* `Papers.arxiv_2311_02427.obs_range_counterexample_one_one`: disproof of Observation 7 at
  $t = d = 1$ for every $n \ge 2$.
* `Papers.arxiv_2311_02427.obs_range_of_two_le_mul`: sharp repair of Observation 7 for
  $d t \ge 2$.
* `Papers.arxiv_2311_02427.obs_range_half`: sharp $\frac{1}{2} d t n \log_2 n$ lower bound
  valid for all $t, d \ge 1$ including $t = d = 1$.
-/

public section

namespace Papers.arxiv_2311_02427

open Filter Asymptotics

/-! ### Helper: Uniqueness of `StrictMono` Enumerations of Finite Sets -/

section Helpers

private lemma strictMono_eq_of_range_eq {k N : ℕ} {f g : Fin k → Fin N}
    (hf : StrictMono f) (hg : StrictMono g) (hr : Set.range f = Set.range g) : f = g := by
  have hle : ∀ {a b : Fin k → Fin N}, StrictMono a → StrictMono b → Set.range a = Set.range b →
      ∀ i : Fin k, a i ≤ b i := by
    intro a b ha hb hrange
    have hind : ∀ m : ℕ, (hm : m < k) → a ⟨m, hm⟩ ≤ b ⟨m, hm⟩ := by
      intro m
      induction m using Nat.strongRecOn with
      | ind m ih =>
        intro hm
        have hmem : b ⟨m, hm⟩ ∈ Set.range a := hrange ▸ ⟨⟨m, hm⟩, rfl⟩
        rcases hmem with ⟨j, hj⟩
        by_contra hlt
        push Not at hlt
        have hjlt : j.val < m := by
          have : a j < a ⟨m, hm⟩ := hj.symm ▸ hlt
          exact ha.lt_iff_lt.mp this
        -- By IH on `j.val < m`: `a j ≤ b j`... wait: `a j = b m > b j` contradicts `hb`?
        -- Actually we want `b j < b m = a j` which contradicts `a j ≤ b j`!
        have hjb : a j ≤ b j := ih j.val hjlt j.isLt
        have hbm : b j < b ⟨m, hm⟩ := hb (Fin.mk_lt_mk.mpr hjlt)
        exact not_lt_of_ge (hj ▸ hjb) hbm
    intro i
    exact hind i.val i.isLt
  funext i
  exact le_antisymm (hle hf hg hr i) (hle hg hf hr.symm i)

private lemma strictMono_fin_id {k : ℕ} {f : Fin k → Fin k} (hf : StrictMono f) : f = id := by
  have hbij : Function.Bijective f := Finite.injective_iff_bijective.mp hf.injective
  exact strictMono_eq_of_range_eq hf strictMono_id (by rw [hbij.2.range_eq, Set.range_id])

end Helpers

/-! ### Exact Combinatorial Upper Bound on $|\mathcal{G}_{t,1}|$ -/

/-- Combinatorial upper bound on the number of unlabeled $t$-interval graphs on `n` vertices:
$$|\mathcal{G}_{t,1}(n)| \cdot ((2t)!)^n \cdot n! \le (2 t n)!.$$ -/
theorem cardGt_mul_le_factorial {t n : ℕ} (ht : 1 ≤ t) :
    cardGt t n * ((2 * t).factorial ^ n * n.factorial) ≤ (2 * t * n).factorial := by
  classical
  have := finite_unlabeledGraph n
  let A := {C : UnlabeledGraph n // HasTDRepUnlabeled t 1 C}
  have hrep : ∀ c : A, ∃ R : IntTDRep n t 1,
      Quotient.mk (isoSetoid (Fin n)) R.toGraph = c.1 ∧ R.IsAxis1Separated (by omega) := by
    intro c
    have hc : HasTDRep (Quotient.out c.1) t 1 := by
      have hmk : Quotient.mk (isoSetoid (Fin n)) (Quotient.out c.1) = c.1 := Quotient.out_eq c.1
      have h2 := c.2
      rwa [← hmk, hasTDRepUnlabeled_mk] at h2
    rcases exists_intTDRep_of_hasTDRep ht le_rfl hc with ⟨R, ⟨e⟩, hsep⟩
    refine ⟨R, ?_, hsep (Or.inl rfl)⟩
    rw [← Quotient.out_eq c.1]
    exact Quotient.sound ((isoSetoid_iff).mpr ⟨e.symm⟩)
  choose R hR_eq hR_sep using hrep
  let epOf (c : A) (v : Fin n) (i : Fin (2 * t)) : Fin (2 * t * n) :=
    if i.val % 2 = 0 then (R c).left v ⟨i.val / 2, by omega⟩ 0
    else (R c).right v ⟨i.val / 2, by omega⟩ 0
  have hepOf_strictMono : ∀ c v, StrictMono (epOf c v) := by
    intro c v i j hij
    dsimp only [epOf]
    have hle : i.val / 2 ≤ j.val / 2 := Nat.div_le_div_right hij.le
    rcases eq_or_lt_of_le hle with heq | hlt
    · have hi0 : i.val % 2 = 0 := by omega
      have hj1 : j.val % 2 = 1 := by omega
      simp only [hi0, hj1, ↓reduceIte, Nat.one_ne_zero]
      have hp : (⟨i.val / 2, by omega⟩ : Fin t) = ⟨j.val / 2, by omega⟩ := Fin.ext heq
      rw [hp]
      exact (R c).lt_right v ⟨j.val / 2, by omega⟩ 0
    · have hsep := (IntTDRep.isAxis1Separated_iff).mp (hR_sep c) v
        ⟨i.val / 2, by omega⟩ ⟨j.val / 2, by omega⟩ (Fin.mk_lt_mk.mpr hlt)
      change (R c).right v ⟨i.val / 2, by omega⟩ 0 < (R c).left v ⟨j.val / 2, by omega⟩ 0 at hsep
      have hli := (R c).lt_right v ⟨i.val / 2, by omega⟩ 0
      have hlj := (R c).lt_right v ⟨j.val / 2, by omega⟩ 0
      split_ifs
      · exact lt_trans hli hsep
      · exact lt_trans (lt_trans hli hsep) hlj
      · exact hsep
      · exact lt_trans hsep hlj
  have hepOf_bij : ∀ c, Function.Bijective (fun vi : Fin n × Fin (2 * t) ↦ epOf c vi.1 vi.2) := by
    intro c
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, ?_⟩
    · intro a b hab
      have hdist := (R c).endpoints_distinct 0
      dsimp only [epOf] at hab
      split_ifs at hab with ha hb hb
      · have h1 := Sum.inl.inj (hdist (by simpa using hab :
          Sum.elim (fun vp : Fin n × Fin t ↦ (R c).left vp.1 vp.2 0)
            (fun vp : Fin n × Fin t ↦ (R c).right vp.1 vp.2 0)
            (Sum.inl (a.1, ⟨a.2.val / 2, by omega⟩)) =
          Sum.elim (fun vp : Fin n × Fin t ↦ (R c).left vp.1 vp.2 0)
            (fun vp : Fin n × Fin t ↦ (R c).right vp.1 vp.2 0)
            (Sum.inl (b.1, ⟨b.2.val / 2, by omega⟩))))
        have hv : a.1 = b.1 := congrArg (Prod.fst : Fin n × Fin t → Fin n) h1
        have hp : a.2.val / 2 = b.2.val / 2 := congrArg (fun x : Fin n × Fin t ↦ x.2.val) h1
        exact Prod.ext hv (Fin.ext (by omega))
      · have := hdist (by simpa using hab :
          Sum.elim (fun vp : Fin n × Fin t ↦ (R c).left vp.1 vp.2 0)
            (fun vp : Fin n × Fin t ↦ (R c).right vp.1 vp.2 0)
            (Sum.inl (a.1, ⟨a.2.val / 2, by omega⟩)) =
          Sum.elim (fun vp : Fin n × Fin t ↦ (R c).left vp.1 vp.2 0)
            (fun vp : Fin n × Fin t ↦ (R c).right vp.1 vp.2 0)
            (Sum.inr (b.1, ⟨b.2.val / 2, by omega⟩)))
        simp at this
      · have := hdist (by simpa using hab :
          Sum.elim (fun vp : Fin n × Fin t ↦ (R c).left vp.1 vp.2 0)
            (fun vp : Fin n × Fin t ↦ (R c).right vp.1 vp.2 0)
            (Sum.inr (a.1, ⟨a.2.val / 2, by omega⟩)) =
          Sum.elim (fun vp : Fin n × Fin t ↦ (R c).left vp.1 vp.2 0)
            (fun vp : Fin n × Fin t ↦ (R c).right vp.1 vp.2 0)
            (Sum.inl (b.1, ⟨b.2.val / 2, by omega⟩)))
        simp at this
      · have h1 := Sum.inr.inj (hdist (by simpa using hab :
          Sum.elim (fun vp : Fin n × Fin t ↦ (R c).left vp.1 vp.2 0)
            (fun vp : Fin n × Fin t ↦ (R c).right vp.1 vp.2 0)
            (Sum.inr (a.1, ⟨a.2.val / 2, by omega⟩)) =
          Sum.elim (fun vp : Fin n × Fin t ↦ (R c).left vp.1 vp.2 0)
            (fun vp : Fin n × Fin t ↦ (R c).right vp.1 vp.2 0)
            (Sum.inr (b.1, ⟨b.2.val / 2, by omega⟩))))
        have hv : a.1 = b.1 := congrArg (Prod.fst : Fin n × Fin t → Fin n) h1
        have hp : a.2.val / 2 = b.2.val / 2 := congrArg (fun x : Fin n × Fin t ↦ x.2.val) h1
        exact Prod.ext hv (Fin.ext (by omega))
    · simp [Fintype.card_prod]; ring
  let blockEquiv : Fin n × Fin (2 * t) ≃ Fin (2 * t * n) :=
    (finProdFinEquiv).trans (finCongr (by ring))
  let toPerm : A × ((Fin n → Equiv.Perm (Fin (2 * t))) × Equiv.Perm (Fin n)) →
      Equiv.Perm (Fin (2 * t * n)) := fun ⟨c, τ, σ⟩ ↦
    let e_c : Fin n × Fin (2 * t) ≃ Fin (2 * t * n) := Equiv.ofBijective _ (hepOf_bij c)
    let e_perm : Fin n × Fin (2 * t) ≃ Fin n × Fin (2 * t) :=
      { toFun := fun vi ↦ (σ vi.1, τ vi.1 vi.2)
        invFun := fun vi ↦ (σ.symm vi.1, (τ (σ.symm vi.1)).symm vi.2)
        left_inv := fun vi ↦ by simp
        right_inv := fun vi ↦ by simp }
    blockEquiv.symm.trans (e_perm.trans e_c)
  have htoPerm_inj : Function.Injective toPerm := by
    intro ⟨c₁, τ₁, σ₁⟩ ⟨c₂, τ₂, σ₂⟩ heq
    have hval : ∀ v : Fin n, ∀ i : Fin (2 * t),
        epOf c₁ (σ₁ v) (τ₁ v i) = epOf c₂ (σ₂ v) (τ₂ v i) := by
      intro v i
      have := Equiv.congr_fun heq (blockEquiv (v, i))
      simpa [toPerm, Equiv.trans_apply, Equiv.symm_apply_apply] using this
    have hblock_eq : ∀ v : Fin n, ∀ j : Fin (2 * t),
        epOf c₁ (σ₁ v) j = epOf c₂ (σ₂ v) j := by
      intro v
      have hset : Set.range (epOf c₁ (σ₁ v)) = Set.range (epOf c₂ (σ₂ v)) := by
        ext x
        simp only [Set.mem_range]
        constructor
        · rintro ⟨j, rfl⟩
          exact ⟨τ₂ v ((τ₁ v).symm j), by rw [← hval v ((τ₁ v).symm j)]; simp⟩
        · rintro ⟨j, rfl⟩
          exact ⟨τ₁ v ((τ₂ v).symm j), by rw [hval v ((τ₂ v).symm j)]; simp⟩
      exact congrFun (strictMono_eq_of_range_eq (hepOf_strictMono c₁ (σ₁ v))
        (hepOf_strictMono c₂ (σ₂ v)) hset)
    have hσ_eq : σ₁ = σ₂ := by
      have hm1 : StrictMono fun u : Fin n ↦ (epOf c₁ u ⟨0, by omega⟩).val := by
        simpa [epOf] using (R c₁).first_left_strictMono (by omega) (by omega)
      have hm2 : StrictMono fun u : Fin n ↦ (epOf c₂ u ⟨0, by omega⟩).val := by
        simpa [epOf] using (R c₂).first_left_strictMono (by omega) (by omega)
      have hcomp_mono : StrictMono (fun u : Fin n ↦ σ₂ (σ₁.symm u)) := by
        intro u₁ u₂ hu
        have hlt1 : (epOf c₁ u₁ ⟨0, by omega⟩).val < (epOf c₁ u₂ ⟨0, by omega⟩).val := hm1 hu
        have he1 := hblock_eq (σ₁.symm u₁) ⟨0, by omega⟩
        have he2 := hblock_eq (σ₁.symm u₂) ⟨0, by omega⟩
        simp only [Equiv.apply_symm_apply] at he1 he2
        have hlt2 : (epOf c₂ (σ₂ (σ₁.symm u₁)) ⟨0, by omega⟩).val <
            (epOf c₂ (σ₂ (σ₁.symm u₂)) ⟨0, by omega⟩).val := by
          rw [← he1, ← he2]; exact hlt1
        exact hm2.lt_iff_lt.mp hlt2
      have hcomp_id := strictMono_fin_id hcomp_mono
      ext u
      have := congrFun hcomp_id (σ₁ u)
      simp only [Equiv.symm_apply_apply, id_eq] at this
      exact congrArg Fin.val this.symm
    subst hσ_eq
    have hep_all : ∀ u : Fin n, ∀ j : Fin (2 * t), epOf c₁ u j = epOf c₂ u j := by
      intro u j
      simpa using hblock_eq (σ₁.symm u) j
    have hR_eq' : R c₁ = R c₂ := by
      ext u p j
      · have hj : j = 0 := Subsingleton.elim _ _
        subst hj
        have := hep_all u ⟨2 * p.val, by omega⟩
        have hmod : (2 * p.val) % 2 = 0 := by omega
        have hdiv : (2 * p.val) / 2 = p.val := by omega
        simp only [epOf, hmod, ↓reduceIte] at this
        have hp : (⟨(2 * p.val) / 2, by omega⟩ : Fin t) = p := Fin.ext hdiv
        rw [hp] at this
        exact congrArg Fin.val this
      · have hj : j = 0 := Subsingleton.elim _ _
        subst hj
        have := hep_all u ⟨2 * p.val + 1, by omega⟩
        have hmod : (2 * p.val + 1) % 2 = 1 := by omega
        have hdiv : (2 * p.val + 1) / 2 = p.val := by omega
        simp only [epOf, hmod, Nat.one_ne_zero, ↓reduceIte] at this
        have hp : (⟨(2 * p.val + 1) / 2, by omega⟩ : Fin t) = p := Fin.ext hdiv
        rw [hp] at this
        exact congrArg Fin.val this
    have hc_eq : c₁ = c₂ := Subtype.ext (by rw [← hR_eq c₁, ← hR_eq c₂, hR_eq'])
    subst hc_eq
    have hτ_eq : τ₁ = τ₂ := by
      funext v
      ext i
      exact congrArg Fin.val ((hepOf_strictMono c₁ (σ₁ v)).injective (hval v i))
    subst hτ_eq
    rfl
  have hle : Nat.card (A × ((Fin n → Equiv.Perm (Fin (2 * t))) × Equiv.Perm (Fin n))) ≤
      Nat.card (Equiv.Perm (Fin (2 * t * n))) :=
    Nat.card_le_card_of_injective toPerm htoPerm_inj
  rw [Nat.card_prod, Nat.card_prod] at hle
  have hcard1 : Nat.card (Fin n → Equiv.Perm (Fin (2 * t))) = (2 * t).factorial ^ n := by
    rw [← Fintype.card_eq_nat_card, Fintype.card_pi]
    simp [Fintype.card_perm]
  have hcard2 : Nat.card (Equiv.Perm (Fin n)) = n.factorial := by
    rw [← Fintype.card_eq_nat_card, Fintype.card_perm, Fintype.card_fin]
  have hcard3 : Nat.card (Equiv.Perm (Fin (2 * t * n))) = (2 * t * n).factorial := by
    rw [← Fintype.card_eq_nat_card, Fintype.card_perm, Fintype.card_fin]
  rw [hcard1, hcard2, hcard3] at hle
  rw [cardGt_eq, cardGtd_eq]
  exact hle

/-- Elementary double-factorial inequality: for all `n ≥ 2`,
`(2 * n)! < (2 ^ n * n!) * n ^ n`. -/
private lemma two_mul_factorial_lt {n : ℕ} (hn : 2 ≤ n) :
    (2 * n).factorial < (2 ^ n * n.factorial) * n ^ n := by
  have hprod : ∀ m : ℕ, (2 * m).factorial =
      2 ^ m * m.factorial * ∏ k ∈ Finset.range m, (2 * k + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      rw [h1, Nat.factorial_succ, Nat.factorial_succ, ih, Finset.prod_range_succ,
        pow_succ, Nat.factorial_succ]
      ring
  rw [hprod n]
  have hpos : 0 < 2 ^ n * n.factorial := by positivity
  rw [Nat.mul_lt_mul_left hpos]
  suffices hsq : (∏ k ∈ Finset.range n, (2 * k + 1)) ^ 2 < (n ^ n) ^ 2 by
    by_contra hge
    push Not at hge
    exact not_lt_of_ge (Nat.pow_le_pow_left hge 2) hsq
  have hrev : ∏ k ∈ Finset.range n, (2 * (n - 1 - k) + 1) =
      ∏ k ∈ Finset.range n, (2 * k + 1) := by
    refine Finset.prod_bij (fun k _ ↦ n - 1 - k) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_range] at hk ⊢; omega
    · intro a ha b hb h; simp only [Finset.mem_range] at ha hb; omega
    · intro b hb
      simp only [Finset.mem_range] at hb
      exact ⟨n - 1 - b, Finset.mem_range.mpr (by omega), by omega⟩
    · intro _ _; rfl
  have hpair : (∏ k ∈ Finset.range n, (2 * k + 1)) ^ 2 =
      ∏ k ∈ Finset.range n, ((2 * k + 1) * (2 * (n - 1 - k) + 1)) := by
    rw [sq]
    conv_lhs => rhs; rw [← hrev]
    rw [← Finset.prod_mul_distrib]
  have hrhs : (n ^ n) ^ 2 = ∏ _k ∈ Finset.range n, (n * n) := by
    rw [Finset.prod_const, Finset.card_range, ← sq, ← pow_mul, mul_comm, pow_mul]
  rw [hpair, hrhs]
  have h0mem : 0 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
  rw [← Finset.mul_prod_erase _ _ h0mem, ← Finset.mul_prod_erase _ _ h0mem]
  have h0lt : (2 * 0 + 1) * (2 * (n - 1 - 0) + 1) < n * n := by
    have h1 : (2 * 0 + 1) * (2 * (n - 1 - 0) + 1) = 2 * n - 1 := by omega
    have h2 : 2 * n ≤ n * n := by nlinarith
    omega
  have hrest_le : ∏ k ∈ (Finset.range n).erase 0, ((2 * k + 1) * (2 * (n - 1 - k) + 1)) ≤
      ∏ _k ∈ (Finset.range n).erase 0, (n * n) := by
    apply Finset.prod_le_prod
    intro k hk
    have hk' : k < n := Finset.mem_range.mp (Finset.mem_of_mem_erase hk)
    set a := 2 * k + 1
    set b := 2 * (n - 1 - k) + 1
    have hsum : (a : ℤ) + (b : ℤ) = 2 * (n : ℤ) := by
      have : a + b = 2 * n := by omega
      exact_mod_cast this
    have hsq : (0 : ℤ) ≤ ((a : ℤ) - (b : ℤ)) ^ 2 := sq_nonneg _
    have hineq : (a : ℤ) * (b : ℤ) ≤ (n : ℤ) * (n : ℤ) := by nlinarith
    exact_mod_cast hineq
  have hrest_pos : 0 < ∏ _k ∈ (Finset.range n).erase 0, (n * n) := by
    apply Finset.prod_pos
    intro _ _; nlinarith
  calc (2 * 0 + 1) * (2 * (n - 1 - 0) + 1) *
        ∏ k ∈ (Finset.range n).erase 0, ((2 * k + 1) * (2 * (n - 1 - k) + 1))
      ≤ (2 * 0 + 1) * (2 * (n - 1 - 0) + 1) * ∏ _k ∈ (Finset.range n).erase 0, (n * n) :=
        Nat.mul_le_mul_left _ hrest_le
    _ < n * n * ∏ _k ∈ (Finset.range n).erase 0, (n * n) :=
        Nat.mul_lt_mul_of_pos_right h0lt hrest_pos

/-- Strict cardinality upper bound for interval graphs (`t = d = 1`): for every `n ≥ 2`,
$|\mathcal{G}_{1,1}(n)| < n^n$. -/
theorem cardGtd_one_one_lt_pow {n : ℕ} (hn : 2 ≤ n) :
    cardGtd 1 1 n < n ^ n := by
  have h := cardGt_mul_le_factorial (t := 1) (n := n) le_rfl
  rw [cardGt_eq] at h
  have hfac : (2 * 1).factorial = 2 := rfl
  rw [hfac, mul_one] at h
  have hlt := two_mul_factorial_lt hn
  have hlt' : cardGtd 1 1 n * (2 ^ n * n.factorial) < n ^ n * (2 ^ n * n.factorial) := by
    calc cardGtd 1 1 n * (2 ^ n * n.factorial)
        ≤ (2 * n).factorial := h
      _ < (2 ^ n * n.factorial) * n ^ n := hlt
      _ = n ^ n * (2 ^ n * n.factorial) := Nat.mul_comm _ _
  exact Nat.lt_of_mul_lt_mul_right hlt'

/-- **Disproof of Observation 7 (`obs:range`, `main.tex:307-310`) at `t = 1, d = 1`**:
For every `n ≥ 2`, $\log_2 |\mathcal{G}_{1,1}(n)| < 1 \cdot 1 \cdot n \log_2 n$.
In particular, Observation 7 fails for all sufficiently large `n` when `t = d = 1`. -/
theorem obs_range_counterexample_one_one {n : ℕ} (hn : 2 ≤ n) :
    Real.logb 2 (cardGtd 1 1 n : ℝ) <
      (1 : ℝ) * (1 : ℝ) * (n : ℝ) * Real.logb 2 (n : ℝ) := by
  have hpos : (0 : ℝ) < (cardGtd 1 1 n : ℝ) := by exact_mod_cast cardGtd_pos 1 1 n
  have hlt : (cardGtd 1 1 n : ℝ) < (n : ℝ) ^ n := by exact_mod_cast cardGtd_one_one_lt_pow hn
  have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) hpos hlt
  rw [Real.logb_pow] at hlog
  simpa using hlog

/-- Explicit upper bound on $\log_2 |\mathcal{G}_t(n)|$ for all `t ≥ 1, n ≥ 2`:
$\log_2 |\mathcal{G}_{t,1}(n)| \le (2t - 1) n \log_2 n + 2 n$. -/
theorem logb_cardGt_le {t n : ℕ} (ht : 1 ≤ t) (hn : 2 ≤ n) :
    Real.logb 2 (cardGt t n : ℝ) ≤
      (2 * (t : ℝ) - 1) * (n : ℝ) * Real.logb 2 (n : ℝ) + 2 * (n : ℝ) := by
  have hcomb := cardGt_mul_le_factorial (t := t) (n := n) ht
  have hcombR : (cardGt t n : ℝ) * (((2 * t).factorial : ℝ) ^ n * (n.factorial : ℝ)) ≤
      ((2 * t * n).factorial : ℝ) := by
    exact_mod_cast hcomb
  have hG_pos : (0 : ℝ) < (cardGt t n : ℝ) := by
    rw [cardGt_eq]; exact_mod_cast cardGtd_pos t 1 n
  have hF1_pos : (0 : ℝ) < ((2 * t).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (2 * t)
  have hF2_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hcombR
  rw [Real.logb_mul (ne_of_gt hG_pos) (by positivity),
    Real.logb_mul (by positivity) (ne_of_gt hF2_pos),
    Real.logb_pow] at hlog
  have h2tn_pos : 1 ≤ 2 * t * n := by nlinarith
  have hub := logb_two_factorial_le h2tn_pos
  have hlb1 := le_logb_two_factorial (by omega : 1 ≤ 2 * t)
  have hlb2 := le_logb_two_factorial (by omega : 1 ≤ n)
  have h2tn_cast : ((2 * t * n : ℕ) : ℝ) = (2 * (t : ℝ)) * (n : ℝ) := by push_cast; ring
  have h2t_cast : ((2 * t : ℕ) : ℝ) = 2 * (t : ℝ) := by push_cast; ring
  rw [h2tn_cast, Real.logb_mul (by positivity) (by positivity)] at hub
  rw [h2t_cast] at hlb1
  have hmul1 := mul_le_mul_of_nonneg_left hlb1 (by positivity : (0 : ℝ) ≤ (n : ℝ))
  have hlog2t_ge1 : (1 : ℝ) ≤ Real.logb 2 (2 * (t : ℝ)) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
    have : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    norm_num; linarith
  have hinv_lt : 1 / Real.log 2 < (1.4428 : ℝ) := by
    rw [div_lt_iff₀ (Real.log_pos (by norm_num))]
    linarith [Real.log_two_gt_d9]
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_kill : (n : ℝ) / Real.log 2 + 1 / Real.log 2 -
      ((n : ℝ) - 1) * (Real.logb 2 (2 * (t : ℝ)) / 2) ≤ 2 * (n : ℝ) := by
    have hinv_eq : (n : ℝ) / Real.log 2 = (n : ℝ) * (1 / Real.log 2) := by ring
    rw [hinv_eq]
    nlinarith
  have hring :
      (n : ℝ) * (2 * (t : ℝ) * Real.logb 2 (2 * (t : ℝ)) - 2 * (t : ℝ) / Real.log 2 +
        Real.logb 2 (2 * (t : ℝ)) / 2) +
      ((n : ℝ) * Real.logb 2 (n : ℝ) - (n : ℝ) / Real.log 2 + Real.logb 2 (n : ℝ) / 2) +
      ((2 * (t : ℝ) - 1) * (n : ℝ) * Real.logb 2 (n : ℝ) +
        ((n : ℝ) / Real.log 2 + 1 / Real.log 2 -
          ((n : ℝ) - 1) * (Real.logb 2 (2 * (t : ℝ)) / 2))) =
      2 * (t : ℝ) * (n : ℝ) * (Real.logb 2 (2 * (t : ℝ)) + Real.logb 2 (n : ℝ)) -
        2 * (t : ℝ) * (n : ℝ) / Real.log 2 +
        (Real.logb 2 (2 * (t : ℝ)) + Real.logb 2 (n : ℝ)) / 2 + 1 / Real.log 2 := by
    ring
  linarith

/-! ### Sharp Repairs of Observation 7 (`obs:range`, `main.tex:307-310`) -/

/-- Helper: `logb 2 (t n * d n) = o(logb 2 n)` implies `t n * (d n)^2 = o(n / logb 2 n)`. -/
theorem isLittleO_td2_of_log_isLittleO {t d : ℕ → ℕ}
    (ht : ∀ n, 1 ≤ t n) (hd : ∀ n, 1 ≤ d n)
    (hlog_o : (fun n : ℕ ↦ Real.logb 2 ((t n : ℝ) * (d n : ℝ))) =o[atTop]
      (fun n : ℕ ↦ Real.logb 2 (n : ℝ))) :
    (fun n : ℕ ↦ ((t n : ℝ) * (d n : ℝ) ^ 2)) =o[atTop]
      (fun n : ℕ ↦ (n : ℝ) / Real.logb 2 (n : ℝ)) := by
  rw [isLittleO_iff]
  intro c hc
  have hlog_small := hlog_o.bound (by norm_num : (0 : ℝ) < 1 / 4)
  have hpow_o : (fun n : ℕ ↦ Real.logb 2 (n : ℝ)) =o[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (1 / 2 : ℝ)) := by
    rw [isLittleO_iff]
    intro ε hε
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h1 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).bound (mul_pos hε hl2)
    have h2 := tendsto_natCast_atTop_atTop.eventually h1
    filter_upwards [h2, eventually_ge_atTop 2] with n hn hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hln_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    rw [Real.norm_of_nonneg hln_nn, Real.norm_of_nonneg (by positivity)] at hn
    rw [Real.logb, Real.norm_of_nonneg (div_nonneg hln_nn hl2.le),
      Real.norm_of_nonneg (by positivity), div_le_iff₀ hl2]
    linarith [show ε * (n : ℝ) ^ (1 / 2 : ℝ) * Real.log 2 =
      ε * Real.log 2 * (n : ℝ) ^ (1 / 2 : ℝ) by ring]
  have hlog_lt := hpow_o.bound hc
  filter_upwards [hlog_small, hlog_lt, eventually_ge_atTop 16] with n h1 h2 hn16
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hln_pos : 0 < Real.logb 2 (n : ℝ) := by
    apply Real.logb_pos (by norm_num)
    have : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
    linarith
  have htd_ge1 : (1 : ℝ) ≤ (t n : ℝ) * (d n : ℝ) := by
    have : 1 ≤ t n * d n := Nat.mul_pos (ht n) (hd n)
    exact_mod_cast this
  rw [Real.norm_of_nonneg (Real.logb_nonneg (by norm_num) htd_ge1),
    Real.norm_of_nonneg hln_pos.le] at h1
  rw [Real.norm_of_nonneg hln_pos.le, Real.norm_of_nonneg (by positivity)] at h2
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have htd_le : (t n : ℝ) * (d n : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
    have hlog_pow : Real.logb 2 ((n : ℝ) ^ (1 / 4 : ℝ)) = (1 / 4 : ℝ) * Real.logb 2 (n : ℝ) := by
      rw [Real.logb_rpow_eq_mul_logb_of_pos hn_pos]
    have hlog_le : Real.logb 2 ((t n : ℝ) * (d n : ℝ)) ≤ Real.logb 2 ((n : ℝ) ^ (1 / 4 : ℝ)) := by
      linarith
    exact (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) (by positivity) (by positivity)).mp hlog_le
  have htd2_le : (t n : ℝ) * (d n : ℝ) ^ 2 ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
    have hd_le : (d n : ℝ) ≤ (t n : ℝ) * (d n : ℝ) := by
      have ht1 : (1 : ℝ) ≤ (t n : ℝ) := by exact_mod_cast ht n
      nlinarith
    calc (t n : ℝ) * (d n : ℝ) ^ 2 = ((t n : ℝ) * (d n : ℝ)) * (d n : ℝ) := by ring
      _ ≤ ((t n : ℝ) * (d n : ℝ)) * ((t n : ℝ) * (d n : ℝ)) := by gcongr
      _ ≤ (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by gcongr
      _ = (n : ℝ) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
  have hmul : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) := by
    rw [← Real.rpow_add hn_pos]; norm_num
  rw [mul_div_assoc', le_div_iff₀ hln_pos]
  calc (t n : ℝ) * (d n : ℝ) ^ 2 * Real.logb 2 (n : ℝ)
      ≤ (n : ℝ) ^ (1 / 2 : ℝ) * (c * (n : ℝ) ^ (1 / 2 : ℝ)) := by gcongr
    _ = c * ((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)) := by ring
    _ = c * (n : ℝ) := by rw [hmul]

/-- Helper: `logb 2 (logb 2 n) = o(logb 2 n)`. -/
theorem isLittleO_logb_logb :
    (fun n : ℕ ↦ Real.logb 2 (Real.logb 2 (n : ℝ))) =o[atTop]
      (fun n : ℕ ↦ Real.logb 2 (n : ℝ)) := by
  rw [isLittleO_iff]
  intro ε hε
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).bound (mul_pos hε hl2)
  have hln_top : Tendsto (fun n : ℕ ↦ Real.logb 2 (n : ℝ)) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hln_top.eventually h1, hln_top.eventually_ge_atTop 2] with n hn hln2
  have hln_pos : 0 < Real.logb 2 (n : ℝ) := by linarith
  have hll_nn : 0 ≤ Real.log (Real.logb 2 (n : ℝ)) := Real.log_nonneg (by linarith)
  rw [Real.rpow_one, Real.norm_of_nonneg hll_nn, Real.norm_of_nonneg hln_pos.le] at hn
  rw [Real.logb, Real.norm_of_nonneg (div_nonneg hll_nn hl2.le),
    Real.norm_of_nonneg hln_pos.le, div_le_iff₀ hl2]
  linarith [show ε * Real.logb 2 (n : ℝ) * Real.log 2 =
    ε * Real.log 2 * Real.logb 2 (n : ℝ) by ring]

/-- **Sharp Repair 1 of Observation 7 (`obs:range`, `main.tex:307-310`)**:
For all $t(n), d(n) \ge 1$ with $d(n) t(n) \ge 2$ and $\log_2(t(n) d(n)) = o(\log_2 n)$
(in particular for all fixed $t, d \ge 1$ with $(t, d) \neq (1, 1)$), eventually
$\log_2 |\mathcal{G}_{t(n), d(n)}| \ge d(n) t(n) n \log_2 n$. -/
theorem obs_range_of_two_le_mul {t d : ℕ → ℕ}
    (ht : ∀ n, 1 ≤ t n) (hd : ∀ n, 1 ≤ d n)
    (hdt2 : ∀ᶠ n in atTop, 2 ≤ d n * t n)
    (hlog_o : (fun n : ℕ ↦ Real.logb 2 ((t n : ℝ) * (d n : ℝ))) =o[atTop]
      (fun n : ℕ ↦ Real.logb 2 (n : ℝ))) :
    ∀ᶠ n in atTop,
      (d n : ℝ) * (t n : ℝ) * (n : ℝ) * Real.logb 2 (n : ℝ) ≤
        Real.logb 2 (cardGtd (t n) (d n) n : ℝ) := by
  have hthm := thm_succreplbkinterval ht hd (isLittleO_td2_of_log_isLittleO ht hd hlog_o)
  have hlog_small := hlog_o.bound (by norm_num : (0 : ℝ) < 1 / 20)
  have hlln_small := isLittleO_logb_logb.bound (by norm_num : (0 : ℝ) < 1 / 20)
  have hln_big : ∀ᶠ n : ℕ in atTop, (100 : ℝ) ≤ Real.logb 2 (n : ℝ) :=
    ((Real.tendsto_logb_atTop (by norm_num)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop 100
  filter_upwards [hthm, hdt2, hlog_small, hlln_small, hln_big, eventually_ge_atTop 100] with
    n hT h2 hls hlls hln100 hn100
  have ht_pos : (0 : ℝ) < (t n : ℝ) := by exact_mod_cast (ht n)
  have hd_pos : (0 : ℝ) < (d n : ℝ) := by exact_mod_cast (hd n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hln_pos : 0 < Real.logb 2 (n : ℝ) := by linarith
  have htd_ge1 : (1 : ℝ) ≤ (t n : ℝ) * (d n : ℝ) := by
    have : 1 ≤ t n * d n := Nat.mul_pos (ht n) (hd n)
    exact_mod_cast this
  have hdt_ge2 : (2 : ℝ) ≤ (d n : ℝ) * (t n : ℝ) := by exact_mod_cast h2
  have hlogd_nonneg : 0 ≤ Real.logb 2 (d n : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hd n)
  have hlogt_nonneg : 0 ≤ Real.logb 2 (t n : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast ht n)
  have hlogtd_eq : Real.logb 2 ((t n : ℝ) * (d n : ℝ)) =
      Real.logb 2 (t n : ℝ) + Real.logb 2 (d n : ℝ) :=
    Real.logb_mul (ne_of_gt ht_pos) (ne_of_gt hd_pos)
  rw [Real.norm_of_nonneg (Real.logb_nonneg (by norm_num) htd_ge1),
    Real.norm_of_nonneg hln_pos.le, hlogtd_eq] at hls
  have hlln_nonneg : 0 ≤ Real.logb 2 (Real.logb 2 (n : ℝ)) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  rw [Real.norm_of_nonneg hlln_nonneg, Real.norm_of_nonneg hln_pos.le] at hlls
  have hsub_le : 4 * Real.logb 2 (d n : ℝ) + 2 * Real.logb 2 (t n : ℝ) +
      2 * Real.logb 2 (Real.logb 2 (n : ℝ)) + 1 ≤ (7 / 20 : ℝ) * Real.logb 2 (n : ℝ) := by
    linarith
  have hsub_mul : (4 * (n : ℝ) * Real.logb 2 (d n : ℝ) + 2 * (n : ℝ) * Real.logb 2 (t n : ℝ) +
      2 * (n : ℝ) * Real.logb 2 (Real.logb 2 (n : ℝ)) + (n : ℝ)) * (d n : ℝ) * (t n : ℝ) ≤
      (7 / 20 : ℝ) * (d n : ℝ) * (t n : ℝ) * (n : ℝ) * Real.logb 2 (n : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hsub_le
      (by positivity : (0 : ℝ) ≤ (d n : ℝ) * (t n : ℝ) * (n : ℝ))
    linarith [show (d n : ℝ) * (t n : ℝ) * (n : ℝ) *
      (4 * Real.logb 2 (d n : ℝ) + 2 * Real.logb 2 (t n : ℝ) +
        2 * Real.logb 2 (Real.logb 2 (n : ℝ)) + 1) =
      (4 * (n : ℝ) * Real.logb 2 (d n : ℝ) + 2 * (n : ℝ) * Real.logb 2 (t n : ℝ) +
        2 * (n : ℝ) * Real.logb 2 (Real.logb 2 (n : ℝ)) + (n : ℝ)) * (d n : ℝ) * (t n : ℝ)
      by ring,
      show (d n : ℝ) * (t n : ℝ) * (n : ℝ) * ((7 / 20 : ℝ) * Real.logb 2 (n : ℝ)) =
        (7 / 20 : ℝ) * (d n : ℝ) * (t n : ℝ) * (n : ℝ) * Real.logb 2 (n : ℝ) by ring]
  have hn100' : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
  have h1 : 2 * (n : ℝ) ≤ (2 / 100 : ℝ) * (n : ℝ) * Real.logb 2 (n : ℝ) := by nlinarith
  have h2' : Real.logb 2 (n : ℝ) / 2 + 2 ≤ (1 / 100 : ℝ) * (n : ℝ) * Real.logb 2 (n : ℝ) := by
    nlinarith
  have hhalf_dt : (n : ℝ) * Real.logb 2 (n : ℝ) ≤
      (1 / 2 : ℝ) * ((d n : ℝ) * (t n : ℝ) * (n : ℝ) * Real.logb 2 (n : ℝ)) := by
    have hnl : (0 : ℝ) ≤ (n : ℝ) * Real.logb 2 (n : ℝ) := by positivity
    nlinarith
  have htail : 2 * (n : ℝ) + (Real.logb 2 (n : ℝ) / 2 + 2) ≤
      (1 / 10 : ℝ) * (d n : ℝ) * (t n : ℝ) * (n : ℝ) * Real.logb 2 (n : ℝ) := by
    linarith
  have hlead : (2 * (d n : ℝ) * (t n : ℝ) - 1) * (n : ℝ) * Real.logb 2 (n : ℝ) =
      2 * ((d n : ℝ) * (t n : ℝ) * (n : ℝ) * Real.logb 2 (n : ℝ)) -
        (n : ℝ) * Real.logb 2 (n : ℝ) := by ring
  linarith

/-- **Sharp Repair 2 of Observation 7 (`obs:range`, for ALL `t, d ≥ 1`, incl. `t = d = 1`)**:
For all $t(n), d(n) \ge 1$ with $\log_2(t(n) d(n)) = o(\log_2 n)$ (in particular for ALL fixed
$t, d \ge 1$, including interval graphs $t = d = 1$), eventually
$$\log_2 |\mathcal{G}_{t(n), d(n)}| \ge \frac{1}{2} d(n) t(n) n \log_2 n.$$
This suffices for the succinctness proof of Theorem 4 (`thm:dssucc`). -/
theorem obs_range_half {t d : ℕ → ℕ}
    (ht : ∀ n, 1 ≤ t n) (hd : ∀ n, 1 ≤ d n)
    (hlog_o : (fun n : ℕ ↦ Real.logb 2 ((t n : ℝ) * (d n : ℝ))) =o[atTop]
      (fun n : ℕ ↦ Real.logb 2 (n : ℝ))) :
    ∀ᶠ n in atTop,
      (1 / 2 : ℝ) * (d n : ℝ) * (t n : ℝ) * (n : ℝ) * Real.logb 2 (n : ℝ) ≤
        Real.logb 2 (cardGtd (t n) (d n) n : ℝ) := by
  have hthm := thm_succreplbkinterval ht hd (isLittleO_td2_of_log_isLittleO ht hd hlog_o)
  have hlog_small := hlog_o.bound (by norm_num : (0 : ℝ) < 1 / 20)
  have hlln_small := isLittleO_logb_logb.bound (by norm_num : (0 : ℝ) < 1 / 20)
  have hln_big : ∀ᶠ n : ℕ in atTop, (100 : ℝ) ≤ Real.logb 2 (n : ℝ) :=
    ((Real.tendsto_logb_atTop (by norm_num)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop 100
  filter_upwards [hthm, hlog_small, hlln_small, hln_big, eventually_ge_atTop 100] with
    n hT hls hlls hln100 hn100
  have ht_pos : (0 : ℝ) < (t n : ℝ) := by exact_mod_cast (ht n)
  have hd_pos : (0 : ℝ) < (d n : ℝ) := by exact_mod_cast (hd n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hln_pos : 0 < Real.logb 2 (n : ℝ) := by linarith
  have hdt_ge1 : (1 : ℝ) ≤ (d n : ℝ) * (t n : ℝ) := by
    have : 1 ≤ d n * t n := Nat.mul_pos (hd n) (ht n)
    exact_mod_cast this
  have htd_ge1 : (1 : ℝ) ≤ (t n : ℝ) * (d n : ℝ) := by linarith
  have hlogd_nonneg : 0 ≤ Real.logb 2 (d n : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hd n)
  have hlogt_nonneg : 0 ≤ Real.logb 2 (t n : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast ht n)
  have hlogtd_eq : Real.logb 2 ((t n : ℝ) * (d n : ℝ)) =
      Real.logb 2 (t n : ℝ) + Real.logb 2 (d n : ℝ) :=
    Real.logb_mul (ne_of_gt ht_pos) (ne_of_gt hd_pos)
  rw [Real.norm_of_nonneg (Real.logb_nonneg (by norm_num) htd_ge1),
    Real.norm_of_nonneg hln_pos.le, hlogtd_eq] at hls
  have hlln_nonneg : 0 ≤ Real.logb 2 (Real.logb 2 (n : ℝ)) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  rw [Real.norm_of_nonneg hlln_nonneg, Real.norm_of_nonneg hln_pos.le] at hlls
  have hsub_le : 4 * Real.logb 2 (d n : ℝ) + 2 * Real.logb 2 (t n : ℝ) +
      2 * Real.logb 2 (Real.logb 2 (n : ℝ)) + 1 ≤ (7 / 20 : ℝ) * Real.logb 2 (n : ℝ) := by
    linarith
  have hsub_mul : (4 * (n : ℝ) * Real.logb 2 (d n : ℝ) + 2 * (n : ℝ) * Real.logb 2 (t n : ℝ) +
      2 * (n : ℝ) * Real.logb 2 (Real.logb 2 (n : ℝ)) + (n : ℝ)) * (d n : ℝ) * (t n : ℝ) ≤
      (7 / 20 : ℝ) * (d n : ℝ) * (t n : ℝ) * (n : ℝ) * Real.logb 2 (n : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hsub_le
      (by positivity : (0 : ℝ) ≤ (d n : ℝ) * (t n : ℝ) * (n : ℝ))
    linarith [show (d n : ℝ) * (t n : ℝ) * (n : ℝ) *
      (4 * Real.logb 2 (d n : ℝ) + 2 * Real.logb 2 (t n : ℝ) +
        2 * Real.logb 2 (Real.logb 2 (n : ℝ)) + 1) =
      (4 * (n : ℝ) * Real.logb 2 (d n : ℝ) + 2 * (n : ℝ) * Real.logb 2 (t n : ℝ) +
        2 * (n : ℝ) * Real.logb 2 (Real.logb 2 (n : ℝ)) + (n : ℝ)) * (d n : ℝ) * (t n : ℝ)
      by ring,
      show (d n : ℝ) * (t n : ℝ) * (n : ℝ) * ((7 / 20 : ℝ) * Real.logb 2 (n : ℝ)) =
        (7 / 20 : ℝ) * (d n : ℝ) * (t n : ℝ) * (n : ℝ) * Real.logb 2 (n : ℝ) by ring]
  have hn100' : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
  have h1 : 2 * (n : ℝ) ≤ (2 / 100 : ℝ) * (n : ℝ) * Real.logb 2 (n : ℝ) := by nlinarith
  have h2' : Real.logb 2 (n : ℝ) / 2 + 2 ≤ (1 / 100 : ℝ) * (n : ℝ) * Real.logb 2 (n : ℝ) := by
    nlinarith
  have h3 : (n : ℝ) * Real.logb 2 (n : ℝ) ≤
      (d n : ℝ) * (t n : ℝ) * (n : ℝ) * Real.logb 2 (n : ℝ) := by
    have hnl : (0 : ℝ) ≤ (n : ℝ) * Real.logb 2 (n : ℝ) := by positivity
    nlinarith
  have htail : 2 * (n : ℝ) + (Real.logb 2 (n : ℝ) / 2 + 2) ≤
      (1 / 10 : ℝ) * (d n : ℝ) * (t n : ℝ) * (n : ℝ) * Real.logb 2 (n : ℝ) := by
    linarith
  have hlead : (d n : ℝ) * (t n : ℝ) * (n : ℝ) * Real.logb 2 (n : ℝ) ≤
      (2 * (d n : ℝ) * (t n : ℝ) - 1) * (n : ℝ) * Real.logb 2 (n : ℝ) := by
    linarith [show (2 * (d n : ℝ) * (t n : ℝ) - 1) * (n : ℝ) * Real.logb 2 (n : ℝ) =
      2 * ((d n : ℝ) * (t n : ℝ) * (n : ℝ) * Real.logb 2 (n : ℝ)) -
        (n : ℝ) * Real.logb 2 (n : ℝ) by ring]
  linarith

end Papers.arxiv_2311_02427
