module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian Zhao, Yu-Chun Wu, Guo-Ping Guo,
   "Quantum memory error correction computation based on Chamon model", arXiv:2303.05267 (v1),
   https://arxiv.org/abs/2303.05267. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_05267.Decoding

/-!
# Error Elimination and Global Randomized Decoding (`Sections 5.2.1–5.2.2`)

This module formalizes Sections 5.2.1–5.2.2 of Zhao, Wu, and Guo (`arXiv:2303.05267v1`):
1. The constructive four-step error elimination algorithm (`Section 5.2.1`, `main.tex:626–770`),
   its sharp counterexample for even $\alpha_y$, and `Example 2` ($\alpha_y = 5$).
2. Global randomized error correction properties (`Section 5.2.2`, `main.tex:771–808`): torus
   translation invariance of the syndrome, shifted four-step error elimination from any starting
   data qubit, and the $z$-plane $X$-flip parity check distinguishing half-plane logical $X$
   operators from stabilizers when $\alpha_y$ is odd.

The probabilistic greedy local pretreatment algorithm (`Section 5.3` and `Appendix C`) lives in
`Papers.arxiv_2303_05267.GreedyDecoder`.
-/

namespace Papers.arxiv_2303_05267

open _root_.Matrix QuantumCode

public section

/-! ### Local helper lemmas -/

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 :=
  match x with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  rcases zmod2_cases x with rfl | rfl <;> decide

private lemma zmod2_eq_of_add_eq_zero {x y : ZMod 2} (h : x + y = 0) : x = y := by
  rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases y with rfl | rfl <;>
    first | rfl | exact absurd h (by decide)

private lemma exMinus_eq_neg {αx αy αz : ℕ} :
    (exMinus : ChamonSite αx αy αz) = -exPlus := by
  rw [exMinus_def, exPlus_def]; ext <;> simp

private lemma eyMinus_eq_neg {αx αy αz : ℕ} :
    (eyMinus : ChamonSite αx αy αz) = -eyPlus := by
  rw [eyMinus_def, eyPlus_def]; ext <;> simp

private lemma ezMinus_eq_neg {αx αy αz : ℕ} :
    (ezMinus : ChamonSite αx αy αz) = -ezPlus := by
  rw [ezMinus_def, ezPlus_def]; ext <;> simp

private lemma ite_zmod2_congr {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
    (if P then (1 : ZMod 2) else 0) = (if Q then 1 else 0) := by
  by_cases hp : P
  · simp only [hp, h.mp hp, ite_true]
  · simp only [hp, mt h.mpr hp, ite_false]

private lemma zmod_val_add_nat {m : ℕ} [NeZero m] (x : ZMod m) (c : ℕ) (h : x.val + c < m) :
    (x + (c : ZMod m)).val = x.val + c := by
  rw [ZMod.val_add, ZMod.val_natCast_of_lt (by omega : c < m), Nat.mod_eq_of_lt h]

private lemma parity_add_four_mul_two_eyPlus {αx αy αz : ℕ}
    (s : ChamonStabSite αx αy αz) (j : ℕ) :
    siteParity (s.1 + (4 * j + 2) • eyPlus) = 1 := by
  rw [map_add, s.2, map_nsmul, siteParity_eyPlus, nsmul_eq_mul, mul_one]
  have hev : ((4 * j + 2 : ℕ) : ZMod 2) = 0 := by
    rw [show 4 * j + 2 = 2 * (2 * j + 1) by ring, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  rw [hev, add_zero]

private lemma siteMod2_two_nsmul_eyPlus {αx αy αz : ℕ} :
    siteMod2 ((2 : ℕ) • (eyPlus : ChamonSite αx αy αz)) = 0 := by
  rw [siteMod2_apply, eyPlus_def]
  simp only [Prod.smul_mk, nsmul_eq_mul, mul_zero, mul_one, map_zero, Prod.zero_eq_mk]
  have h2 : ZMod.castHom (dvd_mul_right 2 αy) (ZMod 2) ((2 : ℕ) : ZMod (2 * αy)) = 0 := by
    rw [map_natCast]; decide
  exact Prod.ext rfl (Prod.ext (by simpa using h2) rfl)

private lemma zmod_castHom_val {m : ℕ} [NeZero m] (w : ZMod (2 * m)) :
    (ZMod.castHom (dvd_mul_right 2 m) (ZMod 2) w).val = w.val % 2 := by
  have h1 : (ZMod.castHom (dvd_mul_right 2 m) (ZMod 2)) ((w.val : ℕ) : ZMod (2 * m)) =
      (w.val : ZMod 2) := map_natCast _ _
  rw [ZMod.natCast_zmod_val] at h1
  rw [h1, ZMod.val_natCast]

private lemma zmod_eq_of_castHom_eq_of_two_vals {m : ℕ} [NeZero m] (u v : ZMod (2 * m))
    (hu : 2 * m - 2 ≤ u.val) (hv : 2 * m - 2 ≤ v.val)
    (hmod : ZMod.castHom (dvd_mul_right 2 m) (ZMod 2) u =
      ZMod.castHom (dvd_mul_right 2 m) (ZMod 2) v) : u = v := by
  have hu_lt : u.val < 2 * m := ZMod.val_lt u
  have hv_lt : v.val < 2 * m := ZMod.val_lt v
  have hpar : u.val % 2 = v.val % 2 := by
    rw [← zmod_castHom_val u, ← zmod_castHom_val v, hmod]
  exact (ZMod.val_injective (2 * m)) (by omega)

private lemma zmod2_add_sum_filter_eq_zero {α : Type*} [Fintype α] [DecidableEq α]
    (σ : α → ZMod 2) (P : α → Prop) [DecidablePred P] (s : α) (hs : P s) :
    σ s + (∑ t ∈ Finset.univ.filter (fun t => P t ∧ σ t = 1),
      if s = t then (1 : ZMod 2) else 0) = 0 := by
  set F := Finset.univ.filter (fun t => P t ∧ σ t = 1)
  rcases zmod2_cases (σ s) with h0 | h1
  · have hnot : s ∉ F := by simp [F, h0]
    rw [h0, zero_add, Finset.sum_eq_zero]
    intro t ht
    have hne : s ≠ t := fun h => hnot (h ▸ ht)
    simp only [hne, ite_false]
  · have hmem : s ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs, h1⟩
    rw [Finset.sum_eq_single s]
    · rw [h1]; simp only [ite_true]; decide
    · intro t _ hne; simp only [Ne.symm hne, ite_false]
    · intro h; exact (h hmem).elim

/-! ### 1. Four-step error elimination algorithm (`Section 5.2.1`, `main.tex:626–770`) -/

/-- Step 1 recursive sweep along $x = 0, \dots, k - 1$ (`main.tex:633–645`). -/
def step1VecAux {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz] :
    ℕ → (ChamonData αx αy αz → ZMod 2) → (ChamonData αx αy αz → ZMod 2) →
      (ChamonData αx αy αz → ZMod 2)
  | 0, _, _ => 0
  | k + 1, a, b =>
    let b' := step1VecAux k a b
    let σ := chamonSyndrome a (b + b')
    b' + ∑ s ∈ Finset.univ.filter (fun s : ChamonStabSite αx αy αz => s.1.1.val = k ∧ σ s = 1),
      siteInd (s.1 + exPlus)

/-- **Step 1 recovery $Z$-vector** $P_1$ (`main.tex:633–645`), sweeping $x = 0, \dots, 2\alpha_x-3$.
-/
def step1Recovery {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (a b : ChamonData αx αy αz → ZMod 2) : ChamonData αx αy αz → ZMod 2 :=
  step1VecAux (2 * αx - 2) a b

private lemma step1VecAux_correct {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (a b : ChamonData αx αy αz → ZMod 2) :
    ∀ k ≤ 2 * αx - 2, ∀ s : ChamonStabSite αx αy αz, s.1.1.val < k →
      chamonSyndrome a (b + step1VecAux k a b) s = 0 := by
  intro k
  induction k with
  | zero => intro _ s hs; omega
  | succ k ih =>
    intro hk s hs
    have hαx : 2 ≤ 2 * αx := by have := NeZero.ne αx; omega
    set b' := step1VecAux k a b
    set σ := chamonSyndrome a (b + b')
    set F := Finset.univ.filter (fun t : ChamonStabSite αx αy αz => t.1.1.val = k ∧ σ t = 1)
    change chamonSyndrome a (b + (b' + ∑ t ∈ F, siteInd (t.1 + exPlus))) s = 0
    rw [← add_assoc]
    have hadd := congrFun (chamonSyndrome_add a (b + b') 0 (∑ t ∈ F, siteInd (t.1 + exPlus))) s
    simp only [add_zero, Pi.add_apply] at hadd
    rw [hadd, chamonSyndrome_sum_right]
    have hterm : ∀ t ∈ F, chamonSyndrome 0 (siteInd (t.1 + exPlus)) s =
        if s = t then 1 else 0 := by
      intro t ht
      have htk : t.1.1.val = k := (Finset.mem_filter.mp ht).2.1
      rw [chamonSyndrome_singleZ _ (parity_add_step t exPlus siteParity_exPlus)]
      have h1 : t.1 + exPlus + exMinus = t.1 := by rw [exMinus_eq_neg]; abel
      have hx2 : (t.1 + exPlus + exPlus).1.val = k + 2 := by
        have : (t.1 + exPlus + exPlus).1 = t.1.1 + ((2 : ℕ) : ZMod (2 * αx)) := by
          rw [exPlus_def]; simp only [Prod.fst_add, Nat.cast_ofNat]; ring
        rw [this, zmod_val_add_nat _ 2 (by omega), htk]
      have hxy : (t.1 + exPlus + eyMinus).1.val = k + 1 := by
        have : (t.1 + exPlus + eyMinus).1 = t.1.1 + ((1 : ℕ) : ZMod (2 * αx)) := by
          rw [exPlus_def, eyMinus_def]; simp
        rw [this, zmod_val_add_nat _ 1 (by omega), htk]
      have hxy2 : (t.1 + exPlus + eyPlus).1.val = k + 1 := by
        have : (t.1 + exPlus + eyPlus).1 = t.1.1 + ((1 : ℕ) : ZMod (2 * αx)) := by
          rw [exPlus_def, eyPlus_def]; simp
        rw [this, zmod_val_add_nat _ 1 (by omega), htk]
      have hne2 : s.1 ≠ t.1 + exPlus + exPlus := fun h => by
        have := congrArg (fun p : ChamonSite αx αy αz => p.1.val) h; omega
      have hne3 : s.1 ≠ t.1 + exPlus + eyMinus := fun h => by
        have := congrArg (fun p : ChamonSite αx αy αz => p.1.val) h; omega
      have hne4 : s.1 ≠ t.1 + exPlus + eyPlus := fun h => by
        have := congrArg (fun p : ChamonSite αx αy αz => p.1.val) h; omega
      rw [h1]
      simp only [hne2, hne3, hne4, ite_false, add_zero]
      exact ite_zmod2_congr ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    rw [Finset.sum_congr rfl hterm]
    by_cases hlt : s.1.1.val < k
    · have hσ0 : σ s = 0 := ih (by omega) s hlt
      have hsum0 : (∑ t ∈ F, if s = t then (1 : ZMod 2) else 0) = 0 := by
        refine Finset.sum_eq_zero fun t ht => ?_
        have htk : t.1.1.val = k := (Finset.mem_filter.mp ht).2.1
        have hne : s ≠ t := fun h => by rw [h] at hlt; omega
        simp only [hne, ite_false]
      change σ s + _ = 0
      rw [hσ0, hsum0, add_zero]
    · have hsk : s.1.1.val = k := by omega
      exact zmod2_add_sum_filter_eq_zero σ (fun t => t.1.1.val = k) s hsk

/-- **Step 1 correctness (`main.tex:645`)**: after applying $P_1$, every excited stabilizer lies
in the two planes $x = 2\alpha_x - 2$ or $x = 2\alpha_x - 1$. -/
theorem step1Recovery_syndrome {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (a b : ChamonData αx αy αz → ZMod 2) (s : ChamonStabSite αx αy αz)
    (hs : chamonSyndrome a (b + step1Recovery a b) s ≠ 0) :
    s.1.1.val = 2 * αx - 2 ∨ s.1.1.val = 2 * αx - 1 := by
  have hlt : s.1.1.val < 2 * αx := ZMod.val_lt s.1.1
  have hge : ¬ s.1.1.val < 2 * αx - 2 := fun h =>
    hs (step1VecAux_correct a b (2 * αx - 2) le_rfl s h)
  omega

/-- Step 2 recursive sweep along $z = 0, \dots, k - 1$ (`main.tex:647–658`). -/
def step2VecAux {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz] :
    ℕ → (ChamonData αx αy αz → ZMod 2) → (ChamonData αx αy αz → ZMod 2) →
      (ChamonData αx αy αz → ZMod 2)
  | 0, _, _ => 0
  | k + 1, a, b =>
    let a' := step2VecAux k a b
    let σ := chamonSyndrome (a + a') b
    a' + ∑ s ∈ Finset.univ.filter (fun s : ChamonStabSite αx αy αz => s.1.2.2.val = k ∧ σ s = 1),
      siteInd (s.1 + ezPlus)

/-- **Step 2 recovery $X$-vector** $P_2$ (`main.tex:647–658`), sweeping $z = 0, \dots, 2\alpha_z-3$.
-/
def step2Recovery {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (a b : ChamonData αx αy αz → ZMod 2) : ChamonData αx αy αz → ZMod 2 :=
  step2VecAux (2 * αz - 2) a b

private lemma step2VecAux_correct {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (a b : ChamonData αx αy αz → ZMod 2)
    (hX : ∀ s : ChamonStabSite αx αy αz, s.1.1.val < 2 * αx - 2 → chamonSyndrome a b s = 0) :
    ∀ k ≤ 2 * αz - 2,
      (∀ s : ChamonStabSite αx αy αz, s.1.1.val < 2 * αx - 2 →
        chamonSyndrome (a + step2VecAux k a b) b s = 0) ∧
      (∀ s : ChamonStabSite αx αy αz, s.1.2.2.val < k →
        chamonSyndrome (a + step2VecAux k a b) b s = 0) := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨fun s hs => by simpa [step2VecAux] using hX s hs, fun s hs => by omega⟩
  | succ k ih =>
    intro hk
    obtain ⟨ihX, ihZ⟩ := ih (by omega)
    set a' := step2VecAux k a b
    set σ := chamonSyndrome (a + a') b
    set F := Finset.univ.filter (fun t : ChamonStabSite αx αy αz => t.1.2.2.val = k ∧ σ t = 1)
    have hstep : ∀ s : ChamonStabSite αx αy αz,
        chamonSyndrome (a + step2VecAux (k + 1) a b) b s =
          σ s + ∑ t ∈ F, chamonSyndrome (siteInd (t.1 + ezPlus)) 0 s := by
      intro s
      change chamonSyndrome (a + (a' + ∑ t ∈ F, siteInd (t.1 + ezPlus))) b s = _
      rw [← add_assoc]
      have hadd := congrFun (chamonSyndrome_add (a + a') b (∑ t ∈ F, siteInd (t.1 + ezPlus)) 0) s
      simp only [add_zero, Pi.add_apply] at hadd
      rw [hadd, chamonSyndrome_sum_left]
    constructor
    · intro s hsx
      rw [hstep s, ihX s hsx, zero_add]
      refine Finset.sum_eq_zero fun t ht => ?_
      have htx : ¬ t.1.1.val < 2 * αx - 2 := fun h => by
        have hσ0 := ihX t h
        have hσ1 := (Finset.mem_filter.mp ht).2.2
        rw [hσ0] at hσ1; exact absurd hσ1 (by decide)
      rw [chamonSyndrome_singleX _ (parity_add_step t ezPlus siteParity_ezPlus)]
      have hxne : ∀ e : ChamonSite αx αy αz, e.1 = 0 → s.1 ≠ t.1 + ezPlus + e := fun e he h => by
        have := congrArg (fun p : ChamonSite αx αy αz => p.1.val) h
        have hte : (t.1 + ezPlus + e).1 = t.1.1 := by rw [ezPlus_def]; simp [he]
        rw [hte] at this; omega
      have h1 := hxne eyMinus (by rw [eyMinus_def])
      have h2 := hxne eyPlus (by rw [eyPlus_def])
      have h3 := hxne ezMinus (by rw [ezMinus_def])
      have h4 := hxne ezPlus (by rw [ezPlus_def])
      simp only [h1, h2, h3, h4, ite_false, add_zero]
    · intro s hsz
      rw [hstep s]
      have hterm : ∀ t ∈ F, chamonSyndrome (siteInd (t.1 + ezPlus)) 0 s =
          if s = t then 1 else 0 := by
        intro t ht
        have htk : t.1.2.2.val = k := (Finset.mem_filter.mp ht).2.1
        rw [chamonSyndrome_singleX _ (parity_add_step t ezPlus siteParity_ezPlus)]
        have h1 : t.1 + ezPlus + ezMinus = t.1 := by rw [ezMinus_eq_neg]; abel
        have hz2 : (t.1 + ezPlus + ezPlus).2.2.val = k + 2 := by
          have : (t.1 + ezPlus + ezPlus).2.2 = t.1.2.2 + ((2 : ℕ) : ZMod (2 * αz)) := by
            rw [ezPlus_def]; simp only [Prod.snd_add, Nat.cast_ofNat]; ring
          rw [this, zmod_val_add_nat _ 2 (by omega), htk]
        have hzy1 : (t.1 + ezPlus + eyMinus).2.2.val = k + 1 := by
          have : (t.1 + ezPlus + eyMinus).2.2 = t.1.2.2 + ((1 : ℕ) : ZMod (2 * αz)) := by
            rw [ezPlus_def, eyMinus_def]; simp
          rw [this, zmod_val_add_nat _ 1 (by omega), htk]
        have hzy2 : (t.1 + ezPlus + eyPlus).2.2.val = k + 1 := by
          have : (t.1 + ezPlus + eyPlus).2.2 = t.1.2.2 + ((1 : ℕ) : ZMod (2 * αz)) := by
            rw [ezPlus_def, eyPlus_def]; simp
          rw [this, zmod_val_add_nat _ 1 (by omega), htk]
        have hne1 : s.1 ≠ t.1 + ezPlus + eyMinus := fun h => by
          have := congrArg (fun p : ChamonSite αx αy αz => p.2.2.val) h; omega
        have hne2 : s.1 ≠ t.1 + ezPlus + eyPlus := fun h => by
          have := congrArg (fun p : ChamonSite αx αy αz => p.2.2.val) h; omega
        have hne4 : s.1 ≠ t.1 + ezPlus + ezPlus := fun h => by
          have := congrArg (fun p : ChamonSite αx αy αz => p.2.2.val) h; omega
        rw [h1]
        simp only [hne1, hne2, hne4, ite_false, zero_add, add_zero]
        exact ite_zmod2_congr ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
      rw [Finset.sum_congr rfl hterm]
      by_cases hlt : s.1.2.2.val < k
      · have hσ0 : σ s = 0 := ihZ s hlt
        have hsum0 : (∑ t ∈ F, if s = t then (1 : ZMod 2) else 0) = 0 := by
          refine Finset.sum_eq_zero fun t ht => ?_
          have htk : t.1.2.2.val = k := (Finset.mem_filter.mp ht).2.1
          have hne : s ≠ t := fun h => by rw [h] at hlt; omega
          simp only [hne, ite_false]
        rw [hσ0, hsum0, add_zero]
      · have hsk : s.1.2.2.val = k := by omega
        exact zmod2_add_sum_filter_eq_zero σ (fun t => t.1.2.2.val = k) s hsk

/-- **Step 2 correctness (`main.tex:657–658`)**: after applying $P_1$ and $P_2$, all remaining
excitations lie on the four $y$-lines
$\{x \in \{2\alpha_x-2, 2\alpha_x-1\}\} \cap \{z \in \{2\alpha_z-2, 2\alpha_z-1\}\}$. -/
theorem step2Recovery_syndrome {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (a b : ChamonData αx αy αz → ZMod 2) :
    let b₁ := b + step1Recovery a b
    let a₂ := a + step2Recovery a b₁
    ∀ s : ChamonStabSite αx αy αz, chamonSyndrome a₂ b₁ s ≠ 0 →
      (s.1.1.val = 2 * αx - 2 ∨ s.1.1.val = 2 * αx - 1) ∧
      (s.1.2.2.val = 2 * αz - 2 ∨ s.1.2.2.val = 2 * αz - 1) := by
  intro b₁ a₂ s hs
  have h1 : ∀ t : ChamonStabSite αx αy αz, t.1.1.val < 2 * αx - 2 → chamonSyndrome a b₁ t = 0 :=
    step1VecAux_correct a b (2 * αx - 2) le_rfl
  obtain ⟨hX, hZ⟩ := step2VecAux_correct a b₁ h1 (2 * αz - 2) le_rfl
  have hxlt : s.1.1.val < 2 * αx := ZMod.val_lt s.1.1
  have hzlt : s.1.2.2.val < 2 * αz := ZMod.val_lt s.1.2.2
  have hxge : ¬ s.1.1.val < 2 * αx - 2 := fun h => hs (hX s h)
  have hzge : ¬ s.1.2.2.val < 2 * αz - 2 := fun h => hs (hZ s h)
  omega

/-- Step 3 recursive sweep along $k = 0, \dots, \alpha_y - 3$ (`main.tex:721–725`). -/
noncomputable def step3VecAux {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (hcop : Nat.Coprime αx αy) (hy : 3 ≤ αy) :
    ℕ → (ChamonData αx αy αz → ZMod 2) → (ChamonData αx αy αz → ZMod 2) →
      (ChamonData αx αy αz → ZMod 2)
  | 0, _, _ => 0
  | k + 1, a, b =>
    let b' := step3VecAux hcop hy k a b
    let σ := chamonSyndrome a (b + b')
    b' + ∑ s ∈ Finset.univ.filter
        (fun s : ChamonStabSite αx αy αz => s.1.2.1.val / 2 = k ∧ σ s = 1),
      secondNeighborZVec hcop (by omega) ⟨s.1 + (2 : ℕ) • eyPlus, parity_add_two_eyPlus s⟩

/-- **Step 3 recovery $Z$-vector** (`main.tex:721–725`). -/
noncomputable def step3Recovery {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (hcop : Nat.Coprime αx αy) (hy : 3 ≤ αy)
    (a b : ChamonData αx αy αz → ZMod 2) : ChamonData αx αy αz → ZMod 2 :=
  step3VecAux hcop hy (αy - 2) a b

private lemma step3VecAux_correct {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (hcop : Nat.Coprime αx αy) (hy : 3 ≤ αy) (a b : ChamonData αx αy αz → ZMod 2)
    (hXZ : ∀ s : ChamonStabSite αx αy αz,
      s.1.1.val < 2 * αx - 2 ∨ s.1.2.2.val < 2 * αz - 2 → chamonSyndrome a b s = 0) :
    ∀ k ≤ αy - 2,
      (∀ s : ChamonStabSite αx αy αz,
        s.1.1.val < 2 * αx - 2 ∨ s.1.2.2.val < 2 * αz - 2 →
          chamonSyndrome a (b + step3VecAux hcop hy k a b) s = 0) ∧
      (∀ s : ChamonStabSite αx αy αz, s.1.2.1.val / 2 < k →
        chamonSyndrome a (b + step3VecAux hcop hy k a b) s = 0) := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨fun s hs => by simpa [step3VecAux] using hXZ s hs, fun s hs => by omega⟩
  | succ k ih =>
    intro hk
    obtain ⟨ihXZ, ihY⟩ := ih (by omega)
    set b' := step3VecAux hcop hy k a b
    set σ := chamonSyndrome a (b + b')
    set F := Finset.univ.filter
      (fun t : ChamonStabSite αx αy αz => t.1.2.1.val / 2 = k ∧ σ t = 1)
    have hstep : ∀ s : ChamonStabSite αx αy αz,
        chamonSyndrome a (b + step3VecAux hcop hy (k + 1) a b) s =
          σ s + ∑ t ∈ F,
            ((if s.1 = t.1 + (4 : ℕ) • eyPlus then 1 else 0) +
             (if s.1 = t.1 then 1 else 0)) := by
      intro s
      change chamonSyndrome a (b + (b' + ∑ t ∈ F,
        secondNeighborZVec hcop (by omega) ⟨t.1 + (2 : ℕ) • eyPlus, parity_add_two_eyPlus t⟩)) s =
        _
      rw [← add_assoc]
      have hadd := congrFun (chamonSyndrome_add a (b + b') 0 (∑ t ∈ F,
        secondNeighborZVec hcop (by omega) ⟨t.1 + (2 : ℕ) • eyPlus, parity_add_two_eyPlus t⟩)) s
      simp only [add_zero, Pi.add_apply] at hadd
      rw [hadd, chamonSyndrome_sum_right]
      congr 1
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [(lemma3_secondNeighborZ_syndrome hcop hy
        ⟨t.1 + (2 : ℕ) • eyPlus, parity_add_two_eyPlus t⟩).2.2 s]
      have hp4 : t.1 + (2 : ℕ) • eyPlus + (2 : ℕ) • eyPlus = t.1 + (4 : ℕ) • eyPlus := by
        rw [add_assoc, ← add_nsmul]
      have hm0 : t.1 + (2 : ℕ) • eyPlus + (2 : ℕ) • eyMinus = t.1 := by
        rw [eyMinus_eq_neg, smul_neg]; abel
      rw [hp4, hm0]
    constructor
    · intro s hsxz
      rw [hstep s, ihXZ s hsxz, zero_add]
      refine Finset.sum_eq_zero fun t ht => ?_
      have htxz : ¬ (t.1.1.val < 2 * αx - 2 ∨ t.1.2.2.val < 2 * αz - 2) := fun h => by
        have h0 := ihXZ t h; have h1 := (Finset.mem_filter.mp ht).2.2
        rw [h0] at h1; exact absurd h1 (by decide)
      have hne1 : s.1 ≠ t.1 + (4 : ℕ) • eyPlus := fun h => by
        have hx := congrArg (fun p : ChamonSite αx αy αz => p.1) h
        have hz := congrArg (fun p : ChamonSite αx αy αz => p.2.2) h
        simp only [eyPlus_def, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          smul_zero, add_zero] at hx hz
        rw [hx, hz] at hsxz; exact htxz hsxz
      have hne2 : s.1 ≠ t.1 := fun h => by rw [h] at hsxz; exact htxz hsxz
      simp only [hne1, hne2, ite_false, add_zero]
    · intro s hsy
      rw [hstep s]
      have hterm : ∀ t ∈ F,
          ((if s.1 = t.1 + (4 : ℕ) • eyPlus then (1 : ZMod 2) else 0) +
           (if s.1 = t.1 then 1 else 0)) = if s = t then 1 else 0 := by
        intro t ht
        have htk : t.1.2.1.val / 2 = k := (Finset.mem_filter.mp ht).2.1
        have hy4 : (t.1 + (4 : ℕ) • eyPlus).2.1.val = t.1.2.1.val + 4 := by
          have : (t.1 + (4 : ℕ) • eyPlus).2.1 = t.1.2.1 + ((4 : ℕ) : ZMod (2 * αy)) := by
            rw [eyPlus_def]; simp
          rw [this, zmod_val_add_nat _ 4 (by omega)]
        have hne1 : s.1 ≠ t.1 + (4 : ℕ) • eyPlus := fun h => by
          have := congrArg (fun p : ChamonSite αx αy αz => p.2.1.val) h; omega
        simp only [hne1, ite_false, zero_add]
        exact ite_zmod2_congr ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
      rw [Finset.sum_congr rfl hterm]
      by_cases hlt : s.1.2.1.val / 2 < k
      · have hσ0 : σ s = 0 := ihY s hlt
        have hsum0 : (∑ t ∈ F, if s = t then (1 : ZMod 2) else 0) = 0 := by
          refine Finset.sum_eq_zero fun t ht => ?_
          have htk : t.1.2.1.val / 2 = k := (Finset.mem_filter.mp ht).2.1
          have hne : s ≠ t := fun h => by rw [h] at hlt; omega
          simp only [hne, ite_false]
        rw [hσ0, hsum0, add_zero]
      · have hsk : s.1.2.1.val / 2 = k := by omega
        exact zmod2_add_sum_filter_eq_zero σ (fun t => t.1.2.1.val / 2 = k) s hsk

private lemma step3_pair_eq_of_support {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (hy : 3 ≤ αy) (a b : ChamonData αx αy αz → ZMod 2)
    (hsupp : ∀ s : ChamonStabSite αx αy αz, chamonSyndrome a b s ≠ 0 →
      2 * αx - 2 ≤ s.1.1.val ∧ 2 * αz - 2 ≤ s.1.2.2.val ∧ αy - 2 ≤ s.1.2.1.val / 2)
    (s : ChamonStabSite αx αy αz)
    (hsx : 2 * αx - 2 ≤ s.1.1.val) (hsz : 2 * αz - 2 ≤ s.1.2.2.val)
    (hsy : s.1.2.1.val / 2 = αy - 2) :
    chamonSyndrome a b s =
      chamonSyndrome a b ⟨s.1 + (2 : ℕ) • eyPlus, parity_add_two_eyPlus s⟩ := by
  let s' : ChamonStabSite αx αy αz := ⟨s.1 + (2 : ℕ) • eyPlus, parity_add_two_eyPlus s⟩
  have hs'y : s'.1.2.1.val = s.1.2.1.val + 2 := by
    have : s'.1.2.1 = s.1.2.1 + ((2 : ℕ) : ZMod (2 * αy)) := by simp [s', eyPlus_def]
    rw [this, zmod_val_add_nat _ 2 (by omega)]
  have hne : s ≠ s' := fun h => by
    have := congrArg (fun t : ChamonStabSite αx αy αz => t.1.2.1.val) h; omega
  have hmod_eq : siteMod2 s'.1 = siteMod2 s.1 := by
    change siteMod2 (s.1 + (2 : ℕ) • eyPlus) = siteMod2 s.1
    rw [siteMod2_add, siteMod2_two_nsmul_eyPlus, add_zero]
  obtain ⟨i, hi⟩ := exists_stabClass_mem s
  have hi' : s' ∈ stabClass i := by
    rw [mem_stabClass_iff, hmod_eq]; exact (mem_stabClass_iff i s).mp hi
  have hsum0 := lemma2_even_excitations_in_class i a b
  have hrest : ∀ t ∈ stabClass i, t ≠ s → t ≠ s' → chamonSyndrome a b t = 0 := by
    intro t ht hts hts'
    by_contra hnz
    obtain ⟨htx, htz, hty⟩ := hsupp t hnz
    have hmod_ts : siteMod2 t.1 = siteMod2 s.1 := by
      rw [(mem_stabClass_iff i t).mp ht, ← (mem_stabClass_iff i s).mp hi]
    have hx_eq : t.1.1 = s.1.1 := by
      refine zmod_eq_of_castHom_eq_of_two_vals _ _ htx hsx ?_
      have := congrArg Prod.fst hmod_ts
      simpa only [siteMod2_apply] using this
    have hz_eq : t.1.2.2 = s.1.2.2 := by
      refine zmod_eq_of_castHom_eq_of_two_vals _ _ htz hsz ?_
      have := congrArg (fun p => p.2.2) hmod_ts
      simpa only [siteMod2_apply] using this
    have hy_par : t.1.2.1.val % 2 = s.1.2.1.val % 2 := by
      rw [← zmod_castHom_val t.1.2.1, ← zmod_castHom_val s.1.2.1]
      have := congrArg (fun p => p.2.1) hmod_ts
      exact congrArg ZMod.val (by simpa only [siteMod2_apply] using this)
    have hty_lt : t.1.2.1.val < 2 * αy := ZMod.val_lt t.1.2.1
    have hcases : t.1.2.1.val = s.1.2.1.val ∨ t.1.2.1.val = s'.1.2.1.val := by omega
    rcases hcases with heq | heq
    · have hy_eq : t.1.2.1 = s.1.2.1 := (ZMod.val_injective (2 * αy)) heq
      exact hts (Subtype.ext (Prod.ext hx_eq (Prod.ext hy_eq hz_eq)))
    · have hy_eq : t.1.2.1 = s'.1.2.1 := (ZMod.val_injective (2 * αy)) heq
      have hs'x : s'.1.1 = s.1.1 := by simp [s', eyPlus_def]
      have hs'z : s'.1.2.2 = s.1.2.2 := by simp [s', eyPlus_def]
      exact hts' (Subtype.ext (Prod.ext (hx_eq.trans hs'x.symm)
        (Prod.ext hy_eq (hz_eq.trans hs'z.symm))))
  have hsub : ({s, s'} : Finset (ChamonStabSite αx αy αz)) ⊆ stabClass i :=
    Finset.insert_subset_iff.mpr ⟨hi, Finset.singleton_subset_iff.mpr hi'⟩
  have hpair : ∑ t ∈ stabClass i, chamonSyndrome a b t =
      chamonSyndrome a b s + chamonSyndrome a b s' := by
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_pair hne]
    · intro t ht hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      exact hrest t ht hnot.1 hnot.2
  rw [hpair] at hsum0
  exact zmod2_eq_of_add_eq_zero hsum0

/-- **Step 3 correctness (`main.tex:724–729`)**: after Steps 1–3, all remaining excitations lie at
$y$-indices $\alpha_y - 2$ and $\alpha_y - 1$ on the four $y$-lines, and by Lemma 2 the two final
stabilizers $s_{\alpha_y - 2}$ and $s_{\alpha_y - 1}$ on each line have equal syndrome. -/
theorem step3Recovery_syndrome {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (hcop : Nat.Coprime αx αy) (hy : 3 ≤ αy) (a b : ChamonData αx αy αz → ZMod 2) :
    let b₁ := b + step1Recovery a b
    let a₂ := a + step2Recovery a b₁
    let b₃ := b₁ + step3Recovery hcop hy a₂ b₁
    (∀ s : ChamonStabSite αx αy αz, chamonSyndrome a₂ b₃ s ≠ 0 →
      (2 * αx - 2 ≤ s.1.1.val ∧ 2 * αz - 2 ≤ s.1.2.2.val ∧ αy - 2 ≤ s.1.2.1.val / 2)) ∧
    (∀ s : ChamonStabSite αx αy αz,
      2 * αx - 2 ≤ s.1.1.val → 2 * αz - 2 ≤ s.1.2.2.val → s.1.2.1.val / 2 = αy - 2 →
      chamonSyndrome a₂ b₃ s =
        chamonSyndrome a₂ b₃ ⟨s.1 + (2 : ℕ) • eyPlus, parity_add_two_eyPlus s⟩) := by
  intro b₁ a₂ b₃
  have h1 : ∀ t : ChamonStabSite αx αy αz, t.1.1.val < 2 * αx - 2 → chamonSyndrome a b₁ t = 0 :=
    step1VecAux_correct a b (2 * αx - 2) le_rfl
  obtain ⟨h2X, h2Z⟩ := step2VecAux_correct a b₁ h1 (2 * αz - 2) le_rfl
  have h2XZ : ∀ t : ChamonStabSite αx αy αz,
      t.1.1.val < 2 * αx - 2 ∨ t.1.2.2.val < 2 * αz - 2 → chamonSyndrome a₂ b₁ t = 0 :=
    fun t ht => ht.elim (h2X t) (h2Z t)
  obtain ⟨h3XZ, h3Y⟩ := step3VecAux_correct hcop hy a₂ b₁ h2XZ (αy - 2) le_rfl
  have hsupp : ∀ s : ChamonStabSite αx αy αz, chamonSyndrome a₂ b₃ s ≠ 0 →
      2 * αx - 2 ≤ s.1.1.val ∧ 2 * αz - 2 ≤ s.1.2.2.val ∧ αy - 2 ≤ s.1.2.1.val / 2 := by
    intro s hs
    refine ⟨?_, ?_, ?_⟩
    · by_contra h; exact hs (h3XZ s (Or.inl (by omega)))
    · by_contra h; exact hs (h3XZ s (Or.inr (by omega)))
    · by_contra h; exact hs (h3Y s (by omega))
  exact ⟨hsupp, fun s hsx hsz hsy => step3_pair_eq_of_support hy a₂ b₃ hsupp s hsx hsz hsy⟩

/-- Telescoping Step 4 $y$-line operator for a site `s` at index $\alpha_y - 2$:
$P_Z(s_{\alpha_y - 1}) \cdot P_Z(s_1) \cdot P_Z(s_3) \cdots P_Z(s_{\alpha_y - 2})$
(`main.tex:731–736`). -/
noncomputable def step4LineVec {αx αy αz : ℕ}
    (hcop : Nat.Coprime αx αy) (hy : 3 ≤ αy) (s : ChamonStabSite αx αy αz) :
    ChamonData αx αy αz → ZMod 2 :=
  ∑ j ∈ Finset.range ((αy - 1) / 2 + 1),
    secondNeighborZVec hcop (by omega)
      ⟨s.1 + (4 * j + 2) • eyPlus, parity_add_four_mul_two_eyPlus s j⟩

private lemma chamonSyndrome_step4LineVec {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (hcop : Nat.Coprime αx αy) (hy : 3 ≤ αy) (hodd : Odd αy)
    (s t : ChamonStabSite αx αy αz) :
    chamonSyndrome 0 (step4LineVec hcop hy s) t =
      (if t.1 = s.1 then 1 else 0) + (if t.1 = s.1 + (2 : ℕ) • eyPlus then 1 else 0) := by
  have htel : ∀ r : ℕ,
      chamonSyndrome 0 (∑ j ∈ Finset.range r,
        secondNeighborZVec hcop (by omega)
          ⟨s.1 + (4 * j + 2) • eyPlus, parity_add_four_mul_two_eyPlus s j⟩) t =
        (if t.1 = s.1 then 1 else 0) + (if t.1 = s.1 + (4 * r) • eyPlus then 1 else 0) := by
    intro r
    induction r with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, chamonSyndrome_zero, Pi.zero_apply,
        mul_zero, zero_smul, add_zero]
      exact (zmod2_add_self _).symm
    | succ r ih =>
      rw [Finset.sum_range_succ]
      have hadd := congrFun (chamonSyndrome_add 0
        (∑ j ∈ Finset.range r, secondNeighborZVec hcop (by omega)
          ⟨s.1 + (4 * j + 2) • eyPlus, parity_add_four_mul_two_eyPlus s j⟩) 0
        (secondNeighborZVec hcop (by omega)
          ⟨s.1 + (4 * r + 2) • eyPlus, parity_add_four_mul_two_eyPlus s r⟩)) t
      simp only [add_zero, Pi.add_apply] at hadd
      rw [hadd, ih, (lemma3_secondNeighborZ_syndrome hcop hy
        ⟨s.1 + (4 * r + 2) • eyPlus, parity_add_four_mul_two_eyPlus s r⟩).2.2 t]
      have hp : s.1 + (4 * r + 2) • eyPlus + (2 : ℕ) • eyPlus =
          s.1 + (4 * (r + 1)) • eyPlus := by
        rw [add_assoc, ← add_nsmul, show 4 * r + 2 + 2 = 4 * (r + 1) by ring]
      have hm : s.1 + (4 * r + 2) • eyPlus + (2 : ℕ) • eyMinus = s.1 + (4 * r) • eyPlus := by
        rw [add_nsmul, add_assoc, add_assoc, eyMinus_eq_neg, smul_neg, add_neg_cancel, add_zero]
      rw [hp, hm]
      ring_nf
      have h2 : (2 : ZMod 2) = 0 := by decide
      simp [h2]
  rw [step4LineVec, htel]
  have hmod : (4 * ((αy - 1) / 2 + 1)) • (eyPlus : ChamonSite αx αy αz) = (2 : ℕ) • eyPlus := by
    obtain ⟨m, rfl⟩ := hodd
    have h4 : 4 * ((2 * m + 1 - 1) / 2 + 1) = (2 * (2 * m + 1)) + 2 := by omega
    rw [h4, add_nsmul, eyPlus_def]
    simp only [Prod.smul_mk, Prod.mk_add_mk, nsmul_eq_mul, mul_zero, mul_one,
      ZMod.natCast_self, zero_add]
  rw [hmod]

/-- **Step 4 recovery $Z$-vector** (`main.tex:731–736`). -/
noncomputable def step4Recovery {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (hcop : Nat.Coprime αx αy) (hy : 3 ≤ αy)
    (a b : ChamonData αx αy αz → ZMod 2) : ChamonData αx αy αz → ZMod 2 :=
  ∑ s ∈ Finset.univ.filter (fun s : ChamonStabSite αx αy αz =>
      2 * αx - 2 ≤ s.1.1.val ∧ 2 * αz - 2 ≤ s.1.2.2.val ∧
      s.1.2.1.val / 2 = αy - 2 ∧ chamonSyndrome a b s = 1),
    step4LineVec hcop hy s

/-- Full four-step recovery symplectic pair `(Pr_a, Pr_b)` with $P_r = P_{34} P_2 P_1$
(`main.tex:764–765`). -/
noncomputable def errorEliminationRecovery {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (hcop : Nat.Coprime αx αy) (hy : 3 ≤ αy)
    (a b : ChamonData αx αy αz → ZMod 2) :
    (ChamonData αx αy αz → ZMod 2) × (ChamonData αx αy αz → ZMod 2) :=
  let b1 := step1Recovery a b
  let a2 := step2Recovery a (b + b1)
  let b3 := step3Recovery hcop hy (a + a2) (b + b1)
  let b4 := step4Recovery hcop hy (a + a2) (b + b1 + b3)
  (a2, b1 + b3 + b4)

/-- **Four-step error elimination correctness (`main.tex:626–766`)**: under
$\gcd(\alpha_x, \alpha_y) = 1$, $\alpha_y \ge 3$, and odd $\alpha_y$, for every Pauli error
$(a, b)$, the constructed recovery operator $P_r = P_{34} P_2 P_1$ completely eliminates the
syndrome and returns the error into the stabilizer normalizer $N(\mathcal{S}_{\mathcal{D}})$. -/
theorem errorElimination_correct {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (hcop : Nat.Coprime αx αy) (hy : 3 ≤ αy) (hodd : Odd αy)
    (a b : ChamonData αx αy αz → ZMod 2) :
    let r := errorEliminationRecovery hcop hy a b
    chamonSyndrome (a + r.1) (b + r.2) = 0 ∧
    pauliHermUnitary (a + r.1) (b + r.2) ∈ Subgroup.normalizer
      ((chamonStabilizer αx αy αz).subgroupOf (Matrix.pauliGroup (ChamonData αx αy αz)) :
        Set (Matrix.pauliGroup (ChamonData αx αy αz))) := by
  intro r
  suffices hzero : chamonSyndrome (a + r.1) (b + r.2) = 0 from
    ⟨hzero, (chamonSyndrome_eq_zero_iff_mem_normalizer _ _).mp hzero⟩
  set b₁ := b + step1Recovery a b
  set a₂ := a + step2Recovery a b₁
  set b₃ := b₁ + step3Recovery hcop hy a₂ b₁
  set F := Finset.univ.filter (fun s : ChamonStabSite αx αy αz =>
    2 * αx - 2 ≤ s.1.1.val ∧ 2 * αz - 2 ≤ s.1.2.2.val ∧
    s.1.2.1.val / 2 = αy - 2 ∧ chamonSyndrome a₂ b₃ s = 1)
  obtain ⟨hsupp, heq_pair⟩ := step3Recovery_syndrome hcop hy a b
  funext t
  simp only [Pi.zero_apply]
  have hrec : chamonSyndrome (a + r.1) (b + r.2) t =
      chamonSyndrome a₂ b₃ t +
        ∑ s ∈ F, ((if t.1 = s.1 then 1 else 0) +
          (if t.1 = s.1 + (2 : ℕ) • eyPlus then 1 else 0)) := by
    have hba : a + r.1 = a₂ := rfl
    have hbb : b + r.2 = b₃ + step4Recovery hcop hy a₂ b₃ := by
      simp only [r, errorEliminationRecovery, b₃, b₁, a₂]; abel
    rw [hba, hbb]
    have hadd := congrFun (chamonSyndrome_add a₂ b₃ 0 (step4Recovery hcop hy a₂ b₃)) t
    simp only [add_zero, Pi.add_apply] at hadd
    rw [hadd, step4Recovery, chamonSyndrome_sum_right]
    congr 1
    exact Finset.sum_congr rfl fun s _ => chamonSyndrome_step4LineVec hcop hy hodd s t
  rw [hrec]
  by_cases hband : 2 * αx - 2 ≤ t.1.1.val ∧ 2 * αz - 2 ≤ t.1.2.2.val ∧ αy - 2 ≤ t.1.2.1.val / 2
  · obtain ⟨htx, htz, hty⟩ := hband
    have hty_lt : t.1.2.1.val < 2 * αy := ZMod.val_lt t.1.2.1
    have hcases : t.1.2.1.val / 2 = αy - 2 ∨ t.1.2.1.val / 2 = αy - 1 := by omega
    rcases hcases with hty1 | hty2
    · have hsum_eq : (∑ s ∈ F, ((if t.1 = s.1 then (1 : ZMod 2) else 0) +
          (if t.1 = s.1 + (2 : ℕ) • eyPlus then 1 else 0))) =
          ∑ s ∈ F, if s = t then 1 else 0 := by
        refine Finset.sum_congr rfl fun s hs => ?_
        have hsy := (Finset.mem_filter.mp hs).2.2.2.1
        have hs'y : (s.1 + (2 : ℕ) • eyPlus).2.1.val = s.1.2.1.val + 2 := by
          have : (s.1 + (2 : ℕ) • eyPlus).2.1 = s.1.2.1 + ((2 : ℕ) : ZMod (2 * αy)) := by
            rw [eyPlus_def]; simp
          rw [this, zmod_val_add_nat _ 2 (by omega)]
        have hne2 : t.1 ≠ s.1 + (2 : ℕ) • eyPlus := fun h => by
          have := congrArg (fun p : ChamonSite αx αy αz => p.2.1.val) h; omega
        simp only [hne2, ite_false, add_zero]
        exact ite_zmod2_congr ⟨fun h => (Subtype.ext h).symm, fun h => congrArg Subtype.val h.symm⟩
      rw [hsum_eq]
      rcases zmod2_cases (chamonSyndrome a₂ b₃ t) with h0 | h1
      · rw [h0, zero_add, Finset.sum_eq_zero]
        intro s hs
        have hne : s ≠ t := fun h => by
          have := (Finset.mem_filter.mp hs).2.2.2.2
          rw [h, h0] at this; exact absurd this (by decide)
        simp only [hne, ite_false]
      · have hmem : t ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ t, htx, htz, hty1, h1⟩
        rw [Finset.sum_eq_single t]
        · rw [h1]; simp only [ite_true]; decide
        · intro s _ hne; simp only [hne, ite_false]
        · intro h; exact (h hmem).elim
    · have hpar_prev : siteParity (t.1 + (2 : ℕ) • eyMinus) = 1 := by
        rw [map_add, t.2, map_nsmul, siteParity_eyMinus, nsmul_eq_mul]; decide
      let t₀ : ChamonStabSite αx αy αz := ⟨t.1 + (2 : ℕ) • eyMinus, hpar_prev⟩
      have ht₀_add : t₀.1 + (2 : ℕ) • eyPlus = t.1 := by
        simp only [t₀, eyMinus_eq_neg, smul_neg]; abel
      have ht₀y : t₀.1.2.1.val + 2 = t.1.2.1.val := by
        have ht₀_lt : t₀.1.2.1.val < 2 * αy := ZMod.val_lt t₀.1.2.1
        have h1' : (t₀.1 + (2 : ℕ) • eyPlus).2.1 = t₀.1.2.1 + ((2 : ℕ) : ZMod (2 * αy)) := by
          rw [eyPlus_def]; simp
        have h2' : t.1.2.1.val = (t₀.1.2.1.val + 2) % (2 * αy) := by
          rw [← ht₀_add, h1', ZMod.val_add, ZMod.val_natCast_of_lt (by omega : 2 < 2 * αy)]
        by_cases hlt : t₀.1.2.1.val + 2 < 2 * αy
        · rw [Nat.mod_eq_of_lt hlt] at h2'; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h2'; omega
      have ht₀x : 2 * αx - 2 ≤ t₀.1.1.val := by
        have : t₀.1.1 = t.1.1 := by simp [t₀, eyMinus_def]
        rw [this]; exact htx
      have ht₀z : 2 * αz - 2 ≤ t₀.1.2.2.val := by
        have : t₀.1.2.2 = t.1.2.2 := by simp [t₀, eyMinus_def]
        rw [this]; exact htz
      have ht₀y_div : t₀.1.2.1.val / 2 = αy - 2 := by omega
      have hpair_eq : chamonSyndrome a₂ b₃ t = chamonSyndrome a₂ b₃ t₀ := by
        have := heq_pair t₀ ht₀x ht₀z ht₀y_div
        have hsub : (⟨t₀.1 + (2 : ℕ) • eyPlus, parity_add_two_eyPlus t₀⟩ :
            ChamonStabSite αx αy αz) = t := Subtype.ext ht₀_add
        rw [hsub] at this; exact this.symm
      have hsum_eq : (∑ s ∈ F, ((if t.1 = s.1 then (1 : ZMod 2) else 0) +
          (if t.1 = s.1 + (2 : ℕ) • eyPlus then 1 else 0))) =
          ∑ s ∈ F, if s = t₀ then 1 else 0 := by
        refine Finset.sum_congr rfl fun s hs => ?_
        have hsy := (Finset.mem_filter.mp hs).2.2.2.1
        have hne1 : t.1 ≠ s.1 := fun h => by
          have := congrArg (fun p : ChamonSite αx αy αz => p.2.1.val) h; omega
        simp only [hne1, ite_false, zero_add]
        refine ite_zmod2_congr ⟨fun h => ?_, fun h => by rw [h, ht₀_add]⟩
        apply Subtype.ext
        calc s.1 = (s.1 + (2 : ℕ) • eyPlus) + (2 : ℕ) • eyMinus := by
              rw [eyMinus_eq_neg, smul_neg]; abel
          _ = t.1 + (2 : ℕ) • eyMinus := by rw [← h]
          _ = t₀.1 := rfl
      rw [hpair_eq, hsum_eq]
      rcases zmod2_cases (chamonSyndrome a₂ b₃ t₀) with h0 | h1
      · rw [h0, zero_add, Finset.sum_eq_zero]
        intro s hs
        have hne : s ≠ t₀ := fun h => by
          have := (Finset.mem_filter.mp hs).2.2.2.2
          rw [h, h0] at this; exact absurd this (by decide)
        simp only [hne, ite_false]
      · have hmem : t₀ ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ t₀, ht₀x, ht₀z, ht₀y_div, h1⟩
        rw [Finset.sum_eq_single t₀]
        · rw [h1]; simp only [ite_true]; decide
        · intro s _ hne; simp only [hne, ite_false]
        · intro h; exact (h hmem).elim
  · have hσ0 : chamonSyndrome a₂ b₃ t = 0 := by
      by_contra hnz; exact hband (hsupp t hnz)
    rw [hσ0, zero_add, Finset.sum_eq_zero]
    intro s hs
    obtain ⟨hsx, hsz, hsy, _⟩ := (Finset.mem_filter.mp hs).2
    have hne1 : t.1 ≠ s.1 := fun h => hband ⟨by rw [h]; exact hsx, by rw [h]; exact hsz,
      by rw [h]; omega⟩
    have hne2 : t.1 ≠ s.1 + (2 : ℕ) • eyPlus := fun h => by
      have hs'y : (s.1 + (2 : ℕ) • eyPlus).2.1.val = s.1.2.1.val + 2 := by
        have : (s.1 + (2 : ℕ) • eyPlus).2.1 = s.1.2.1 + ((2 : ℕ) : ZMod (2 * αy)) := by
          rw [eyPlus_def]; simp
        rw [this, zmod_val_add_nat _ 2 (by omega)]
      have hx : t.1.1 = s.1.1 := by rw [h]; simp [eyPlus_def]
      have hz : t.1.2.2 = s.1.2.2 := by rw [h]; simp [eyPlus_def]
      have hy' : t.1.2.1.val = s.1.2.1.val + 2 := by rw [h, hs'y]
      exact hband ⟨by rw [hx]; exact hsx, by rw [hz]; exact hsz, by omega⟩
    simp only [hne1, hne2, ite_false, add_zero]

/-- **Counterexample (`step4_even_alphaY_counterexample`)**: When $\alpha_y = 4$ is even
(e.g. $(\alpha_x, \alpha_y, \alpha_z) = (3, 4, 2)$), every second-nearest-neighbor operator
$P_Z(c)$ preserves the parity of the number of excited stabilizers at even $y$-indices on any
$y$-line. Hence a pair of excitations at $k = 2, 3$ (sites $(0, 5, 0)$ and $(0, 7, 0)$) can never
be eliminated by any product of $P_Z(c)$ operators. -/
theorem step4_even_alphaY_counterexample :
    let s₂ : ChamonStabSite 3 4 2 := ⟨(0, 5, 0), by rw [siteParity_mk]; decide⟩
    let s₃ : ChamonStabSite 3 4 2 := ⟨(0, 7, 0), by rw [siteParity_mk]; decide⟩
    let σ₀ : ChamonStabSite 3 4 2 → ZMod 2 := fun s =>
      (if s = s₂ then 1 else 0) + (if s = s₃ then 1 else 0)
    ∀ C : Finset (ChamonStabSite 3 4 2),
      σ₀ + chamonSyndrome 0
        (∑ c ∈ C, secondNeighborZVec (αx := 3) (αy := 4) (αz := 2) (by decide) (by decide) c) ≠
        0 := by
  intro s₂ s₃ σ₀ C hzero
  let evenLine : Finset (ChamonStabSite 3 4 2) :=
    Finset.univ.filter fun s => s.1.1 = 0 ∧ s.1.2.2 = 0 ∧ (s.1.2.1.val / 2) % 2 = 0
  have hsum0 : ∑ s ∈ evenLine, (σ₀ s + chamonSyndrome 0
      (∑ c ∈ C, secondNeighborZVec (by decide) (by decide) c) s) = 0 := by
    refine Finset.sum_eq_zero fun s _ => congrFun hzero s
  rw [Finset.sum_add_distrib] at hsum0
  have hσ0_sum : ∑ s ∈ evenLine, σ₀ s = 1 := by
    have hs2_in : s₂ ∈ evenLine := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change (0 : ZMod 6) = 0 ∧ (0 : ZMod 4) = 0 ∧ ((5 : ZMod 8).val / 2) % 2 = 0
      decide
    have hs3_out : s₃ ∉ evenLine := by
      intro hmem
      have h := (Finset.mem_filter.mp hmem).2
      change (0 : ZMod 6) = 0 ∧ (0 : ZMod 4) = 0 ∧ ((7 : ZMod 8).val / 2) % 2 = 0 at h
      exact absurd h (by decide)
    simp only [σ₀, Finset.sum_add_distrib]
    rw [Finset.sum_eq_single s₂]
    · rw [Finset.sum_eq_zero]
      · simp
      · intro s hs; have hne : s ≠ s₃ := fun h => hs3_out (h ▸ hs); simp only [hne, ite_false]
    · intro s _ hne; simp only [hne, ite_false]
    · intro h; exact (h hs2_in).elim
  have hC_sum : ∑ s ∈ evenLine, chamonSyndrome 0
      (∑ c ∈ C, secondNeighborZVec (by decide) (by decide) c) s = 0 := by
    simp_rw [chamonSyndrome_sum_right]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun c _ => ?_
    simp_rw [(lemma3_secondNeighborZ_syndrome (αx := 3) (αy := 4) (αz := 2)
      (by decide) (by decide) c).2.2, Finset.sum_add_distrib]
    have hpar_shift : ∀ y : ZMod (2 * 4),
        ((y + (2 : ZMod (2 * 4))).val / 2) % 2 = ((y + -(2 : ZMod (2 * 4))).val / 2) % 2 := by
      decide
    have hsum_pt : ∀ (e : ChamonSite 3 4 2),
        siteParity (c.1 + e) = 1 →
        (∑ s ∈ evenLine, if s.1 = c.1 + e then (1 : ZMod 2) else 0) =
          if (c.1 + e).1 = 0 ∧ (c.1 + e).2.2 = 0 ∧ ((c.1 + e).2.1.val / 2) % 2 = 0
          then 1 else 0 := fun e he => by
      by_cases hm : (⟨c.1 + e, he⟩ : ChamonStabSite 3 4 2) ∈ evenLine
      · have hp : (c.1 + e).1 = 0 ∧ (c.1 + e).2.2 = 0 ∧ ((c.1 + e).2.1.val / 2) % 2 = 0 :=
          (Finset.mem_filter.mp hm).2
        rw [Finset.sum_eq_single ⟨c.1 + e, he⟩]
        · simp only [hp, and_self, ite_true]
        · intro s _ hne; have h1 : s.1 ≠ c.1 + e := fun h => hne (Subtype.ext h)
          simp only [h1, ite_false]
        · intro h; exact (h hm).elim
      · have hnp : ¬ ((c.1 + e).1 = 0 ∧ (c.1 + e).2.2 = 0 ∧ ((c.1 + e).2.1.val / 2) % 2 = 0) :=
          by simpa [evenLine] using hm
        rw [Finset.sum_eq_zero]
        · simp only [hnp, ite_false]
        · intro s hs
          have h1 : s.1 ≠ c.1 + e := fun h => by
            have heq : s = ⟨c.1 + e, he⟩ := Subtype.ext h
            exact hm (heq ▸ hs)
          simp only [h1, ite_false]
    have hp1 : siteParity (c.1 + (2 : ℕ) • eyPlus) = 1 := parity_add_two_eyPlus c
    have hp2 : siteParity (c.1 + (2 : ℕ) • eyMinus) = 1 := by
      rw [map_add, c.2, map_nsmul, siteParity_eyMinus, nsmul_eq_mul]; decide
    rw [hsum_pt _ hp1, hsum_pt _ hp2]
    have hiff : ((c.1 + (2 : ℕ) • eyPlus).1 = 0 ∧ (c.1 + (2 : ℕ) • eyPlus).2.2 = 0 ∧
        ((c.1 + (2 : ℕ) • eyPlus).2.1.val / 2) % 2 = 0) ↔
        ((c.1 + (2 : ℕ) • eyMinus).1 = 0 ∧ (c.1 + (2 : ℕ) • eyMinus).2.2 = 0 ∧
        ((c.1 + (2 : ℕ) • eyMinus).2.1.val / 2) % 2 = 0) := by
      simp only [eyPlus_def, eyMinus_def, Prod.smul_mk, Prod.fst_add, Prod.snd_add,
        nsmul_eq_mul, Nat.cast_ofNat, mul_zero, mul_one, mul_neg, add_zero]
      rw [hpar_shift c.1.2.1]
    rw [ite_zmod2_congr hiff, zmod2_add_self]
  rw [hσ0_sum, hC_sum, add_zero] at hsum0
  exact absurd hsum0 (by decide)

/-- **Example 2 (`main.tex:738–743`)**: Explicit Step 4 trace at
$(\alpha_x, \alpha_y, \alpha_z) = (3, 5, 2)$ on the $y$-line $x = 0, z = 0$: starting from
excitations at $k = 3, 4$ ($s_3 = (0,7,0)$, $s_4 = (0,9,0)$), applying $P_Z(s_4)$ moves the
excitations to $\{s_0, s_4\}$, applying $P_Z(s_1)$ moves them to $\{s_2, s_4\}$, and applying
$P_Z(s_3)$ eliminates all excitations. -/
theorem example2_step4_alphaY_five :
    let s₀ : ChamonStabSite 3 5 2 := ⟨(0, 1, 0), by rw [siteParity_mk]; decide⟩
    let s₁ : ChamonStabSite 3 5 2 := ⟨(0, 3, 0), by rw [siteParity_mk]; decide⟩
    let s₂ : ChamonStabSite 3 5 2 := ⟨(0, 5, 0), by rw [siteParity_mk]; decide⟩
    let s₃ : ChamonStabSite 3 5 2 := ⟨(0, 7, 0), by rw [siteParity_mk]; decide⟩
    let s₄ : ChamonStabSite 3 5 2 := ⟨(0, 9, 0), by rw [siteParity_mk]; decide⟩
    let σ₀ : ChamonStabSite 3 5 2 → ZMod 2 := fun s =>
      (if s.1 = s₃.1 then 1 else 0) + (if s.1 = s₄.1 then 1 else 0)
    let pz := secondNeighborZVec (αx := 3) (αy := 5) (αz := 2) (by decide) (by decide)
    (∀ s, (σ₀ + chamonSyndrome 0 (pz s₄)) s =
      (if s.1 = s₀.1 then 1 else 0) + (if s.1 = s₄.1 then 1 else 0)) ∧
    (∀ s, (σ₀ + chamonSyndrome 0 (pz s₄ + pz s₁)) s =
      (if s.1 = s₂.1 then 1 else 0) + (if s.1 = s₄.1 then 1 else 0)) ∧
    (σ₀ + chamonSyndrome 0 (pz s₄ + pz s₁ + pz s₃) = 0) := by
  intro s₀ s₁ s₂ s₃ s₄ σ₀ pz
  have hpz : ∀ c s : ChamonStabSite 3 5 2,
      chamonSyndrome 0 (pz c) s =
        (if s.1 = c.1 + (2 : ℕ) • eyPlus then 1 else 0) +
        (if s.1 = c.1 + (2 : ℕ) • eyMinus then 1 else 0) :=
    fun c s => (lemma3_secondNeighborZ_syndrome (αx := 3) (αy := 5) (αz := 2)
      (by decide) (by decide) c).2.2 s
  have h4p : s₄.1 + (2 : ℕ) • eyPlus = s₀.1 := by dsimp only [s₄, s₀]; rw [eyPlus_def]; decide
  have h4m : s₄.1 + (2 : ℕ) • eyMinus = s₃.1 := by dsimp only [s₄, s₃]; rw [eyMinus_def]; decide
  have h1p : s₁.1 + (2 : ℕ) • eyPlus = s₂.1 := by dsimp only [s₁, s₂]; rw [eyPlus_def]; decide
  have h1m : s₁.1 + (2 : ℕ) • eyMinus = s₀.1 := by dsimp only [s₁, s₀]; rw [eyMinus_def]; decide
  have h3p : s₃.1 + (2 : ℕ) • eyPlus = s₄.1 := by dsimp only [s₃, s₄]; rw [eyPlus_def]; decide
  have h3m : s₃.1 + (2 : ℕ) • eyMinus = s₂.1 := by dsimp only [s₃, s₂]; rw [eyMinus_def]; decide
  have h2 : (2 : ZMod 2) = 0 := by decide
  refine ⟨fun s => ?_, fun s => ?_, funext fun s => ?_⟩
  · simp only [Pi.add_apply, σ₀, hpz, h4p, h4m]; ring_nf; simp [h2]
  · have ha := congrFun (chamonSyndrome_add 0 (pz s₄) 0 (pz s₁)) s
    simp only [add_zero, Pi.add_apply] at ha
    simp only [Pi.add_apply, ha, σ₀, hpz, h4p, h4m, h1p, h1m]; ring_nf; simp [h2]
  · have ha1 := congrFun (chamonSyndrome_add 0 (pz s₄ + pz s₁) 0 (pz s₃)) s
    have ha2 := congrFun (chamonSyndrome_add 0 (pz s₄) 0 (pz s₁)) s
    simp only [add_zero, Pi.add_apply] at ha1 ha2
    simp only [Pi.add_apply, Pi.zero_apply, ha1, ha2, σ₀, hpz, h4p, h4m, h1p, h1m, h3p, h3m]
    ring_nf; simp [h2]

/-! ### 2. Global randomized error correction properties (`Section 5.2.2`, `main.tex:771–808`) -/

/-- Even-parity torus translation on data qubits by `t : ChamonData αx αy αz`. -/
def translateDataEquiv {αx αy αz : ℕ} (t : ChamonData αx αy αz) :
    ChamonData αx αy αz ≃ ChamonData αx αy αz where
  toFun d := ⟨d.1 + t.1, by rw [map_add, d.2, t.2, add_zero]⟩
  invFun d := ⟨d.1 - t.1, by rw [map_sub, d.2, t.2, sub_zero]⟩
  left_inv d := Subtype.ext (add_sub_cancel_right d.1 t.1)
  right_inv d := Subtype.ext (sub_add_cancel d.1 t.1)

/-- Even-parity torus translation on stabilizer sites by `t : ChamonData αx αy αz`. -/
def translateStabEquiv {αx αy αz : ℕ} (t : ChamonData αx αy αz) :
    ChamonStabSite αx αy αz ≃ ChamonStabSite αx αy αz where
  toFun s := ⟨s.1 + t.1, by rw [map_add, s.2, t.2, add_zero]⟩
  invFun s := ⟨s.1 - t.1, by rw [map_sub, s.2, t.2, sub_zero]⟩
  left_inv s := Subtype.ext (add_sub_cancel_right s.1 t.1)
  right_inv s := Subtype.ext (sub_add_cancel s.1 t.1)

/-- Translate a Pauli binary vector on data qubits by `t` (`(translateVec t v) (d + t) = v d`). -/
def translateVec {αx αy αz : ℕ} (t : ChamonData αx αy αz)
    (v : ChamonData αx αy αz → ZMod 2) : ChamonData αx αy αz → ZMod 2 :=
  fun d => v ((translateDataEquiv t).symm d)

theorem translateVec_apply {αx αy αz : ℕ} (t : ChamonData αx αy αz)
    (v : ChamonData αx αy αz → ZMod 2) (d : ChamonData αx αy αz) :
    translateVec t v d = v ((translateDataEquiv t).symm d) := by rfl

private lemma stabXVec_translate {αx αy αz : ℕ} (t : ChamonData αx αy αz)
    (s : ChamonStabSite αx αy αz) (d : ChamonData αx αy αz) :
    stabXVec (translateStabEquiv t s) (translateDataEquiv t d) = stabXVec s d := by
  simp only [stabXVec_apply, siteInd_apply, translateStabEquiv, translateDataEquiv,
    Equiv.coe_fn_mk]
  have hiff : ∀ e : ChamonSite αx αy αz, (d.1 + t.1 = s.1 + t.1 + e) ↔ (d.1 = s.1 + e) :=
    fun e => by
      rw [add_right_comm s.1 t.1 e]
      exact add_right_cancel_iff
  rw [ite_zmod2_congr (hiff exPlus), ite_zmod2_congr (hiff exMinus),
    ite_zmod2_congr (hiff eyPlus), ite_zmod2_congr (hiff eyMinus)]

private lemma stabZVec_translate {αx αy αz : ℕ} (t : ChamonData αx αy αz)
    (s : ChamonStabSite αx αy αz) (d : ChamonData αx αy αz) :
    stabZVec (translateStabEquiv t s) (translateDataEquiv t d) = stabZVec s d := by
  simp only [stabZVec_apply, siteInd_apply, translateStabEquiv, translateDataEquiv,
    Equiv.coe_fn_mk]
  have hiff : ∀ e : ChamonSite αx αy αz, (d.1 + t.1 = s.1 + t.1 + e) ↔ (d.1 = s.1 + e) :=
    fun e => by
      rw [add_right_comm s.1 t.1 e]
      exact add_right_cancel_iff
  rw [ite_zmod2_congr (hiff eyPlus), ite_zmod2_congr (hiff eyMinus),
    ite_zmod2_congr (hiff ezPlus), ite_zmod2_congr (hiff ezMinus)]

/-- **Translation invariance of the Chamon syndrome (`Section 5.2.2`, `main.tex:777–782`)**:
shifting both the Pauli error `(a, b)` and the stabilizer site `s` by any data-qubit displacement
`t` leaves the syndrome invariant. -/
theorem chamonSyndrome_translate {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (t : ChamonData αx αy αz) (a b : ChamonData αx αy αz → ZMod 2)
    (s : ChamonStabSite αx αy αz) :
    chamonSyndrome (translateVec t a) (translateVec t b) (translateStabEquiv t s) =
      chamonSyndrome a b s := by
  rw [chamonSyndrome_def, chamonSyndrome_def, symplecticPairing_def, symplecticPairing_def]
  simp only [dotProduct]
  have hX : ∑ d : ChamonData αx αy αz,
      stabXVec (translateStabEquiv t s) d * translateVec t b d =
      ∑ d : ChamonData αx αy αz, stabXVec s d * b d := by
    rw [← Equiv.sum_comp (translateDataEquiv t)]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [stabXVec_translate, translateVec_apply, Equiv.symm_apply_apply]
  have hZ : ∑ d : ChamonData αx αy αz,
      stabZVec (translateStabEquiv t s) d * translateVec t a d =
      ∑ d : ChamonData αx αy αz, stabZVec s d * a d := by
    rw [← Equiv.sum_comp (translateDataEquiv t)]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [stabZVec_translate, translateVec_apply, Equiv.symm_apply_apply]
  rw [hX, hZ]

/-- Four-step recovery operator starting from an arbitrary data qubit `t` (`main.tex:777–782`). -/
noncomputable def shiftedErrorEliminationRecovery {αx αy αz : ℕ}
    [NeZero αx] [NeZero αy] [NeZero αz]
    (hcop : Nat.Coprime αx αy) (hy : 3 ≤ αy)
    (t : ChamonData αx αy αz) (a b : ChamonData αx αy αz → ZMod 2) :
    (ChamonData αx αy αz → ZMod 2) × (ChamonData αx αy αz → ZMod 2) :=
  let r := errorEliminationRecovery hcop hy
    (fun d => a (translateDataEquiv t d)) (fun d => b (translateDataEquiv t d))
  (translateVec t r.1, translateVec t r.2)

/-- **Randomized-origin four-step error elimination (`Section 5.2.2`, `main.tex:777–782`)**:
for any starting data qubit `t : ChamonData αx αy αz`, the shifted four-step recovery eliminates
all stabilizer excitations and returns the error into the stabilizer normalizer. -/
theorem shiftedErrorElimination_correct {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (hcop : Nat.Coprime αx αy) (hy : 3 ≤ αy) (hodd : Odd αy)
    (t : ChamonData αx αy αz) (a b : ChamonData αx αy αz → ZMod 2) :
    let r := shiftedErrorEliminationRecovery hcop hy t a b
    chamonSyndrome (a + r.1) (b + r.2) = 0 ∧
    pauliHermUnitary (a + r.1) (b + r.2) ∈ Subgroup.normalizer
      ((chamonStabilizer αx αy αz).subgroupOf (Matrix.pauliGroup (ChamonData αx αy αz)) :
        Set (Matrix.pauliGroup (ChamonData αx αy αz))) := by
  intro r
  suffices hzero : chamonSyndrome (a + r.1) (b + r.2) = 0 from
    ⟨hzero, (chamonSyndrome_eq_zero_iff_mem_normalizer _ _).mp hzero⟩
  set a' : ChamonData αx αy αz → ZMod 2 := fun d => a (translateDataEquiv t d)
  set b' : ChamonData αx αy αz → ZMod 2 := fun d => b (translateDataEquiv t d)
  set r₀ := errorEliminationRecovery hcop hy a' b'
  have hr₀ := (errorElimination_correct hcop hy hodd a' b').1
  funext s
  have ha : a + r.1 = translateVec t (a' + r₀.1) := by
    funext d
    simp only [r, shiftedErrorEliminationRecovery, translateVec_apply, Pi.add_apply, a', b', r₀,
      Equiv.apply_symm_apply]
  have hb : b + r.2 = translateVec t (b' + r₀.2) := by
    funext d
    simp only [r, shiftedErrorEliminationRecovery, translateVec_apply, Pi.add_apply, a', b', r₀,
      Equiv.apply_symm_apply]
  rw [ha, hb, ← (translateStabEquiv t).apply_symm_apply s, chamonSyndrome_translate, hr₀]
  rfl

/-- Parity of the number of $X$-flips of `a` in the plane $z = z_0$ perpendicular to the $z$-axis
(`Section 5.2.2`, `main.tex:791–793`). -/
def zPlaneXParity {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (z₀ : ZMod (2 * αz)) (a : ChamonData αx αy αz → ZMod 2) : ZMod 2 :=
  ∑ d ∈ Finset.univ.filter (fun d : ChamonData αx αy αz => d.1.2.2 = z₀), a d

theorem zPlaneXParity_add {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (z₀ : ZMod (2 * αz)) (a₁ a₂ : ChamonData αx αy αz → ZMod 2) :
    zPlaneXParity z₀ (a₁ + a₂) = zPlaneXParity z₀ a₁ + zPlaneXParity z₀ a₂ := by
  simp only [zPlaneXParity, Pi.add_apply, Finset.sum_add_distrib]

/-- Every stabilizer generator $S_s$ has even $X$-weight in every fixed $z$-plane $z = z_0$. -/
theorem zPlaneXParity_stabXVec {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (z₀ : ZMod (2 * αz)) (s : ChamonStabSite αx αy αz) :
    zPlaneXParity z₀ (stabXVec s) = 0 := by
  have hpt : ∀ p : ChamonSite αx αy αz, siteParity p = 0 →
      zPlaneXParity z₀ (siteInd p) = if p.2.2 = z₀ then 1 else 0 := fun p hp => by
    unfold zPlaneXParity
    by_cases hz : p.2.2 = z₀
    · have hmem : (⟨p, hp⟩ : ChamonData αx αy αz) ∈
          Finset.univ.filter (fun d : ChamonData αx αy αz => d.1.2.2 = z₀) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩
      rw [Finset.sum_eq_single ⟨p, hp⟩]
      · simp [siteInd_apply, hz]
      · intro d _ hne
        have : d.1 ≠ p := fun h => hne (Subtype.ext h)
        simp [siteInd_apply, this]
      · intro h; exact (h hmem).elim
    · rw [Finset.sum_eq_zero]
      · simp [hz]
      · intro d hd
        have hdz : d.1.2.2 = z₀ := (Finset.mem_filter.mp hd).2
        have : d.1 ≠ p := fun h => hz (by rw [← h, hdz])
        simp [siteInd_apply, this]
  have hsum : zPlaneXParity z₀ (stabXVec s) =
      zPlaneXParity z₀ (siteInd (s.1 + exPlus)) + zPlaneXParity z₀ (siteInd (s.1 + exMinus)) +
      zPlaneXParity z₀ (siteInd (s.1 + eyPlus)) + zPlaneXParity z₀ (siteInd (s.1 + eyMinus)) := by
    simp only [zPlaneXParity, stabXVec_apply, Finset.sum_add_distrib]
  rw [hsum,
    hpt _ (parity_add_step s exPlus siteParity_exPlus),
    hpt _ (parity_add_step s exMinus siteParity_exMinus),
    hpt _ (parity_add_step s eyPlus siteParity_eyPlus),
    hpt _ (parity_add_step s eyMinus siteParity_eyMinus)]
  have hz1 : (s.1 + exPlus).2.2 = s.1.2.2 := by rw [exPlus_def]; simp
  have hz2 : (s.1 + exMinus).2.2 = s.1.2.2 := by rw [exMinus_def]; simp
  have hz3 : (s.1 + eyPlus).2.2 = s.1.2.2 := by rw [eyPlus_def]; simp
  have hz4 : (s.1 + eyMinus).2.2 = s.1.2.2 := by rw [eyMinus_def]; simp
  rw [hz1, hz2, hz3, hz4, zmod2_add_self, zero_add, zmod2_add_self]

/-- Any product of stabilizers leaves the $z$-plane $X$-flip parity invariant. -/
theorem zPlaneXParity_add_stabilizers {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (z₀ : ZMod (2 * αz)) (a : ChamonData αx αy αz → ZMod 2)
    (S : Finset (ChamonStabSite αx αy αz)) :
    zPlaneXParity z₀ (a + ∑ s ∈ S, stabXVec s) = zPlaneXParity z₀ a := by
  classical
  rw [zPlaneXParity_add]
  have hS : zPlaneXParity z₀ (∑ s ∈ S, stabXVec s) = 0 := by
    induction S using Finset.induction_on with
    | empty => simp [zPlaneXParity]
    | insert s T hs ih =>
      rw [Finset.sum_insert hs, zPlaneXParity_add, zPlaneXParity_stabXVec, ih, add_zero]
  rw [hS, add_zero]

/-- Base points $g_0=(0,0,0), g_1=(1,1,0), g_2=(1,0,1), g_3=(0,1,1)$ of the four half-plane
logical $X$ operators $\mathcal{D}_x^{g_i}$ (`Eq. (3)`, `main.tex:287–293`). -/
def halfPlaneXOrigin (αx αy αz : ℕ) : Fin 4 → ChamonSite αx αy αz
  | ⟨0, _⟩ => (0, 0, 0)
  | ⟨1, _⟩ => (1, 1, 0)
  | ⟨2, _⟩ => (1, 0, 1)
  | ⟨3, _⟩ => (0, 1, 1)

/-- Indicator vector of the half-plane logical $X$ support $\mathcal{D}_x^{g_i}$
(`Eq. (3)`, `main.tex:289–293, 791–793`): data qubits with $x = g_{i,x}$ and even offset in
$(y, z)$ from $g_i$. -/
def halfPlaneXIndicator {αx αy αz : ℕ} (i : Fin 4) (d : ChamonData αx αy αz) : ZMod 2 :=
  if d.1.1 = (halfPlaneXOrigin αx αy αz i).1 ∧
      siteMod2 d.1 = siteMod2 (halfPlaneXOrigin αx αy αz i) then 1 else 0

private lemma parity_halfPlaneXOrigin {αx αy αz : ℕ} (i : Fin 4) :
    siteParity (halfPlaneXOrigin αx αy αz i) = 0 := by
  fin_cases i <;>
    simp only [halfPlaneXOrigin, siteParity_mk, map_zero, map_one, add_zero, zero_add] <;>
    decide

/-- **Logical $X$-failure parity check (`Section 5.2.2`, `main.tex:791–793`)**:
on any $z$-plane $z = z_0$ matching the $z$-parity of $g_i$, the half-plane logical $X$ operator
$X|_{\mathcal{D}_x^{g_i}}$ has $X$-weight $\alpha_y$ (hence parity $(\alpha_y : \mathbb{Z}_2)$,
which equals $1$ whenever $\alpha_y$ is odd). Combined with `zPlaneXParity_add_stabilizers`, any
stabilizer-equivalent representative of $X|_{\mathcal{D}_x^{g_i}}$ has an odd number of $X$-flips
in the plane $z = z_0$. -/
theorem zPlaneXParity_halfPlaneXIndicator {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (i : Fin 4) (z₀ : ZMod (2 * αz))
    (hz : ZMod.castHom (dvd_mul_right 2 αz) (ZMod 2) z₀ =
      ZMod.castHom (dvd_mul_right 2 αz) (ZMod 2) (halfPlaneXOrigin αx αy αz i).2.2) :
    zPlaneXParity z₀ (halfPlaneXIndicator (αx := αx) (αy := αy) (αz := αz) i) =
      (αy : ZMod 2) := by
  let g := halfPlaneXOrigin αx αy αz i
  let S := Finset.univ.filter (fun d : ChamonData αx αy αz =>
    d.1.2.2 = z₀ ∧ d.1.1 = g.1 ∧ siteMod2 d.1 = siteMod2 g)
  have hsum : zPlaneXParity z₀ (halfPlaneXIndicator (αx := αx) (αy := αy) (αz := αz) i) =
      (S.card : ZMod 2) := by
    unfold zPlaneXParity
    simp only [halfPlaneXIndicator, Finset.sum_boole, Finset.filter_filter]
    rfl
  rw [hsum]
  let f : Fin αy → ChamonData αx αy αz := fun k =>
    ⟨(g.1, g.2.1 + ((2 * k.1 : ℕ) : ZMod (2 * αy)), z₀), by
      rw [siteParity_mk, map_add, hz]
      have h2k : ZMod.castHom (dvd_mul_right 2 αy) (ZMod 2)
          ((2 * k.1 : ℕ) : ZMod (2 * αy)) = 0 := by
        rw [map_natCast, Nat.cast_mul, ZMod.natCast_self, zero_mul]
      rw [h2k, add_zero]
      have hpar : siteParity (g.1, g.2.1, g.2.2) = 0 :=
        parity_halfPlaneXOrigin (αx := αx) (αy := αy) (αz := αz) i
      rw [siteParity_mk] at hpar
      exact hpar⟩
  have hcard : S.card = αy := by
    have hbij : S = Finset.image f Finset.univ := by
      ext d
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨hdz, hdx, hmod⟩
        have hy_mod : ZMod.castHom (dvd_mul_right 2 αy) (ZMod 2) (d.1.2.1 - g.2.1) = 0 := by
          rw [map_sub]
          have := congrArg (fun p => p.2.1) hmod
          simp only [siteMod2_apply] at this
          rw [this, sub_self]
        have hval_even : (d.1.2.1 - g.2.1).val % 2 = 0 := by
          rw [← zmod_castHom_val, hy_mod]; rfl
        have hval_lt : (d.1.2.1 - g.2.1).val < 2 * αy := ZMod.val_lt _
        refine ⟨⟨(d.1.2.1 - g.2.1).val / 2, by omega⟩, Subtype.ext ?_⟩
        refine Prod.ext hdx.symm (Prod.ext ?_ hdz.symm)
        dsimp only [f]
        have heq : 2 * ((d.1.2.1 - g.2.1).val / 2) = (d.1.2.1 - g.2.1).val := by omega
        rw [heq, ZMod.natCast_zmod_val, add_sub_cancel]
      · rintro ⟨k, rfl⟩
        refine ⟨rfl, rfl, ?_⟩
        rw [siteMod2_apply, siteMod2_apply]
        refine Prod.ext rfl (Prod.ext ?_ hz)
        dsimp only [f]
        rw [map_add]
        have h2k : ZMod.castHom (dvd_mul_right 2 αy) (ZMod 2)
            ((2 * k.1 : ℕ) : ZMod (2 * αy)) = 0 := by
          rw [map_natCast, Nat.cast_mul, ZMod.natCast_self, zero_mul]
        rw [h2k, add_zero]
    rw [hbij, Finset.card_image_of_injective]
    · simp
    · intro k₁ k₂ hk
      have hy := congrArg (fun d : ChamonData αx αy αz => d.1.2.1) hk
      dsimp only [f] at hy
      have h2 := add_left_cancel hy
      have hv := congrArg ZMod.val h2
      rw [ZMod.val_natCast_of_lt (by omega : 2 * k₁.1 < 2 * αy),
        ZMod.val_natCast_of_lt (by omega : 2 * k₂.1 < 2 * αy)] at hv
      exact Fin.ext (by omega)
  rw [hcard]

theorem zPlaneXParity_halfPlaneX_odd {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (hodd : Odd αy) (i : Fin 4) (z₀ : ZMod (2 * αz))
    (hz : ZMod.castHom (dvd_mul_right 2 αz) (ZMod 2) z₀ =
      ZMod.castHom (dvd_mul_right 2 αz) (ZMod 2) (halfPlaneXOrigin αx αy αz i).2.2)
    (S : Finset (ChamonStabSite αx αy αz)) :
    zPlaneXParity z₀ (halfPlaneXIndicator (αx := αx) (αy := αy) (αz := αz) i +
      ∑ s ∈ S, stabXVec s) = 1 := by
  rw [zPlaneXParity_add_stabilizers, zPlaneXParity_halfPlaneXIndicator i z₀ hz]
  obtain ⟨m, rfl⟩ := hodd
  push_cast
  have h2 : (2 : ZMod 2) = 0 := by decide
  simp [h2]


end

end Papers.arxiv_2303_05267
