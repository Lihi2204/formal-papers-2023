module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Göller, Nathan Grosshans, "The
   $\mathsf{AC}^0$-Complexity Of Visibly Pushdown Languages", arXiv:2302.13116,
   https://arxiv.org/abs/2302.13116, DOI: https://doi.org/10.46298/lmcs-22(3:5)2026. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13116.CircuitComplexity
public import CslibFrontier.Computability.Circuit.Boolean.Smolensky
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Disjoint-Union Reductions and Circuit Benchmark Languages ($\mathsf{MOD}_m$, $\mathsf{EQ}$)

This module continues the circuit-complexity preliminaries of Section 2.2 of *"The
$\mathsf{AC}^0$-Complexity Of Visibly Pushdown Languages"* (Göller & Grosshans,
`arXiv:2302.13116`):

* Constant-depth reductions for tagged disjoint unions (`disjointUnionLang_cdReduces_inj`,
  `disjointUnionLang_cdReduces_of_forall`).
* $\mathsf{MOD}_m \in \mathsf{ACC}^0 \setminus \mathsf{AC}^0$ for all $m \ge 2$ via
  Razborov–Smolensky (`modLang_mem_ACC0`, `modLang_not_inAC0`).
* Symmetric-language reductions to $\mathsf{EQ}$ (`CDReducesBool.symmetric_to_eqLang`),
  $\mathsf{MOD}_m \le_{\mathrm{cd}} \mathsf{EQ}$, $\mathsf{MAJ} \le_{\mathrm{cd}} \mathsf{EQ}$,
  $\mathsf{EQ} \in \mathsf{TC}^0$, and `TC0Poly`-completeness of $\mathsf{EQ}$.

## Main results

* `disjointUnionLang_cdReduces_inj`, `disjointUnionLang_cdReduces_of_forall`
* `modLang_mem_ACC0`, `modLang_not_inAC0`, `modLang_cdReduces_eqLang`
* `eqLang_mem_TC0Poly`, `eqLang_mem_TC0`, `majority_cdReduces_eqLang`, `eqLang_TC0Poly_complete`
-/

public section

namespace Papers.arxiv_2302_13116

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

/-! ### Disjoint-union reductions -/

/-- Constant-depth reduction from each summand `L i` into `disjointUnionLang L`. -/
theorem disjointUnionLang_cdReduces_inj {ι α : Type*}
    (Eα : AlphabetEncoding α) (Esum : AlphabetEncoding (ι ⊕ α))
    (L : ι → Language α) (i : ι) :
    CDReduces Eα Esum (L i) (disjointUnionLang L) := by
  refine CDReduces.of_uniformHom Eα Esum [Sum.inl i] [] 1 (fun a => [Sum.inr a])
    (fun _ => rfl) fun w => ?_
  simp only [mem_disjointUnionLang, List.append_nil, List.singleton_append]
  have hfm : w.flatMap (fun a : α => ([Sum.inr a] : List (ι ⊕ α))) =
      w.map (Sum.inr : α → ι ⊕ α) := by
    induction w with
    | nil => rfl
    | cons a w ih => simp [List.flatMap_cons, ih]
  rw [hfm]
  constructor
  · intro hw; exact ⟨i, w, rfl, hw⟩
  · rintro ⟨j, u, heq, hu⟩
    have ⟨hij, hwu⟩ := List.cons.inj heq
    cases hij
    have : u = w := List.map_injective_iff.mpr Sum.inr_injective hwu.symm
    rwa [← this]

/-- Constant-depth reduction from a finite disjoint union `disjointUnionLang L` to `B` whenever
each component `L i` constant-depth reduces to `B`. -/
theorem disjointUnionLang_cdReduces_of_forall {ι α β : Type*} [Finite ι]
    (Eα : AlphabetEncoding α) (Esum : AlphabetEncoding (ι ⊕ α)) (Eβ : AlphabetEncoding β)
    (L : ι → Language α) (B : Language β)
    (h : ∀ i : ι, CDReduces Eα Eβ (L i) B) :
    CDReduces Esum Eβ (disjointUnionLang L) B := by
  have : Fintype ι := Fintype.ofFinite ι
  classical
  let Li : ι → Language (ι ⊕ α) := fun i =>
    { w | ∃ u ∈ L i, w = Sum.inl i :: u.map Sum.inr }
  have hunion : encodeLang Esum (disjointUnionLang L) = ⨆ i : ι, encodeLang Esum (Li i) := by
    ext x
    simp only [Language.mem_iSup, mem_encodeLang_iff, mem_disjointUnionLang, Li]
    constructor
    · rintro ⟨w, ⟨i, u, rfl, hu⟩, rfl⟩; exact ⟨i, _, ⟨u, hu, rfl⟩, rfl⟩
    · rintro ⟨i, w, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨_, ⟨i, u, rfl, hu⟩, rfl⟩
  have hcomp : ∀ i : ι, CDReducesBool (encodeLang Esum (Li i)) (encodeLang Eβ B) := by
    intro i
    let validTag : Language (ι ⊕ α) :=
      { w | ∃ u : List α, w = Sum.inl i :: u.map Sum.inr }
    have htag_AC0 : encodeLang Esum validTag ∈ AC0 := by
      let K := 2 ^ Esum.width * (Esum.width + 1) + 1
      refine ConstDepth.mem_iff.2 ⟨4, fun n => n * K + 2, by fun_prop, fun n => ?_⟩
      by_cases hdiv : Esum.width ∣ n ∧ 1 ≤ n / Esum.width
      · obtain ⟨⟨r, hr⟩, hrpos⟩ := hdiv
        have hr_eq : n / Esum.width = r := by rw [hr, Nat.mul_div_cancel_left r Esum.pos]
        have hr1 : 1 ≤ r := hr_eq ▸ hrpos
        have hmul : r * Esum.width = n := by rw [hr, Nat.mul_comm]
        let check : Fin r → Formula Unbounded.signature n := fun pos =>
          let fn : BitString Esum.width → Bool :=
            if pos.val = 0 then fun v => decide (Esum.encode (Sum.inl i) = v)
            else fun v => decide (∃ a : α, Esum.encode (Sum.inr a) = v)
          unboundedDNF fn (fun t => ⟨pos.val * Esum.width + t.val, by
            have : pos.val * Esum.width + t.val < r * Esum.width := by
              calc pos.val * Esum.width + t.val < pos.val * Esum.width + Esum.width :=
                    Nat.add_lt_add_left t.isLt _
                _ = (pos.val + 1) * Esum.width := by ring
                _ ≤ r * Esum.width := Nat.mul_le_mul_right _ pos.isLt
            omega⟩)
        refine ⟨(Formula.gate (σ := Unbounded.signature) (.and r) check).toCircuit,
          fun x => ?_, ?_, ?_⟩
        · funext o; rw [Subsingleton.elim o 0, single_apply, Bool.eq_iff_iff]
          rw [Formula.eval_toCircuit]
          simp only [Formula.eval_gate, Unbounded.interpretation_and, decide_eq_true_iff,
            check, eval_unboundedDNF, Language.slice_eq_true_iff, validTag]
          constructor
          · intro hall
            have hrest : ∀ k : Fin (r - 1),
                ∃ a : α, Esum.encode (Sum.inr a) =
                  fun t : Fin Esum.width => x ⟨(k.val + 1) * Esum.width + t.val, by
                    have : (k.val + 1) * Esum.width + t.val < r * Esum.width := by
                      calc (k.val + 1) * Esum.width + t.val <
                            (k.val + 1) * Esum.width + Esum.width := Nat.add_lt_add_left t.isLt _
                        _ = (k.val + 2) * Esum.width := by ring
                        _ ≤ r * Esum.width := Nat.mul_le_mul_right _ (by omega)
                    omega⟩ := by
              intro k
              have hk := hall ⟨k.val + 1, by omega⟩
              simpa using hk
            choose u hu using hrest
            have h0 : Esum.encode (Sum.inl i) =
                fun t : Fin Esum.width => x ⟨t.val, by
                  have : t.val < r * Esum.width :=
                    lt_of_lt_of_le t.isLt (Nat.le_mul_of_pos_left _ (by omega))
                  omega⟩ := by
              simpa using hall ⟨0, by omega⟩
            refine ⟨Sum.inl i :: (List.ofFn u).map Sum.inr, ⟨List.ofFn u, rfl⟩, ?_⟩
            have hlen : (encodeWord Esum (Sum.inl i :: (List.ofFn u).map Sum.inr)).length = n := by
              rw [encodeWord_length]
              simp only [List.length_cons, List.length_map, List.length_ofFn]
              rw [show r - 1 + 1 = r by omega]; exact hmul
            refine List.ext_getElem (by rw [hlen, List.length_ofFn]) fun t ht₁ ht₂ => ?_
            simp only [List.length_ofFn] at ht₂
            let p : Fin r := ⟨t / Esum.width,
              Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, hmul]; exact ht₂)⟩
            let b : Fin Esum.width := ⟨t % Esum.width, Nat.mod_lt t Esum.pos⟩
            have ht_eq : p.val * Esum.width + b.val = t := by
              simpa [p, b, Nat.mul_comm] using Nat.div_add_mod t Esum.width
            let w : Fin r → ι ⊕ α := fun k =>
              if hk : k.val = 0 then Sum.inl i else Sum.inr (u ⟨k.val - 1, by omega⟩)
            have hw_eq : List.ofFn w = Sum.inl i :: (List.ofFn u).map Sum.inr := by
              refine List.ext_getElem (by simp; omega) fun q hq₁ hq₂ => ?_
              rw [List.getElem_ofFn]
              cases q with
              | zero => simp [w]
              | succ q => simp [w]
            simp only [← hw_eq]
            have hget := encodeWord_ofFn_getElem Esum w p b (by rw [hw_eq, ht_eq]; exact ht₁)
            rw [show (encodeWord Esum (List.ofFn w))[t]'(by rw [hw_eq]; exact ht₁) =
              Esum.encode (w p) b by simpa only [ht_eq] using hget, List.getElem_ofFn]
            by_cases hp0 : p.val = 0
            · simp only [w, hp0, ↓reduceDIte]
              have hbt : b.val = t := by simpa [hp0] using ht_eq
              have := congrFun h0 b
              simpa [hbt] using this
            · simp only [w, hp0, ↓reduceDIte]
              have := congrFun (hu ⟨p.val - 1, by omega⟩) b
              simpa [show p.val - 1 + 1 = p.val by omega, ht_eq] using this
          · rintro ⟨w, ⟨u, rfl⟩, henc⟩ pos
            have hlen : u.length + 1 = r := by
              have := congrArg List.length henc
              rw [encodeWord_length] at this
              simp only [List.length_cons, List.length_map, List.length_ofFn, ← hmul] at this
              exact Nat.eq_of_mul_eq_mul_right Esum.pos this
            let wf : Fin r → ι ⊕ α := fun k =>
              if hk : k.val = 0 then Sum.inl i else Sum.inr (u[k.val - 1]'(by omega))
            have hwf : List.ofFn wf = Sum.inl i :: u.map Sum.inr := by
              refine List.ext_getElem (by simp; omega) fun q hq₁ hq₂ => ?_
              rw [List.getElem_ofFn]
              cases q with
              | zero => simp [wf]
              | succ q => simp [wf]
            rw [← hwf] at henc
            have hblock : Esum.encode (wf pos) =
                fun t : Fin Esum.width => x ⟨pos.val * Esum.width + t.val, by
                  have : pos.val * Esum.width + t.val < r * Esum.width := by
                    calc pos.val * Esum.width + t.val < pos.val * Esum.width + Esum.width :=
                          Nat.add_lt_add_left t.isLt _
                      _ = (pos.val + 1) * Esum.width := by ring
                      _ ≤ r * Esum.width := Nat.mul_le_mul_right _ pos.isLt
                  omega⟩ := by
              funext t
              have hlt : pos.val * Esum.width + t.val < n := by
                have : pos.val * Esum.width + t.val < r * Esum.width := by
                  calc pos.val * Esum.width + t.val < pos.val * Esum.width + Esum.width :=
                        Nat.add_lt_add_left t.isLt _
                    _ = (pos.val + 1) * Esum.width := by ring
                    _ ≤ r * Esum.width := Nat.mul_le_mul_right _ pos.isLt
                omega
              have h1 := congrArg (fun l : List Bool => l[pos.val * Esum.width + t.val]?) henc
              rw [List.getElem?_eq_getElem (by simp [hmul, hlt]),
                List.getElem?_eq_getElem (by simp [hlt]), List.getElem_ofFn,
                encodeWord_ofFn_getElem Esum wf pos t (by simp [hmul, hlt])] at h1
              exact Option.some.inj h1
            by_cases hp0 : pos.val = 0
            · simp only [hp0, ↓reduceIte, decide_eq_true_eq]
              simpa [wf, hp0] using hblock
            · simp only [hp0, ↓reduceIte, decide_eq_true_eq]
              exact ⟨u[pos.val - 1]'(by omega), by simpa [wf, hp0] using hblock⟩
        · refine (Formula.depth_toCircuit_le _).trans ?_
          rw [Formula.depth]
          exact Nat.add_le_add_right (Finset.sup_le fun _ _ => depth_unboundedDNF_le _ _) 1
        · rw [Formula.size_toCircuit, Formula.size]
          have hr_le : r ≤ n := by rw [hr]; exact Nat.le_mul_of_pos_left r Esum.pos
          have hsum : ∑ pos : Fin r, (check pos).size ≤ r * K := by
            calc ∑ pos : Fin r, (check pos).size ≤ ∑ _pos : Fin r, K :=
                  Finset.sum_le_sum fun pos _ => size_unboundedDNF_le _ _
              _ = r * K := by simp
          have hmul_le : r * K ≤ n * K := Nat.mul_le_mul_right K hr_le
          exact (Nat.add_le_add_right (hsum.trans hmul_le) 1).trans
            (Nat.add_le_add_left (by decide) _)
      · refine ⟨Unbounded.constCircuit (Signature.Hom.id _) false, fun x => ?_,
          (Unbounded.depth_constCircuit_le false).trans (by decide),
          by rw [Unbounded.size_constCircuit]; dsimp only; omega⟩
        funext o; rw [Subsingleton.elim o 0, single_apply, Unbounded.eval_constCircuit]
        symm; rw [Bool.eq_false_iff]; intro hmem
        rw [Language.slice_eq_true_iff, mem_encodeLang_iff] at hmem
        obtain ⟨w, ⟨u, rfl⟩, henc⟩ := hmem
        have hlen : (u.length + 1) * Esum.width = n := by
          have := congrArg List.length henc
          rw [encodeWord_length] at this
          simpa only [List.length_cons, List.length_map, List.length_ofFn] using this
        have hdvd : Esum.width ∣ n := ⟨u.length + 1, by rw [← hlen, Nat.mul_comm]⟩
        have hdiv_eq : n / Esum.width = u.length + 1 := by
          rw [← hlen, Nat.mul_div_cancel _ Esum.pos]
        exact hdiv ⟨hdvd, by omega⟩
    by_cases hα : Nonempty α
    · obtain ⟨a₀⟩ := hα
      let proj : ι ⊕ α → α | .inr a => a | .inl _ => a₀
      let lifted : Language (ι ⊕ α) :=
        { w | ∃ _ : 1 ≤ w.length, (w.tail.map proj) ∈ L i }
      have heq_inter : encodeLang Esum (Li i) =
          encodeLang Esum validTag ⊓ encodeLang Esum lifted := by
        ext x
        simp only [Language.mem_inf, Li, validTag, lifted]
        constructor
        · rintro ⟨w, ⟨u, hu, rfl⟩, rfl⟩
          refine ⟨⟨_, ⟨u, rfl⟩, rfl⟩, ⟨_, ⟨by simp, ?_⟩, rfl⟩⟩
          simpa [List.map_map, Function.comp_def, proj] using hu
        · rintro ⟨⟨w₁, ⟨u, rfl⟩, h1⟩, ⟨w₂, ⟨_, hu2⟩, h2⟩⟩
          have hw : w₂ = Sum.inl i :: u.map Sum.inr := encodeWord_injective Esum (h2.trans h1.symm)
          rw [hw] at hu2
          have hu : u ∈ L i := by simpa [List.map_map, Function.comp_def, proj] using hu2
          exact ⟨Sum.inl i :: u.map Sum.inr, ⟨u, hu, rfl⟩, h1⟩
      have hlifted : CDReduces Esum Eα lifted (L i) := by
        refine CDReduces.of_localMap_guarded Esum Eα (fun r => 1 ≤ r) (fun r => r - 1)
          (by fun_prop) (fun r hr w hw => hr (by simpa using hw.1)) fun r hr => ?_
        refine ⟨fun j => .inl (⟨j.val + 1, by omega⟩, proj), fun w => ?_⟩
        change (∃ _ : 1 ≤ (List.ofFn w).length, (List.ofFn w).tail.map proj ∈ L i) ↔
          (List.ofFn fun j : Fin (r - 1) => proj (w ⟨j.val + 1, by omega⟩)) ∈ L i
        have hlen1 : 1 ≤ (List.ofFn w).length := by simpa using hr
        have htail : (List.ofFn w).tail.map proj =
            List.ofFn (fun j : Fin (r - 1) => proj (w ⟨j.val + 1, by omega⟩)) := by
          refine List.ext_getElem (by simp) fun t ht₁ ht₂ => ?_
          simp [List.getElem_tail]
        rw [htail]
        exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hlen1, h⟩⟩
      rw [heq_inter]
      exact (CDReducesBool.of_mem_AC0 htag_AC0).inf (hlifted.trans (h i))
    · have hAC0 : encodeLang Esum (Li i) ∈ AC0 := by
        by_cases hempty : [] ∈ L i
        · refine ConstDepth.mem_iff.2 ⟨3, fun _ => 2 ^ Esum.width * (Esum.width + 1) + 1,
            by fun_prop, fun n => ?_⟩
          by_cases hn : n = Esum.width
          · subst hn
            refine ⟨(unboundedDNF (fun v => decide (v = Esum.encode (Sum.inl i))) id).toCircuit,
              fun x => ?_, (Formula.depth_toCircuit_le _).trans (depth_unboundedDNF_le _ _),
              by rw [Formula.size_toCircuit]; exact size_unboundedDNF_le _ _⟩
            funext o; rw [Subsingleton.elim o 0, single_apply, Bool.eq_iff_iff,
              Formula.eval_toCircuit, eval_unboundedDNF, decide_eq_true_eq,
              Language.slice_eq_true_iff, mem_encodeLang_iff]
            constructor
            · intro hx
              have hx' : x = Esum.encode (Sum.inl i) := by simpa [id_eq] using hx
              refine ⟨[Sum.inl i], ⟨[], hempty, rfl⟩, ?_⟩
              simp [encodeWord_cons, hx']
            · rintro ⟨w, ⟨u, _, rfl⟩, henc⟩
              cases u with
              | nil =>
                simp only [List.map_nil, encodeWord_cons, encodeWord_nil, List.append_nil] at henc
                exact (List.ofFn_injective henc).symm
              | cons a _ => exact absurd ⟨a⟩ hα
          · refine ⟨Unbounded.constCircuit (Signature.Hom.id _) false, fun x => ?_,
              (Unbounded.depth_constCircuit_le false).trans (by decide),
              by rw [Unbounded.size_constCircuit]; exact Nat.le_add_left 1 _⟩
            funext o; rw [Subsingleton.elim o 0, single_apply, Unbounded.eval_constCircuit]
            symm; rw [Bool.eq_false_iff]; intro hm
            rw [Language.slice_eq_true_iff, mem_encodeLang_iff] at hm
            obtain ⟨w, ⟨u, _, rfl⟩, henc⟩ := hm
            cases u with
            | nil =>
              have := congrArg List.length henc
              simp at this; exact hn this.symm
            | cons a _ => exact absurd ⟨a⟩ hα
        · have heq0 : encodeLang Esum (Li i) = ⊥ := by
            ext x
            rw [mem_encodeLang_iff]
            change (∃ w ∈ Li i, encodeWord Esum w = x) ↔ False
            simp only [iff_false, not_exists, not_and]
            rintro w ⟨u, hu, rfl⟩ _
            cases u with
            | nil => exact hempty hu
            | cons a _ => exact absurd ⟨a⟩ hα
          rw [heq0]; exact ConstDepth.bot_mem (Signature.Hom.id _)
      exact CDReducesBool.of_mem_AC0 hAC0
  rw [cdReduces_iff]
  rw [hunion]
  have hfin_sup : ∀ (s : Finset ι),
      CDReducesBool (⨆ i ∈ s, encodeLang Esum (Li i)) (encodeLang Eβ B) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simpa using (CDReducesBool.of_mem_AC0 (B := encodeLang Eβ B)
        (ConstDepth.bot_mem (Signature.Hom.id _)))
    | @insert a s ha ih =>
      rw [Finset.iSup_insert]
      exact (hcomp a).sup ih
  simpa using hfin_sup Finset.univ

/-! ### Benchmark languages: $\mathsf{MOD}_m \notin \mathsf{AC}^0$ and
$\mathsf{EQ}$ $\mathsf{TC}^0$-completeness -/

/-- Helper: `BitString.weight x` equals `(List.ofFn x).count true`. -/
theorem weight_eq_count_ofFn {n : ℕ} (x : BitString n) :
    BitString.weight x = (List.ofFn x).count true := by
  rw [BitString.weight, List.count_eq_length_filter]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.card_filter_univ_succ, List.ofFn_succ, List.filter_cons]
    cases x 0 <;> simp [ih, Nat.add_comm]

/-- For every $m \ge 2$, $\mathsf{MOD}_m \in \mathsf{ACC}^0$. -/
theorem modLang_mem_ACC0 {m : ℕ} (_hm : 2 ≤ m) : modLang m ∈ ACC0 := by
  have heq : modLang m = (Language.ofSlices (modGate m))ᶜ := by
    ext w
    change w ∈ modLang m ↔ ¬ (w ∈ Language.ofSlices (modGate m))
    rw [Language.mem_ofSlices, mem_modLang]
    have hcnt : BitString.weight (fun i : Fin w.length => w[i]) = w.count true := by
      rw [weight_eq_count_ofFn]
      congr 1
      exact List.ofFn_getElem
    change m ∣ w.count true ↔ ¬ (decide (BitString.weight (fun i : Fin w.length => w[i]) % m ≠ 0) =
      true)
    rw [hcnt, decide_eq_true_eq, not_not, Nat.dvd_iff_mod_eq_zero]
  rw [heq]
  exact ACC0.compl (modGate_mem_ACC0 m)

/-- For every $m \ge 2$, $\mathsf{MOD}_m \notin \mathsf{AC}^0$ (via Razborov–Smolensky in
`CslibFrontier`). -/
theorem modLang_not_inAC0 {m : ℕ} (hm : 2 ≤ m) : modLang m ∉ AC0 := by
  intro hAC0
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have : Fact p.Prime := ⟨hp⟩
  have hdvd : p ∣ m := Nat.minFac_dvd m
  obtain ⟨k, hk⟩ := hdvd
  have hkpos : 0 < k := by
    by_contra h0; simp only [not_lt, Nat.le_zero] at h0; rw [h0, mul_zero] at hk; omega
  have hred : CDReducesBool (Language.ofSlices (modGate p))ᶜ (modLang m) := by
    refine CDReducesBool.of_substitution (m := fun n => k * n) (by fun_prop) fun n => ?_
    refine ⟨fun j => .inl ⟨j.val / k, Nat.div_lt_of_lt_mul j.isLt⟩, fun x => ?_⟩
    rw [Bool.eq_iff_iff, Language.slice_eq_true_iff, Language.slice_eq_true_iff,
      Smolensky.mem_compl_ofSlices_modGate_iff, mem_modLang]
    simp only [Sum.elim_inl]
    have hlen_flat : ∀ l : List Bool,
        (l.flatMap (fun b => List.replicate k b)).length = k * l.length := by
      intro l; induction l with
      | nil => simp
      | cons b l ih => simp [List.flatMap_cons, ih, Nat.mul_succ, Nat.add_comm]
    have hcnt :
        (List.ofFn (fun j : Fin (k * n) => x ⟨j.val / k, Nat.div_lt_of_lt_mul j.isLt⟩)).count
          true = k * (List.ofFn x).count true := by
      have h1 : ∀ l : List Bool, (l.flatMap (fun b => List.replicate k b)).count true =
          k * l.count true := by
        intro l; induction l with
        | nil => simp
        | cons b l ih =>
          rw [List.flatMap_cons, List.count_append, List.count_replicate, ih, List.count_cons]
          cases b <;> simp [Nat.mul_add, Nat.add_comm]
      have heq : List.ofFn (fun j : Fin (k * n) => x ⟨j.val / k, Nat.div_lt_of_lt_mul j.isLt⟩) =
          (List.ofFn x).flatMap (fun b => List.replicate k b) := by
        have hlen : ((List.ofFn x).flatMap (fun b => List.replicate k b)).length = k * n := by
          simpa using hlen_flat (List.ofFn x)
        refine List.ext_getElem (by simp [hlen]) fun t ht₁ ht₂ => ?_
        rw [List.getElem_ofFn]
        simp only [List.length_ofFn] at ht₁
        have hget : ∀ (l : List Bool) (t : ℕ)
            (ht : t < (l.flatMap (fun b => List.replicate k b)).length),
            (l.flatMap (fun b => List.replicate k b))[t] = l[t / k]'(by
              rw [hlen_flat l] at ht; exact Nat.div_lt_of_lt_mul ht) := by
          intro l
          induction l with
          | nil => intro t ht; simp at ht
          | cons b l ih =>
            intro t ht
            simp only [List.flatMap_cons]
            by_cases htk : t < k
            · rw [List.getElem_append_left (by simp [htk]), List.getElem_replicate]
              simp only [Nat.div_eq_of_lt htk, List.getElem_cons_zero]
            · rw [List.getElem_append_right (by simp; omega)]
              have hdiv : t / k = (t - k) / k + 1 := by
                have := Nat.div_eq_sub_div hkpos (show k ≤ t by omega); omega
              have hlen' : t - k < (l.flatMap (fun b => List.replicate k b)).length := by
                simp only [List.flatMap_cons, List.length_append, List.length_replicate] at ht
                omega
              simpa [hdiv, List.length_replicate] using ih (t - k) hlen'
        rw [hget (List.ofFn x) t ht₂, List.getElem_ofFn]
      rw [heq, h1]
    rw [hcnt, hk, Nat.mul_comm p k, mul_dvd_mul_iff_left (by omega), Nat.dvd_iff_mod_eq_zero]
  by_cases hp2 : p = 2
  · have : Fact (Nat.Prime 3) := ⟨by decide⟩
    have h3 : (Language.ofSlices (modGate p))ᶜ ∈ AC0Mod 3 :=
      AC_subset_ACMod 3 0 (AC_zero.symm ▸ hred.mem_AC0 hAC0)
    exact Smolensky.compl_modGate_notMem_AC0Mod (p := p) (q := 3) (by omega) h3
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have h2 : (Language.ofSlices (modGate p))ᶜ ∈ AC0Mod 2 :=
      AC_subset_ACMod 2 0 (AC_zero.symm ▸ hred.mem_AC0 hAC0)
    exact Smolensky.compl_modGate_notMem_AC0Mod (p := p) (q := 2) hp2 h2

/-- Helper: `count false + count true = length` for any Boolean list. -/
theorem count_false_add_count_true (w : List Bool) :
    w.count false + w.count true = w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp <;> omega

private theorem oracleArityAtMost_padCircuit (n a r : ℕ) :
    OracleArityAtMost (padCircuit toUnboundedOracle n a) r := by
  unfold padCircuit
  refine oracleArityAtMost_append (oracleArityAtMost_of_cost_eq_zero rfl) ?_
  refine oracleArityAtMost_comp (oracleArityAtMost_of_cost_eq_zero rfl) ?_
  exact oracleArityAtMost_append (oracleArityAtMost_mapOp _ _) (oracleArityAtMost_mapOp _ _)

private theorem oracleFree_padCircuit (n a : ℕ) :
    OracleFree (padCircuit toUnboundedOracle n a) := by
  unfold padCircuit
  refine oracleFree_append (oracleFree_wiring _) ?_
  refine oracleFree_comp (oracleFree_wiring _) ?_
  exact oracleFree_append (oracleFree_mapOp _) (oracleFree_mapOp _)

/-- `eqLang` lies in `TC0Poly` (constant-depth reducible to `majority`), hence in `TC0`. -/
theorem eqLang_mem_TC0Poly : eqLang ∈ TC0Poly := by
  refine ⟨4, fun _ => 2 * (2 + 1) + 2, fun n => n + (n + 2), by fun_prop, by fun_prop, fun n => ?_⟩
  by_cases heven : 2 ∣ n
  · obtain ⟨k, rfl⟩ := heven
    let M : Circuit unboundedOracleSignature (2 * k + (2 * k + 2)) 1 :=
      Circuit.oneGate (σ := unboundedOracleSignature) (.query (2 * k + (2 * k + 2))) id
    let C : Circuit unboundedOracleSignature (2 * k) 1 :=
      exactlyCircuitOfMajority toUnboundedOracle M k
    refine ⟨C, fun x => ?_, ?_, ?_, ?_, ?_⟩
    · funext o; rw [Subsingleton.elim o 0, single_apply]
      have hM : M.Computes (unboundedOracleInterp (Language.ofSlices majority))
          (single (majority (2 * k + (2 * k + 2)))) := by
        intro y; funext j; rw [Subsingleton.elim j 0]; simp [M]
      rw [eval_exactlyCircuitOfMajority (hM := hM) (by omega), Bool.eq_iff_iff,
        decide_eq_true_eq, Language.slice_eq_true_iff, mem_eqLang, weight_eq_count_ofFn]
      have hsum := count_false_add_count_true (List.ofFn x)
      rw [List.length_ofFn] at hsum
      omega
    · exact (depth_exactlyCircuitOfMajority_le (φ := toUnboundedOracle) (M := M) k).trans
        (by simp [M])
    · rw [size_exactlyCircuitOfMajority]; simp [M]
    · unfold C exactlyCircuitOfMajority thresholdCircuitOfMajority
      refine oracleArityAtMost_comp (oracleArityAtMost_mapOp _ _)
        (oracleArityAtMost_append ?_ ?_)
      · exact oracleArityAtMost_comp (oracleArityAtMost_oneGate_query _ _ le_rfl)
          (oracleArityAtMost_padCircuit _ _ _)
      · exact oracleArityAtMost_comp (oracleArityAtMost_mapOp _ _)
          (oracleArityAtMost_comp (oracleArityAtMost_oneGate_query _ _ le_rfl)
            (oracleArityAtMost_padCircuit _ _ _))
    · unfold C exactlyCircuitOfMajority thresholdCircuitOfMajority
      refine noOracleToOraclePath_binCircuit (.and 2) rfl ?_
        (noOracleToOraclePath_notCircuit _ ?_)
      · exact noOracleToOraclePath_comp_left (noOracleToOraclePath_oneGate_query _ _)
          (oracleFree_padCircuit _ _)
      · exact noOracleToOraclePath_comp_left (noOracleToOraclePath_oneGate_query _ _)
          (oracleFree_padCircuit _ _)
  · refine ⟨Unbounded.constCircuit toUnboundedOracle false, fun x => ?_,
      (Unbounded.depth_constCircuit_le false).trans (by decide),
      by rw [Unbounded.size_constCircuit]; dsimp only; omega, oracleArityAtMost_mapOp _ _,
      noOracleToOraclePath_mapOp _⟩
    funext o; rw [Subsingleton.elim o 0, single_apply, Unbounded.eval_constCircuit]
    symm; rw [Bool.eq_false_iff]; intro hm
    rw [Language.slice_eq_true_iff, mem_eqLang] at hm
    have hsum := count_false_add_count_true (List.ofFn x)
    rw [List.length_ofFn] at hsum
    exact heven ⟨(List.ofFn x).count true, by omega⟩

/-- $\mathsf{EQ} \in \mathsf{TC}^0$. -/
theorem eqLang_mem_TC0 : eqLang ∈ TC0 :=
  TC0Poly_subset_TC0 eqLang_mem_TC0Poly

private def exactWeightPad (n r : ℕ) : Fin (n + n) → Circuit Unbounded.signature n 1 := fun j =>
  if h : j.val < n then
    Circuit.wiring Unbounded.signature (fun _ => ⟨j.val, h⟩)
  else
    Unbounded.constCircuit (Signature.Hom.id _) (decide (j.val - n < n - r))

/-- Padding circuit helper: for `r ≤ n`, tests `BitString.weight x = r` using one `eqLang` oracle
query of arity `2 * n` (`x ++ 1^{n-r} ++ 0^r`). -/
private def exactWeightViaEQ (n r : ℕ) : Circuit unboundedOracleSignature n 1 :=
  (Circuit.oneGate (σ := unboundedOracleSignature) (.query (n + n)) id).comp
    ((Circuit.pi (exactWeightPad n r)).mapOp toUnboundedOracle)

private theorem eval_exactWeightViaEQ {n r : ℕ} (hr : r ≤ n) (x : BitString n) :
    (exactWeightViaEQ n r).eval (unboundedOracleInterp eqLang) x 0 =
      decide (BitString.weight x = r) := by
  unfold exactWeightViaEQ
  rw [Circuit.eval_comp, Circuit.eval_oneGate, unboundedOracleInterp_query,
    Circuit.eval_mapOp (I := Unbounded.interpretation), Bool.eq_iff_iff,
    Language.slice_eq_true_iff, mem_eqLang, decide_eq_true_eq]
  simp only [id_eq]
  let y : BitString (n + n) := (Circuit.pi (exactWeightPad n r)).eval Unbounded.interpretation x
  have hy_eq : List.ofFn y =
      List.ofFn x ++ List.replicate (n - r) true ++ List.replicate r false := by
    refine List.ext_getElem (by simp; omega) fun t ht₁ ht₂ => ?_
    rw [List.getElem_ofFn]
    simp only [y, Circuit.eval_pi, exactWeightPad]
    by_cases h1 : t < n
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp [h1]),
        List.getElem_ofFn]
      simp [h1]
    · by_cases h2 : t - n < n - r
      · rw [List.getElem_append_left (by simp; omega),
          List.getElem_append_right (by simp; omega), List.getElem_replicate]
        simp [h1, h2]
      · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
        simp [h1, h2]
  change (List.ofFn y).count false = (List.ofFn y).count true ↔ BitString.weight x = r
  rw [hy_eq, List.count_append, List.count_append, List.count_append, List.count_append,
    List.count_replicate, List.count_replicate, List.count_replicate, List.count_replicate,
    weight_eq_count_ofFn]
  have hsum := count_false_add_count_true (List.ofFn x)
  rw [List.length_ofFn] at hsum
  have hft : (false == true) = false := rfl
  have htf : (true == false) = false := rfl
  simp only [BEq.rfl, hft, htf, ↓reduceIte, Bool.false_eq_true]
  omega

private theorem depth_exactWeightViaEQ_le (n r : ℕ) : (exactWeightViaEQ n r).depth ≤ 2 := by
  unfold exactWeightViaEQ
  refine (Circuit.depth_comp_le _ _).trans ?_
  rw [Circuit.depth_oneGate, Circuit.depth_mapOp]
  have hpi : (Circuit.pi (exactWeightPad n r)).depth ≤ 1 :=
    Circuit.depth_pi_le (exactWeightPad n r) fun j => by
      dsimp only [exactWeightPad]
      split_ifs
      · exact (Circuit.depth_wiring (σ := Unbounded.signature) _).le.trans (Nat.zero_le 1)
      · exact Unbounded.depth_constCircuit_le _
  omega

private theorem size_exactWeightViaEQ_le (n r : ℕ) :
    (exactWeightViaEQ n r).size ≤ 2 * n + 1 := by
  unfold exactWeightViaEQ
  rw [Circuit.size_comp, Circuit.size_oneGate, Circuit.size_mapOp, Circuit.size_pi]
  have hsum : ∑ j : Fin (n + n), (exactWeightPad n r j).size ≤ 2 * n := by
    calc ∑ j : Fin (n + n), (exactWeightPad n r j).size ≤ ∑ _j : Fin (n + n), 1 :=
          Finset.sum_le_sum fun j _ => by
            dsimp only [exactWeightPad]
            split_ifs
            · exact Nat.zero_le 1
            · rw [Unbounded.size_constCircuit]
      _ = 2 * n := by simp; omega
  exact Nat.add_le_add_right hsum 1

private theorem oracleArityAtMost_exactWeightViaEQ (n r : ℕ) :
    OracleArityAtMost (exactWeightViaEQ n r) (2 * n) := by
  unfold exactWeightViaEQ
  exact oracleArityAtMost_comp (oracleArityAtMost_oneGate_query (n + n) id (by omega))
    (oracleArityAtMost_mapOp _ _)

/-- Any symmetric Boolean language `L` reduces to `eqLang` in constant depth (`≤_cd`). -/
theorem CDReducesBool.symmetric_to_eqLang {A : Language Bool}
    (hsym : ∀ n, ∃ P : ℕ → Prop, ∀ x : BitString n, A.slice n x = true ↔ P (BitString.weight x)) :
    CDReducesBool A eqLang := by
  classical
  refine ⟨3, fun n => (n + 1) * (2 * n + 1) + 1, fun n => 2 * n, by fun_prop, by fun_prop,
    fun n => ?_⟩
  obtain ⟨P, hP⟩ := hsym n
  let branch : Fin (n + 1) → Circuit unboundedOracleSignature n 1 := fun r =>
    if P r.val then exactWeightViaEQ n r.val
    else Unbounded.constCircuit toUnboundedOracle false
  let C : Circuit unboundedOracleSignature n 1 :=
    ((Circuit.oneGate (σ := Unbounded.signature) (.or (n + 1)) id).mapOp toUnboundedOracle).comp
      (Circuit.pi branch)
  refine ⟨C, fun x => ?_, ?_, ?_, ?_, ?_⟩
  · funext o; rw [Subsingleton.elim o 0, single_apply, Bool.eq_iff_iff, hP x]
    simp only [C, Circuit.eval_comp, Circuit.eval_mapOp (I := Unbounded.interpretation),
      Circuit.eval_oneGate, Unbounded.interpretation_or, decide_eq_true_iff, Circuit.eval_pi,
      id_eq]
    constructor
    · rintro ⟨r, hr⟩
      dsimp only [branch] at hr
      split_ifs at hr with hPr
      · rw [eval_exactWeightViaEQ (Nat.lt_succ_iff.mp r.isLt), decide_eq_true_eq] at hr
        rwa [hr]
      · simp at hr
    · intro hPx
      have hw_le : BitString.weight x ≤ n := by simpa using BitString.weight_le x
      refine ⟨⟨BitString.weight x, Nat.lt_succ_of_le hw_le⟩, ?_⟩
      dsimp only [branch]
      simp only [hPx, ↓reduceIte, eval_exactWeightViaEQ hw_le, decide_true]
  · refine (Circuit.depth_comp_le _ _).trans ?_
    rw [Circuit.depth_mapOp, Circuit.depth_oneGate]
    have hpi : (Circuit.pi branch).depth ≤ 2 := Circuit.depth_pi_le branch fun r => by
      dsimp only [branch]; split_ifs
      · exact depth_exactWeightViaEQ_le n r.val
      · exact (Unbounded.depth_constCircuit_le false).trans (by decide)
    omega
  · rw [Circuit.size_comp, Circuit.size_mapOp, Circuit.size_oneGate, Circuit.size_pi]
    have hsum : ∑ r : Fin (n + 1), (branch r).size ≤ (n + 1) * (2 * n + 1) := by
      calc ∑ r : Fin (n + 1), (branch r).size ≤ ∑ _r : Fin (n + 1), (2 * n + 1) :=
            Finset.sum_le_sum fun r _ => by
              dsimp only [branch]; split_ifs
              · exact size_exactWeightViaEQ_le n r.val
              · rw [Unbounded.size_constCircuit]; omega
        _ = (n + 1) * (2 * n + 1) := by simp
    exact Nat.add_le_add_right hsum 1
  · exact oracleArityAtMost_comp (oracleArityAtMost_mapOp _ _)
      (oracleArityAtMost_pi fun r => by
        dsimp only [branch]; split_ifs
        · exact oracleArityAtMost_exactWeightViaEQ n r.val
        · exact oracleArityAtMost_mapOp _ _)
  · refine noOracleToOraclePath_comp_right (oracleFree_mapOp _)
      (noOracleToOraclePath_pi fun r => ?_)
    dsimp only [branch]; split_ifs
    · exact noOracleToOraclePath_comp_left (noOracleToOraclePath_oneGate_query _ _)
        (oracleFree_mapOp _)
    · exact noOracleToOraclePath_mapOp _

/-- $\mathsf{MAJ} \le_{\mathrm{cd}} \mathsf{EQ}$. -/
theorem majority_cdReduces_eqLang :
    CDReducesBool (Language.ofSlices majority) eqLang :=
  CDReducesBool.symmetric_to_eqLang fun n => ⟨fun w => (n + 1) / 2 ≤ w, fun x => by
    rw [Language.slice_ofSlices, majority, threshold_eq_true_iff]⟩

/-- $\mathsf{EQ}$ is complete for `TC0Poly` under constant-depth reductions $\le_{\mathrm{cd}}$. -/
theorem eqLang_TC0Poly_complete :
    eqLang ∈ TC0Poly ∧ ∀ L ∈ TC0Poly, CDReducesBool L eqLang :=
  ⟨eqLang_mem_TC0Poly, fun _ hL => hL.trans majority_cdReduces_eqLang⟩

/-- For every $m \ge 2$, $\mathsf{MOD}_m \le_{\mathrm{cd}} \mathsf{EQ}$. -/
theorem modLang_cdReduces_eqLang (m : ℕ) : CDReducesBool (modLang m) eqLang :=
  CDReducesBool.symmetric_to_eqLang fun n => ⟨fun w => m ∣ w, fun x => by
    rw [Language.slice_eq_true_iff, mem_modLang, weight_eq_count_ofFn]⟩

end Papers.arxiv_2302_13116
