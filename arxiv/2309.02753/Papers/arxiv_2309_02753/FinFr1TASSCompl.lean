module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Szilárd Zsolt Fazekas, Shinnosuke Seki,
   "Freezing 1-Tag Systems with States", arXiv:2309.02753, https://arxiv.org/abs/2309.02753,
   DOI: https://doi.org/10.4204/EPTCS.386.8. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_02753.FinFr1TASS
import Mathlib.Computability.Primrec.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Ring

/-!
# Computable Complement and State-Renaming Isomorphism for `FinFr1TASS`

This module complements `FinFr1TASS.lean` with:

* `finCompl`: a primitive-recursive complement construction mirroring `Fr1TASS.complOfTotal`
  (`Closure.lean`), proved faithful via bisimulation (`finCompl_lang`, `finCompl_lang_eq_top_iff`).
* `FinFr1TASS.StateIso`: state-renaming isomorphism of finite freezing 1-tag systems with states.
* `primrecRel_stateIso`: primitive-recursive decision procedure for `FinFr1TASS.StateIso` via
  bounded base-`n` function enumeration (`main.tex:647-651`).

## Main definitions

* `finCompl`: computable complement of a `FinFr1TASS`.
* `FinFr1TASS.StateIso`: state-renaming isomorphism relation on `FinFr1TASS`.

## Main results

* `primrec_finCompl`, `finCompl_wf`, `finCompl_lang_eq_top_iff`: computability, well-formedness,
  and exact complement semantics of `finCompl`.
* `primrecRel_stateIso`, `FinFr1TASS.StateIso.sameLang`: state-renaming isomorphism is primitive
  recursive and preserves accepted languages.

## References

* S. Z. Fazekas, S. Seki, *Freezing 1-Tag Systems with States*, AFL 2023 / EPTCS 386 (2023),
  arXiv:2309.02753, DOI:10.4204/EPTCS.386.8.
-/

public section

namespace Papers.arxiv_2309_02753

/-! ### Computable complement `finCompl` -/

/-- State encoding helper `encSim N q k ch = 2 + (q * (N + 1) + k) * 2 + (if ch then 1 else 0)`. -/
private def encSim (N q k : ℕ) (ch : Bool) : ℕ :=
  2 + (q * (N + 1) + k) * 2 + if ch then 1 else 0

private theorem encSim_lt {N q k : ℕ} (hq : q < N) (hk : k < N + 1) (ch : Bool) :
    encSim N q k ch < 2 + N * (N + 1) * 2 := by
  have h1 : q * (N + 1) + k < N * (N + 1) := by
    calc q * (N + 1) + k < q * (N + 1) + (N + 1) := Nat.add_lt_add_left hk _
      _ = (q + 1) * (N + 1) := by ring
      _ ≤ N * (N + 1) := Nat.mul_le_mul_right _ hq
  cases ch <;> simp only [encSim, ↓reduceIte, Bool.false_eq_true] <;> omega

/-- Equivalence `Bool × Fin T ≃ Fin (2 * T)` preserving lexicographic order (`false < true`). -/
private def boolProdFinEquiv (T : ℕ) : Bool × Fin T ≃ Fin (2 * T) where
  toFun p := ⟨(if p.1 then T else 0) + p.2.val, by cases p.1 <;> simp <;> omega⟩
  invFun i :=
    if h : i.val < T then (false, ⟨i.val, h⟩) else (true, ⟨i.val - T, by have := i.2; omega⟩)
  left_inv p := by
    rcases p with ⟨b, x⟩
    cases b with
    | false => simp [x.2]
    | true =>
      have h : ¬ (T + x.val < T) := by omega
      simp [h]
  right_inv i := by
    by_cases h : i.val < T
    · simp [h]
    · simp only [h, ↓reduceDIte]
      apply Fin.ext; dsimp only; simp only [↓reduceIte]; have := i.2; omega

/-- Congruence equivalence `ComplState Q M ≃ ComplState Q N` along `M = N`. -/
private def complStateCongr {Q : Type*} {M N : ℕ} (h : M = N) :
    ComplState Q M ≃ ComplState Q N where
  toFun
    | .init => .init
    | .acc => .acc
    | .sim q k ch => .sim q (k.cast (congrArg (· + 1) h)) ch
  invFun
    | .init => .init
    | .acc => .acc
    | .sim q k ch => .sim q (k.cast (congrArg (· + 1) h.symm)) ch
  left_inv s := by cases s <;> rfl
  right_inv s := by cases s <;> rfl

/-- Equivalence `ComplState (Fin N) N ≃ Fin (2 + N * (N + 1) * 2)`. -/
private def complStateFinEquiv (N : ℕ) :
    ComplState (Fin N) N ≃ Fin (2 + N * (N + 1) * 2) where
  toFun
    | .init => ⟨0, by omega⟩
    | .acc => ⟨1, by omega⟩
    | .sim q k ch => ⟨encSim N q.val k.val ch, encSim_lt q.2 k.2 ch⟩
  invFun s :=
    if h0 : s.val = 0 then .init
    else if h1 : s.val = 1 then .acc
    else
      let idx := s.val - 2
      let qk := idx / 2
      have hqk : qk < N * (N + 1) := by have := s.2; omega
      .sim ⟨qk / (N + 1), Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hqk)⟩
        ⟨qk % (N + 1), Nat.mod_lt qk (Nat.zero_lt_succ N)⟩
        (decide (idx % 2 = 1))
  left_inv s := by
    cases s with
    | init => simp
    | acc => simp
    | sim q k ch =>
      have hne0 : encSim N q.val k.val ch ≠ 0 := by
        cases ch <;> simp only [encSim, ↓reduceIte, Bool.false_eq_true] <;> omega
      have hne1 : encSim N q.val k.val ch ≠ 1 := by
        cases ch <;> simp only [encSim, ↓reduceIte, Bool.false_eq_true] <;> omega
      have hsub : encSim N q.val k.val ch - 2 =
          (q.val * (N + 1) + k.val) * 2 + if ch then 1 else 0 := by
        cases ch <;> simp only [encSim, ↓reduceIte, Bool.false_eq_true] <;> omega
      have hdiv2 : (encSim N q.val k.val ch - 2) / 2 = q.val * (N + 1) + k.val := by
        rw [hsub]; cases ch <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
      have hmod2 : decide ((encSim N q.val k.val ch - 2) % 2 = 1) = ch := by
        rw [hsub]; cases ch <;> simp
      have hq : (q.val * (N + 1) + k.val) / (N + 1) = q.val := by
        rw [Nat.mul_comm q.val (N + 1), Nat.mul_add_div (Nat.zero_lt_succ N),
          Nat.div_eq_of_lt k.2, Nat.add_zero]
      have hk : (q.val * (N + 1) + k.val) % (N + 1) = k.val := by
        rw [Nat.mul_comm q.val (N + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt k.2]
      simp only [hne0, ↓reduceDIte, hne1, hdiv2, hq, hk, hmod2]
  right_inv s := by
    by_cases h0 : s.val = 0
    · simp only [h0, ↓reduceDIte]; exact Fin.ext h0.symm
    · by_cases h1 : s.val = 1
      · simp only [↓reduceDIte, h1]; exact Fin.ext h1.symm
      · simp only [h0, ↓reduceDIte, h1, encSim]
        apply Fin.ext
        dsimp only
        have hdm : ((s.val - 2) / 2 / (N + 1)) * (N + 1) + ((s.val - 2) / 2 % (N + 1)) =
            (s.val - 2) / 2 := by
          rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
        rw [hdm]
        by_cases hm : (s.val - 2) % 2 = 1
        · simp [hm]; omega
        · simp [hm]; omega

/-- Helper mapping a non-erasing transition cell through a pair function. -/
private def mapWriteCell (c : Option (ℕ × Option ℕ)) (f : ℕ → ℕ → ℕ × ℕ) :
    Option (ℕ × Option ℕ) :=
  c.bind fun p => p.2.map fun y =>
    let r := f p.1 y
    (r.1, some r.2)

private theorem primrec_mapWriteCell {α : Type*} [Primcodable α]
    {fc : α → Option (ℕ × Option ℕ)} {f : α → ℕ × ℕ → ℕ × ℕ}
    (hc : Primrec fc) (hf : Primrec₂ f) :
    Primrec (fun a => mapWriteCell (fc a) (fun q' y => f a (q', y))) := by
  unfold mapWriteCell
  refine Primrec.option_bind hc ?_
  refine Primrec.option_map (Primrec.snd.comp Primrec.snd) ?_
  have hr : Primrec (fun u : (α × ℕ × Option ℕ) × ℕ => f u.1.1 (u.1.2.1, u.2)) :=
    hf.comp (Primrec.fst.comp Primrec.fst)
      ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair Primrec.snd)
  exact (Primrec.fst.comp hr).pair (Primrec.option_some.comp (Primrec.snd.comp hr))

/-- Transition cell for `finComplOfTotal`. -/
private def complCell (B : FinFr1TASS) (s bx : ℕ) : Option (ℕ × Option ℕ) :=
  let N := B.numStates
  let T := B.numTape
  if s = 0 then
    if bx < T then none
    else if B.start ∈ B.accept then none
    else mapWriteCell (B.lookup B.start (bx - T)) fun q₁ y => (encSim N q₁ 0 true, y)
  else if s = 1 then none
  else
    let q := (s - 2) / 2 / (N + 1)
    let k := (s - 2) / 2 % (N + 1)
    let ch := decide ((s - 2) % 2 = 1)
    if q ∈ B.accept then none
    else if T ≤ bx then
      mapWriteCell (B.lookup q (bx - T)) fun q' y =>
        (encSim N q' k (ch || decide (y ≠ bx - T)), T + y)
    else if ch then
      mapWriteCell (B.lookup q bx) fun q' y => (encSim N q' 0 (decide (y ≠ bx)), y)
    else if k < N then
      mapWriteCell (B.lookup q bx) fun q' y => (encSim N q' (k + 1) (decide (y ≠ bx)), y)
    else some (1, some bx)

/-- Computable complement of a total non-erasing `FinFr1TASS`, mirroring `Fr1TASS.complOfTotal`. -/
def finComplOfTotal (B : FinFr1TASS) : FinFr1TASS where
  numAlpha := B.numAlpha
  numTape := 2 * B.numTape
  numStates := 2 + B.numStates * (B.numStates + 1) * 2
  embed := B.embed.map (B.numTape + ·)
  start := 0
  accept := [1]
  delta := mkTable (2 + B.numStates * (B.numStates + 1) * 2) (2 * B.numTape) (complCell B)
  acceptEmpty := !(B.acceptEmpty || decide (B.start ∈ B.accept))

/-- Computable complement of an arbitrary `FinFr1TASS`. -/
def finCompl (M : FinFr1TASS) : FinFr1TASS :=
  finComplOfTotal (finToTotalNonErasing M)

theorem finComplOfTotal_numAlpha (B : FinFr1TASS) :
    (finComplOfTotal B).numAlpha = B.numAlpha := by rfl

theorem finCompl_numAlpha (M : FinFr1TASS) : (finCompl M).numAlpha = M.numAlpha :=
  (finComplOfTotal_numAlpha _).trans (finToTotalNonErasing_numAlpha M)

private theorem primrec_encSim {α : Type*} [Primcodable α]
    {fN fq fk : α → ℕ} {fch : α → Bool}
    (hN : Primrec fN) (hq : Primrec fq) (hk : Primrec fk) (hch : Primrec fch) :
    Primrec (fun a => encSim (fN a) (fq a) (fk a) (fch a)) := by
  have hb : Primrec (fun a => if fch a then 1 else 0) :=
    Primrec.ite (Primrec.eq.comp hch (Primrec.const true)) (Primrec.const 1) (Primrec.const 0)
  have hqN := Primrec.nat_mul.comp hq (Primrec.nat_add.comp hN (Primrec.const 1))
  have h1 := Primrec.nat_mul.comp (Primrec.nat_add.comp hqN hk) (Primrec.const 2)
  exact (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.const 2) h1) hb).of_eq fun a => by
    cases fch a <;> rfl

private theorem primrec_complCell :
    Primrec (fun t : FinFr1TASS × ℕ × ℕ => complCell t.1 t.2.1 t.2.2) := by
  have hB : Primrec (fun t : FinFr1TASS × ℕ × ℕ => t.1) := Primrec.fst
  have hs : Primrec (fun t : FinFr1TASS × ℕ × ℕ => t.2.1) := Primrec.fst.comp Primrec.snd
  have hbx : Primrec (fun t : FinFr1TASS × ℕ × ℕ => t.2.2) := Primrec.snd.comp Primrec.snd
  have hNt : Primrec (fun t : FinFr1TASS × ℕ × ℕ => t.1.numStates) := primrec_numStates.comp hB
  have hTt : Primrec (fun t : FinFr1TASS × ℕ × ℕ => t.1.numTape) := primrec_numTape.comp hB
  have hidx : Primrec (fun t : FinFr1TASS × ℕ × ℕ => t.2.1 - 2) :=
    Primrec.nat_sub.comp hs (Primrec.const 2)
  have hch : Primrec (fun t : FinFr1TASS × ℕ × ℕ => decide ((t.2.1 - 2) % 2 = 1)) :=
    (Primrec.eq.comp (Primrec.nat_mod.comp hidx (Primrec.const 2)) (Primrec.const 1)).decide
  have hqk : Primrec (fun t : FinFr1TASS × ℕ × ℕ => (t.2.1 - 2) / 2) :=
    Primrec.nat_div.comp hidx (Primrec.const 2)
  have hN1 : Primrec (fun t : FinFr1TASS × ℕ × ℕ => t.1.numStates + 1) :=
    Primrec.nat_add.comp hNt (Primrec.const 1)
  have hq : Primrec (fun t : FinFr1TASS × ℕ × ℕ => (t.2.1 - 2) / 2 / (t.1.numStates + 1)) :=
    Primrec.nat_div.comp hqk hN1
  have hk : Primrec (fun t : FinFr1TASS × ℕ × ℕ => (t.2.1 - 2) / 2 % (t.1.numStates + 1)) :=
    Primrec.nat_mod.comp hqk hN1
  have hx_hi : Primrec (fun t : FinFr1TASS × ℕ × ℕ => t.2.2 - t.1.numTape) :=
    Primrec.nat_sub.comp hbx hTt
  have h0_fn : Primrec₂ (fun (t : FinFr1TASS × ℕ × ℕ) (p : ℕ × ℕ) =>
      (encSim t.1.numStates p.1 0 true, p.2)) :=
    (primrec_encSim (hNt.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)
      (Primrec.const 0) (Primrec.const true)).pair (Primrec.snd.comp Primrec.snd)
  have h0_body := primrec_mapWriteCell (primrec_lookup hB (primrec_start.comp hB) hx_hi) h0_fn
  have h0_branch := Primrec.ite (Primrec.nat_lt.comp hbx hTt) (Primrec.const none)
    (Primrec.ite (primrec_mem_list (primrec_start.comp hB) (primrec_accept.comp hB))
      (Primrec.const none) h0_body)
  have hhi_fn : Primrec₂ (fun (t : FinFr1TASS × ℕ × ℕ) (p : ℕ × ℕ) =>
      (encSim t.1.numStates p.1 ((t.2.1 - 2) / 2 % (t.1.numStates + 1))
        (decide ((t.2.1 - 2) % 2 = 1) || decide (p.2 ≠ t.2.2 - t.1.numTape)),
       t.1.numTape + p.2)) :=
    (primrec_encSim (hNt.comp Primrec.fst) (Primrec.fst.comp Primrec.snd) (hk.comp Primrec.fst)
      (Primrec.or.comp (hch.comp Primrec.fst)
        ((Primrec.eq.comp (Primrec.snd.comp Primrec.snd)
          (hx_hi.comp Primrec.fst)).not.decide))).pair
      (Primrec.nat_add.comp (hTt.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
  have hsim_hi := primrec_mapWriteCell (primrec_lookup hB hq hx_hi) hhi_fn
  have hlo1_fn : Primrec₂ (fun (t : FinFr1TASS × ℕ × ℕ) (p : ℕ × ℕ) =>
      (encSim t.1.numStates p.1 0 (decide (p.2 ≠ t.2.2)), p.2)) :=
    (primrec_encSim (hNt.comp Primrec.fst) (Primrec.fst.comp Primrec.snd) (Primrec.const 0)
      ((Primrec.eq.comp (Primrec.snd.comp Primrec.snd)
        (hbx.comp Primrec.fst)).not.decide)).pair (Primrec.snd.comp Primrec.snd)
  have hsim_lo_ch := primrec_mapWriteCell (primrec_lookup hB hq hbx) hlo1_fn
  have hlo2_fn : Primrec₂ (fun (t : FinFr1TASS × ℕ × ℕ) (p : ℕ × ℕ) =>
      (encSim t.1.numStates p.1 ((t.2.1 - 2) / 2 % (t.1.numStates + 1) + 1)
        (decide (p.2 ≠ t.2.2)), p.2)) :=
    (primrec_encSim (hNt.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)
      (Primrec.nat_add.comp (hk.comp Primrec.fst) (Primrec.const 1))
      ((Primrec.eq.comp (Primrec.snd.comp Primrec.snd)
        (hbx.comp Primrec.fst)).not.decide)).pair (Primrec.snd.comp Primrec.snd)
  have hsim_lo_lt := primrec_mapWriteCell (primrec_lookup hB hq hbx) hlo2_fn
  have hsim_lo := Primrec.ite (Primrec.eq.comp hch (Primrec.const true)) hsim_lo_ch
    (Primrec.ite (Primrec.nat_lt.comp hk hNt) hsim_lo_lt
      (Primrec.option_some.comp ((Primrec.const 1).pair (Primrec.option_some.comp hbx))))
  have hsim := Primrec.ite (primrec_mem_list hq (primrec_accept.comp hB)) (Primrec.const none)
    (Primrec.ite (Primrec.nat_le.comp hTt hbx) hsim_hi hsim_lo)
  exact (Primrec.ite (Primrec.eq.comp hs (Primrec.const 0)) h0_branch
    (Primrec.ite (Primrec.eq.comp hs (Primrec.const 1)) (Primrec.const none) hsim)).of_eq
    fun _ => rfl

theorem primrec_finComplOfTotal : Primrec finComplOfTotal := by
  have hN := primrec_numStates
  have hT := primrec_numTape
  have hS : Primrec (fun B : FinFr1TASS => 2 + B.numStates * (B.numStates + 1) * 2) :=
    Primrec.nat_add.comp (Primrec.const 2)
      (Primrec.nat_mul.comp
        (Primrec.nat_mul.comp hN (Primrec.nat_add.comp hN (Primrec.const 1)))
        (Primrec.const 2))
  refine primrec_finFr1TASS_mk primrec_numAlpha
    (Primrec.nat_mul.comp (Primrec.const 2) hT) hS
    (Primrec.list_map primrec_embed (Primrec.nat_add.comp (hT.comp Primrec.fst) Primrec.snd))
    (Primrec.const 0) (Primrec.const [1]) ?_ ?_
  · exact (primrec_mkTable hS (Primrec.nat_mul.comp (Primrec.const 2) hT)
      primrec_complCell).of_eq fun _ => rfl
  · exact Primrec.not.comp
      (Primrec.or.comp primrec_acceptEmpty (primrec_mem_list primrec_start primrec_accept).decide)

theorem primrec_finCompl : Primrec finCompl :=
  primrec_finComplOfTotal.comp primrec_finToTotalNonErasing

theorem finComplOfTotal_wf {B : FinFr1TASS} (h : B.WellFormed) :
    (finComplOfTotal B).WellFormed where
  numStates_pos := by dsimp only [finComplOfTotal]; omega
  start_lt := by dsimp only [finComplOfTotal]; omega
  accept_lt q hq := by
    simp only [finComplOfTotal, List.mem_singleton] at hq ⊢
    subst hq; omega
  embed_len := by simp [finComplOfTotal, h.embed_len]
  embed_nodup := by
    simp only [finComplOfTotal]
    exact h.embed_nodup.map (fun _ _ heq => by omega)
  embed_lt x hx := by
    simp only [finComplOfTotal, List.mem_map] at hx
    rcases hx with ⟨y, hy, rfl⟩
    have := h.embed_lt y hy; dsimp only [finComplOfTotal]; omega
  delta_len := mkTable_len ..
  delta_row_len _ hrow := mkTable_row_len _ _ _ hrow
  delta_valid s hs bx hbx q' opt hlk := by
    have hs' : s < 2 + B.numStates * (B.numStates + 1) * 2 := hs
    have hbx' : bx < 2 * B.numTape := hbx
    rw [FinFr1TASS.lookup_mkTable (M := finComplOfTotal B) rfl hs' hbx'] at hlk
    dsimp only [finComplOfTotal, complCell] at hlk ⊢
    by_cases hs0 : s = 0
    · simp only [hs0, ↓reduceIte] at hlk
      split_ifs at hlk with hlt hacc
      cases hlu : B.lookup B.start (bx - B.numTape) with
      | none => simp [mapWriteCell, hlu] at hlk
      | some v =>
        rcases v with ⟨q₁, oy⟩
        cases oy with
        | none => simp [mapWriteCell, hlu] at hlk
        | some y =>
          simp only [mapWriteCell, hlu, Option.bind_some, Option.map_some, Option.some.injEq,
            Prod.mk.injEq] at hlk
          rcases hlk with ⟨rfl, rfl⟩
          have hv := h.delta_valid B.start h.start_lt (bx - B.numTape) (by omega) q₁ (some y) hlu
          have hy := hv.2 y rfl
          exact ⟨encSim_lt hv.1 (Nat.zero_lt_succ _) true, fun z hz => by cases hz; omega⟩
    · simp only [hs0, ↓reduceIte] at hlk
      by_cases hs1 : s = 1
      · simp [hs1] at hlk
      · simp only [hs1, ↓reduceIte] at hlk
        have hqk_lt : (s - 2) / 2 < B.numStates * (B.numStates + 1) := by omega
        have hq_lt : (s - 2) / 2 / (B.numStates + 1) < B.numStates :=
          Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hqk_lt)
        have hk_lt : (s - 2) / 2 % (B.numStates + 1) < B.numStates + 1 :=
          Nat.mod_lt _ (Nat.zero_lt_succ _)
        split_ifs at hlk with hacc hle hch hklt
        · cases hlu : B.lookup ((s - 2) / 2 / (B.numStates + 1)) (bx - B.numTape) with
          | none => simp [mapWriteCell, hlu] at hlk
          | some v =>
            rcases v with ⟨q₀, oy⟩
            cases oy with
            | none => simp [mapWriteCell, hlu] at hlk
            | some y =>
              simp only [mapWriteCell, hlu, Option.bind_some, Option.map_some, Option.some.injEq,
                Prod.mk.injEq] at hlk
              rcases hlk with ⟨rfl, rfl⟩
              have hv := h.delta_valid _ hq_lt (bx - B.numTape) (by omega) q₀ (some y) hlu
              have hy := hv.2 y rfl
              exact ⟨encSim_lt hv.1 hk_lt _, fun z hz => by cases hz; omega⟩
        · cases hlu : B.lookup ((s - 2) / 2 / (B.numStates + 1)) bx with
          | none => simp [mapWriteCell, hlu] at hlk
          | some v =>
            rcases v with ⟨q₀, oy⟩
            cases oy with
            | none => simp [mapWriteCell, hlu] at hlk
            | some y =>
              simp only [mapWriteCell, hlu, Option.bind_some, Option.map_some, Option.some.injEq,
                Prod.mk.injEq] at hlk
              rcases hlk with ⟨rfl, rfl⟩
              have hv := h.delta_valid _ hq_lt bx (by omega) q₀ (some y) hlu
              have hy := hv.2 y rfl
              exact ⟨encSim_lt hv.1 (Nat.zero_lt_succ _) _, fun z hz => by cases hz; omega⟩
        · cases hlu : B.lookup ((s - 2) / 2 / (B.numStates + 1)) bx with
          | none => simp [mapWriteCell, hlu] at hlk
          | some v =>
            rcases v with ⟨q₀, oy⟩
            cases oy with
            | none => simp [mapWriteCell, hlu] at hlk
            | some y =>
              simp only [mapWriteCell, hlu, Option.bind_some, Option.map_some, Option.some.injEq,
                Prod.mk.injEq] at hlk
              rcases hlk with ⟨rfl, rfl⟩
              have hv := h.delta_valid _ hq_lt bx (by omega) q₀ (some y) hlu
              have hy := hv.2 y rfl
              exact ⟨encSim_lt hv.1 (by omega) _, fun z hz => by cases hz; omega⟩
        · simp only [Option.some.injEq, Prod.mk.injEq] at hlk
          rcases hlk with ⟨rfl, rfl⟩
          exact ⟨by omega, fun z hz => by cases hz; exact le_rfl⟩

theorem finCompl_wf {M : FinFr1TASS} (h : M.WellFormed) : (finCompl M).WellFormed :=
  finComplOfTotal_wf (finToTotalNonErasing_wf h)

private theorem finComplOfTotal_lang {B : FinFr1TASS} (hB : B.WellFormed)
    (htot : ∀ q x, ∃ q' y, (B.toFr1TASS hB).delta q x = some (q', some y))
    (w : List (Fin (finComplOfTotal B).numAlpha)) :
    w ∈ (finComplOfTotal B).lang ↔
      w.map (Fin.cast (finComplOfTotal_numAlpha B)) ∉ B.lang := by
  classical
  let Bf := B.toFr1TASS hB
  let C := Fr1TASS.complOfTotal Bf
  let Cf := (finComplOfTotal B).toFr1TASS (finComplOfTotal_wf hB)
  have hcard : Fintype.card (Fin B.numStates) = B.numStates := Fintype.card_fin B.numStates
  let eΓ : Bool × Fin B.numTape ≃ Fin (finComplOfTotal B).numTape := boolProdFinEquiv B.numTape
  let eQ : ComplState (Fin B.numStates) (Fintype.card (Fin B.numStates)) ≃
      Fin (finComplOfTotal B).numStates :=
    (complStateCongr hcard).trans (complStateFinEquiv B.numStates)
  have heQ_init_val : (eQ .init).val = 0 := rfl
  have heQ_acc_val : (eQ .acc).val = 1 := rfl
  have heQ_sim : ∀ (q : Fin B.numStates) (k : Fin (Fintype.card (Fin B.numStates) + 1)) (ch : Bool),
      (eQ (.sim q k ch)).val = encSim B.numStates q.val k.val ch := fun _ _ _ => rfl
  have hlu_eq : ∀ (q : Fin B.numStates) (x : Fin B.numTape),
      ∃ q' y, Bf.delta q x = some (q', some y) ∧
        B.lookup q.val x.val = some (q'.val, some y.val) := by
    intro q x
    obtain ⟨q', y, hd⟩ := htot q x
    exact ⟨q', y, hd, FinFr1TASS.lookup_of_delta_write hB hd⟩
  have hiso : C.langAS = Cf.langAS := by
    refine fr1tass_langAS_eq_of_iso C Cf eΓ eQ ?_ ?_ ?_ ?_ ?_
    · intro a
      apply Fin.ext
      rw [Fr1TASS.complOfTotal_embed]
      change B.numTape + (Bf.embed a).val = (Cf.embed a).val
      rw [FinFr1TASS.toFr1TASS_embed_val hB a,
        FinFr1TASS.toFr1TASS_embed_val (finComplOfTotal_wf hB) a]
      simp [finComplOfTotal]
    · apply Fin.ext
      rw [Fr1TASS.complOfTotal_start, FinFr1TASS.toFr1TASS_start]
      exact heQ_init_val
    · intro s
      rw [Fr1TASS.complOfTotal_accept, FinFr1TASS.toFr1TASS_mem_accept]
      cases s with
      | init =>
        rw [heQ_init_val]
        simp [finComplOfTotal]
      | acc =>
        rw [heQ_acc_val]
        simp [finComplOfTotal]
      | sim q k ch =>
        rw [heQ_sim]
        simp only [Set.mem_singleton_iff, reduceCtorEq, false_iff, finComplOfTotal,
          List.mem_singleton]
        cases ch <;> simp only [encSim, ↓reduceIte, Bool.false_eq_true] <;> omega
    · rw [Fr1TASS.complOfTotal_acceptEmpty, FinFr1TASS.toFr1TASS_acceptEmpty]
      have hnil : ([] : List (Fin B.numAlpha)) ∈ Bf.langAS ↔
          B.acceptEmpty = true ∨ B.start ∈ B.accept := by
        rw [← FinFr1TASS.lang_eq_of_wf hB, FinFr1TASS.nil_mem_lang_iff hB]
      simp [finComplOfTotal, hnil]
    · intro s bx
      rcases bx with ⟨b, x⟩
      cases s with
      | acc =>
        rw [Fr1TASS.complOfTotal_delta_acc]
        have hlk : (finComplOfTotal B).lookup (eQ .acc).val (eΓ (b, x)).val = none := by
          rw [FinFr1TASS.lookup_mkTable (M := finComplOfTotal B) rfl (eQ .acc).2 (eΓ (b, x)).2]
          simp [complCell, heQ_acc_val]
        rw [FinFr1TASS.toFr1TASS_delta_none (finComplOfTotal_wf hB) hlk]
        rfl
      | init =>
        cases b with
        | false =>
          rw [Fr1TASS.complOfTotal_delta_init_false]
          have hlk : (finComplOfTotal B).lookup (eQ .init).val (eΓ (false, x)).val = none := by
            rw [FinFr1TASS.lookup_mkTable (M := finComplOfTotal B) rfl
              (eQ .init).2 (eΓ (false, x)).2]
            have hlt : (eΓ (false, x)).val < B.numTape := by
              change 0 + x.val < B.numTape; omega
            simp [complCell, heQ_init_val, hlt]
          rw [FinFr1TASS.toFr1TASS_delta_none (finComplOfTotal_wf hB) hlk]
          rfl
        | true =>
          rw [Fr1TASS.complOfTotal_delta_init_true]
          have hlt_not : ¬ ((eΓ (true, x)).val < B.numTape) := by
            change ¬ (B.numTape + x.val < B.numTape); omega
          have hsub : (eΓ (true, x)).val - B.numTape = x.val := by
            change (B.numTape + x.val) - B.numTape = x.val; omega
          by_cases hacc : Bf.start ∈ Bf.accept
          · have hacc' : B.start ∈ B.accept := by
              rwa [FinFr1TASS.toFr1TASS_mem_accept, FinFr1TASS.toFr1TASS_start] at hacc
            simp only [hacc, ↓reduceIte, Option.map_none]
            have hlk : (finComplOfTotal B).lookup (eQ .init).val (eΓ (true, x)).val = none := by
              rw [FinFr1TASS.lookup_mkTable (M := finComplOfTotal B) rfl
                (eQ .init).2 (eΓ (true, x)).2]
              simp [complCell, heQ_init_val, hlt_not, hacc']
            rw [FinFr1TASS.toFr1TASS_delta_none (finComplOfTotal_wf hB) hlk]
          · have hacc' : B.start ∉ B.accept := fun hm =>
              hacc (by rw [FinFr1TASS.toFr1TASS_mem_accept, FinFr1TASS.toFr1TASS_start]; exact hm)
            obtain ⟨q₁, y, hd, hlu⟩ := hlu_eq Bf.start x
            simp only [hacc, ↓reduceIte, hd, Option.map_some]
            have hlk : (finComplOfTotal B).lookup (eQ .init).val (eΓ (true, x)).val =
                some (encSim B.numStates q₁.val 0 true, some y.val) := by
              rw [FinFr1TASS.lookup_mkTable (M := finComplOfTotal B) rfl
                (eQ .init).2 (eΓ (true, x)).2]
              have hst : Bf.start.val = B.start := congrArg Fin.val (FinFr1TASS.toFr1TASS_start hB)
              simp only [complCell, heQ_init_val, ↓reduceIte, hlt_not, hacc', hsub]
              rw [← hst, hlu]; rfl
            rw [FinFr1TASS.toFr1TASS_delta_write (finComplOfTotal_wf hB) hlk]
            simp only [Option.some.injEq, Prod.mk.injEq]
            exact ⟨Fin.ext rfl, Fin.ext (by change 0 + y.val = y.val; omega)⟩
      | sim q k ch =>
        have hval := heQ_sim q k ch
        have hne0 : (eQ (.sim q k ch)).val ≠ 0 := by
          rw [hval]; cases ch <;> simp only [encSim, ↓reduceIte, Bool.false_eq_true] <;> omega
        have hne1 : (eQ (.sim q k ch)).val ≠ 1 := by
          rw [hval]; cases ch <;> simp only [encSim, ↓reduceIte, Bool.false_eq_true] <;> omega
        have hsub2 : (eQ (.sim q k ch)).val - 2 =
            (q.val * (B.numStates + 1) + k.val) * 2 + if ch then 1 else 0 := by
          rw [hval]; cases ch <;> simp only [encSim, ↓reduceIte, Bool.false_eq_true] <;> omega
        have hch_dec : decide (((eQ (.sim q k ch)).val - 2) % 2 = 1) = ch := by
          rw [hsub2]; cases ch <;> simp
        have hdiv2 : ((eQ (.sim q k ch)).val - 2) / 2 = q.val * (B.numStates + 1) + k.val := by
          rw [hsub2]; cases ch <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
        have hq_dec : ((eQ (.sim q k ch)).val - 2) / 2 / (B.numStates + 1) = q.val := by
          rw [hdiv2, Nat.mul_comm q.val (B.numStates + 1),
            Nat.mul_add_div (Nat.zero_lt_succ _), Nat.div_eq_of_lt (by omega), Nat.add_zero]
        have hk_dec : ((eQ (.sim q k ch)).val - 2) / 2 % (B.numStates + 1) = k.val := by
          rw [hdiv2, Nat.mul_comm q.val (B.numStates + 1),
            Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        cases b with
        | true =>
          rw [Fr1TASS.complOfTotal_delta_sim_true]
          have hleT : B.numTape ≤ (eΓ (true, x)).val := by
            change B.numTape ≤ B.numTape + x.val; omega
          have hsubT : (eΓ (true, x)).val - B.numTape = x.val := by
            change (B.numTape + x.val) - B.numTape = x.val; omega
          by_cases hacc : q ∈ Bf.accept
          · have hacc' : q.val ∈ B.accept := (FinFr1TASS.toFr1TASS_mem_accept hB q).mp hacc
            simp only [hacc, ↓reduceIte, Option.map_none]
            have hlk : (finComplOfTotal B).lookup (eQ (.sim q k ch)).val (eΓ (true, x)).val =
                none := by
              rw [FinFr1TASS.lookup_mkTable (M := finComplOfTotal B) rfl (eQ _).2 (eΓ _).2]
              simp [complCell, hne0, hne1, hq_dec, hacc']
            rw [FinFr1TASS.toFr1TASS_delta_none (finComplOfTotal_wf hB) hlk]
          · have hacc' : q.val ∉ B.accept := fun hm =>
              hacc ((FinFr1TASS.toFr1TASS_mem_accept hB q).mpr hm)
            obtain ⟨q', y, hd, hlu⟩ := hlu_eq q x
            simp only [hacc, ↓reduceIte, hd, Option.map_some]
            have hne_eq : decide (y.val ≠ x.val) = decide (y ≠ x) := by simp [Fin.ext_iff]
            have hlk : (finComplOfTotal B).lookup (eQ (.sim q k ch)).val (eΓ (true, x)).val =
                some (encSim B.numStates q'.val k.val (ch || decide (y ≠ x)),
                  some (B.numTape + y.val)) := by
              rw [FinFr1TASS.lookup_mkTable (M := finComplOfTotal B) rfl (eQ _).2 (eΓ _).2]
              simp only [complCell, hne0, ↓reduceIte, hne1, hq_dec, hacc', hleT, hsubT, hlu,
                hk_dec, hch_dec, hne_eq, mapWriteCell, Option.bind_some, Option.map_some]
            rw [FinFr1TASS.toFr1TASS_delta_write (finComplOfTotal_wf hB) hlk]
            simp only [Option.some.injEq, Prod.mk.injEq]
            exact ⟨Fin.ext (by dsimp only; rw [heQ_sim]; by_cases hyx : y = x <;> simp [hyx]),
              Fin.ext rfl⟩
        | false =>
          rw [Fr1TASS.complOfTotal_delta_sim_false]
          have hbx_eq : (eΓ (false, x)).val = x.val := by change 0 + x.val = x.val; omega
          have hleT' : ¬ (B.numTape ≤ x.val) := by omega
          by_cases hacc : q ∈ Bf.accept
          · have hacc' : q.val ∈ B.accept := (FinFr1TASS.toFr1TASS_mem_accept hB q).mp hacc
            simp only [hacc, ↓reduceIte, Option.map_none]
            have hlk : (finComplOfTotal B).lookup (eQ (.sim q k ch)).val (eΓ (false, x)).val =
                none := by
              rw [FinFr1TASS.lookup_mkTable (M := finComplOfTotal B) rfl (eQ _).2 (eΓ _).2]
              simp [complCell, hne0, hne1, hq_dec, hacc']
            rw [FinFr1TASS.toFr1TASS_delta_none (finComplOfTotal_wf hB) hlk]
          · have hacc' : q.val ∉ B.accept := fun hm =>
              hacc ((FinFr1TASS.toFr1TASS_mem_accept hB q).mpr hm)
            obtain ⟨q', y, hd, hlu⟩ := hlu_eq q x
            have hne_eq : decide (y.val ≠ x.val) = decide (y ≠ x) := by simp [Fin.ext_iff]
            cases ch with
            | true =>
              simp only [hacc, ↓reduceIte, hd, Option.map_some]
              have hlk : (finComplOfTotal B).lookup (eQ (.sim q k true)).val (eΓ (false, x)).val =
                  some (encSim B.numStates q'.val 0 (decide (y ≠ x)), some y.val) := by
                rw [FinFr1TASS.lookup_mkTable (M := finComplOfTotal B) rfl (eQ _).2 (eΓ _).2]
                simp only [complCell, hne0, ↓reduceIte, hne1, hq_dec, hacc', hbx_eq, hleT',
                  hch_dec, hlu, hne_eq, mapWriteCell, Option.bind_some, Option.map_some]
              rw [FinFr1TASS.toFr1TASS_delta_write (finComplOfTotal_wf hB) hlk]
              simp only [Option.some.injEq, Prod.mk.injEq]
              exact ⟨Fin.ext (by dsimp only; rw [heQ_sim]; by_cases hyx : y = x <;> simp [hyx]),
                Fin.ext (by change 0 + y.val = y.val; omega)⟩
            | false =>
              by_cases hklt : k.val < Fintype.card (Fin B.numStates)
              · have hklt' : k.val < B.numStates := by omega
                simp only [hacc, ↓reduceIte, Bool.false_eq_true, hklt, ↓reduceDIte, hd,
                  Option.map_some]
                have hlk : (finComplOfTotal B).lookup (eQ (.sim q k false)).val
                    (eΓ (false, x)).val =
                    some (encSim B.numStates q'.val (k.val + 1) (decide (y ≠ x)), some y.val) := by
                  rw [FinFr1TASS.lookup_mkTable (M := finComplOfTotal B) rfl (eQ _).2 (eΓ _).2]
                  simp only [complCell, hne0, ↓reduceIte, hne1, hq_dec, hacc', hbx_eq, hleT',
                    hch_dec, Bool.false_eq_true, hk_dec, hklt', hlu, hne_eq, mapWriteCell,
                    Option.bind_some, Option.map_some]
                rw [FinFr1TASS.toFr1TASS_delta_write (finComplOfTotal_wf hB) hlk]
                simp only [Option.some.injEq, Prod.mk.injEq]
                exact ⟨Fin.ext (by dsimp only; rw [heQ_sim]; by_cases hyx : y = x <;> simp [hyx]),
                  Fin.ext (by change 0 + y.val = y.val; omega)⟩
              · have hklt' : ¬ (k.val < B.numStates) := by omega
                simp only [hacc, ↓reduceIte, Bool.false_eq_true, hklt, ↓reduceDIte, Option.map_some]
                have hlk : (finComplOfTotal B).lookup (eQ (.sim q k false)).val
                    (eΓ (false, x)).val = some (1, some x.val) := by
                  rw [FinFr1TASS.lookup_mkTable (M := finComplOfTotal B) rfl (eQ _).2 (eΓ _).2]
                  simp only [complCell, hne0, ↓reduceIte, hne1, hq_dec, hacc', hbx_eq, hleT',
                    hch_dec, Bool.false_eq_true, hk_dec, hklt']
                rw [FinFr1TASS.toFr1TASS_delta_write (finComplOfTotal_wf hB) hlk]
                simp only [Option.some.injEq, Prod.mk.injEq]
                exact ⟨Fin.ext heQ_acc_val, Fin.ext (by change 0 + x.val = x.val; omega)⟩
  rw [FinFr1TASS.lang_eq_of_wf (finComplOfTotal_wf hB), FinFr1TASS.lang_eq_of_wf hB]
  let w' : List (Fin B.numAlpha) := w.map (Fin.cast (finComplOfTotal_numAlpha B))
  have hw : w' = w := by dsimp only [w']; change w.map id = w; exact List.map_id w
  change w ∈ Cf.langAS ↔ w' ∉ Bf.langAS
  rw [hw, ← hiso, Fr1TASS.complOfTotal_langAS Bf htot]
  rfl

theorem finCompl_lang {M : FinFr1TASS} (h : M.WellFormed)
    (w : List (Fin (finCompl M).numAlpha)) :
    w ∈ (finCompl M).lang ↔ w.map (Fin.cast (finCompl_numAlpha M)) ∉ M.lang := by
  let w0 : List (Fin (finComplOfTotal (finToTotalNonErasing M)).numAlpha) := w
  have h1 := finComplOfTotal_lang (finToTotalNonErasing_wf h) (finToTotalNonErasing_total h) w0
  have h2 := finToTotalNonErasing_lang h
    (w0.map (Fin.cast (finComplOfTotal_numAlpha (finToTotalNonErasing M))))
  have hmap : (w0.map (Fin.cast (finComplOfTotal_numAlpha (finToTotalNonErasing M)))).map
      (Fin.cast (finToTotalNonErasing_numAlpha M)) =
      w0.map (Fin.cast (finCompl_numAlpha M)) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro i _
    exact Fin.ext rfl
  rw [hmap] at h2
  exact h1.trans (not_congr h2)

theorem finCompl_lang_eq_top_iff {M : FinFr1TASS} (h : M.WellFormed) :
    (finCompl M).lang = ⊤ ↔ M.lang = 0 := by
  constructor
  · intro htop
    ext w
    change w ∈ M.lang ↔ False
    have hmem : w.map (Fin.cast (finCompl_numAlpha M).symm) ∈ (finCompl M).lang := by
      rw [htop]; trivial
    rw [finCompl_lang h, List.map_map] at hmem
    have hcomp : (Fin.cast (finCompl_numAlpha M) ∘ Fin.cast (finCompl_numAlpha M).symm) = id := by
      funext i; exact Fin.ext rfl
    rw [hcomp, List.map_id] at hmem
    simp [hmem]
  · intro hzero
    ext w
    change w ∈ (finCompl M).lang ↔ True
    rw [finCompl_lang h, hzero]
    simp only [iff_true]
    intro hc
    exact hc

/-! ### State-renaming isomorphism and its primitive-recursive decision procedure -/

/-- State-renaming isomorphism between two `FinFr1TASS` machines (`main.tex:647-651`). -/
structure FinFr1TASS.StateIso (M₁ M₂ : FinFr1TASS) : Prop where
  numAlpha_eq : M₁.numAlpha = M₂.numAlpha
  numTape_eq : M₁.numTape = M₂.numTape
  numStates_eq : M₁.numStates = M₂.numStates
  embed_eq : M₁.embed = M₂.embed
  acceptEmpty_eq : M₁.acceptEmpty = M₂.acceptEmpty
  bij : ∃ f : Fin M₁.numStates ≃ Fin M₂.numStates,
    (∀ h : M₁.start < M₁.numStates, (f ⟨M₁.start, h⟩).val = M₂.start) ∧
    (∀ q : Fin M₁.numStates, q.val ∈ M₁.accept ↔ (f q).val ∈ M₂.accept) ∧
    (∀ (q : Fin M₁.numStates) (x : ℕ), x < M₁.numTape →
      (M₁.lookup q.val x).map (fun p =>
        (if h' : p.1 < M₁.numStates then (f ⟨p.1, h'⟩).val else p.1, p.2)) =
      M₂.lookup (f q).val x)

theorem FinFr1TASS.StateIso.refl (M : FinFr1TASS) : M.StateIso M where
  numAlpha_eq := rfl
  numTape_eq := rfl
  numStates_eq := rfl
  embed_eq := rfl
  acceptEmpty_eq := rfl
  bij := ⟨Equiv.refl _, fun _ => rfl, fun _ => Iff.rfl, fun q x _ => by
    cases h : M.lookup q.val x <;> simp [h]⟩

private def encodeFinFun (n : ℕ) (f : Fin n → Fin n) : ∀ k ≤ n, ℕ
  | 0, _ => 0
  | k + 1, hk => encodeFinFun n f k (Nat.le_of_succ_le hk) + (f ⟨k, hk⟩).val * n ^ k

private theorem encodeFinFun_lt (n : ℕ) (f : Fin n → Fin n) :
    ∀ (k : ℕ) (hk : k ≤ n), encodeFinFun n f k hk < n ^ k
  | 0, _ => by simp [encodeFinFun]
  | k + 1, hk => by
    have ih := encodeFinFun_lt n f k (Nat.le_of_succ_le hk)
    have hfk : (f ⟨k, hk⟩).val + 1 ≤ n := (f ⟨k, hk⟩).2
    have hpow : n ^ (k + 1) = n * n ^ k := by rw [pow_succ, Nat.mul_comm]
    unfold encodeFinFun
    calc encodeFinFun n f k (Nat.le_of_succ_le hk) + (f ⟨k, hk⟩).val * n ^ k
        < n ^ k + (f ⟨k, hk⟩).val * n ^ k := Nat.add_lt_add_right ih _
      _ = ((f ⟨k, hk⟩).val + 1) * n ^ k := by ring
      _ ≤ n * n ^ k := Nat.mul_le_mul_right _ hfk
      _ = n ^ (k + 1) := hpow.symm

private theorem encodeFinFun_digit (n : ℕ) (f : Fin n → Fin n) :
    ∀ (k : ℕ) (hk : k ≤ n) (i : ℕ) (hi : i < k),
      (encodeFinFun n f k hk / n ^ i) % n = (f ⟨i, lt_of_lt_of_le hi hk⟩).val
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, hk, i, hi => by
    have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) (lt_of_lt_of_le hi hk)
    have hni : 0 < n ^ i := pow_pos hn i
    by_cases hik : i = k
    · subst hik
      unfold encodeFinFun
      rw [Nat.mul_comm _ (n ^ i), Nat.add_mul_div_left _ _ hni,
        Nat.div_eq_of_lt (encodeFinFun_lt n f i (Nat.le_of_succ_le hk)),
        Nat.zero_add, Nat.mod_eq_of_lt (f ⟨i, hk⟩).2]
    · have hlt : i < k := by omega
      have hsplit : n ^ k = n ^ i * (n * n ^ (k - 1 - i)) := by
        rw [← pow_succ', ← pow_add]
        congr 1; omega
      unfold encodeFinFun
      rw [hsplit, ← Nat.mul_assoc, Nat.mul_comm ((f ⟨k, hk⟩).val) (n ^ i),
        Nat.mul_assoc (n ^ i), Nat.add_mul_div_left _ _ hni,
        Nat.mul_comm ((f ⟨k, hk⟩).val) (n * n ^ (k - 1 - i)),
        Nat.mul_assoc n, Nat.add_mul_mod_self_left]
      exact encodeFinFun_digit n f k (Nat.le_of_succ_le hk) i hlt

private theorem primrec_nat_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private def baseDigit (n code i : ℕ) : ℕ := (code / n ^ i) % n

private theorem primrec_baseDigit {α : Type*} [Primcodable α] {fn fc fi : α → ℕ}
    (hn : Primrec fn) (hc : Primrec fc) (hi : Primrec fi) :
    Primrec (fun a => baseDigit (fn a) (fc a) (fi a)) :=
  Primrec.nat_mod.comp (Primrec.nat_div.comp hc (primrec_nat_pow.comp hn hi)) hn

private def mapStateOpt (n code : ℕ) (c : Option (ℕ × Option ℕ)) : Option (ℕ × Option ℕ) :=
  c.map fun p => (if p.1 < n then baseDigit n code p.1 else p.1, p.2)

private theorem primrec_mapStateOpt :
    Primrec (fun u : (ℕ × ℕ) × Option (ℕ × Option ℕ) => mapStateOpt u.1.1 u.1.2 u.2) := by
  unfold mapStateOpt
  refine Primrec.option_map Primrec.snd ?_
  have hn : Primrec (fun v : ((ℕ × ℕ) × Option (ℕ × Option ℕ)) × (ℕ × Option ℕ) => v.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hc : Primrec (fun v : ((ℕ × ℕ) × Option (ℕ × Option ℕ)) × (ℕ × Option ℕ) => v.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hp1 : Primrec (fun v : ((ℕ × ℕ) × Option (ℕ × Option ℕ)) × (ℕ × Option ℕ) => v.2.1) :=
    Primrec.fst.comp Primrec.snd
  have hp2 : Primrec (fun v : ((ℕ × ℕ) × Option (ℕ × Option ℕ)) × (ℕ × Option ℕ) => v.2.2) :=
    Primrec.snd.comp Primrec.snd
  exact (Primrec.ite (Primrec.nat_lt.comp hp1 hn) (primrec_baseDigit hn hc hp1) hp1).pair hp2

private def checkIsoCode (M₁ M₂ : FinFr1TASS) (code : ℕ) : Bool :=
  let n := M₁.numStates
  let g := baseDigit n code
  let injOk := (List.range n).all fun i =>
    (List.range n).all fun j => !(decide (g i = g j)) || decide (i = j)
  let startOk := !(decide (M₁.start < n)) || decide (g M₁.start = M₂.start)
  let accOk := (List.range n).all fun q =>
    decide (q ∈ M₁.accept) == decide (g q ∈ M₂.accept)
  let deltaOk := (List.range n).all fun q =>
    (List.range M₁.numTape).all fun x =>
      decide (mapStateOpt n code (M₁.lookup q x) = M₂.lookup (g q) x)
  injOk && startOk && accOk && deltaOk

private theorem primrec_checkIsoCode :
    Primrec (fun u : (FinFr1TASS × FinFr1TASS) × ℕ => checkIsoCode u.1.1 u.1.2 u.2) := by
  have hM₁ : Primrec (fun u : (FinFr1TASS × FinFr1TASS) × ℕ => u.1.1) :=
    Primrec.fst.comp Primrec.fst
  have hM₂ : Primrec (fun u : (FinFr1TASS × FinFr1TASS) × ℕ => u.1.2) :=
    Primrec.snd.comp Primrec.fst
  have hc : Primrec (fun u : (FinFr1TASS × FinFr1TASS) × ℕ => u.2) := Primrec.snd
  have hn : Primrec (fun u : (FinFr1TASS × FinFr1TASS) × ℕ => u.1.1.numStates) :=
    primrec_numStates.comp hM₁
  have hinj : Primrec (fun u : (FinFr1TASS × FinFr1TASS) × ℕ =>
      (List.range u.1.1.numStates).all fun i =>
        (List.range u.1.1.numStates).all fun j =>
          !(decide (baseDigit u.1.1.numStates u.2 i = baseDigit u.1.1.numStates u.2 j)) ||
          decide (i = j)) := by
    refine Primrec.list_all (Primrec.list_range.comp hn) ?_
    refine Primrec.list_all (Primrec.list_range.comp (hn.comp Primrec.fst)) ?_
    have hgi := primrec_baseDigit (α := (((FinFr1TASS × FinFr1TASS) × ℕ) × ℕ) × ℕ)
      (hn.comp (Primrec.fst.comp Primrec.fst))
      (hc.comp (Primrec.fst.comp Primrec.fst)) (Primrec.snd.comp Primrec.fst)
    have hgj := primrec_baseDigit (α := (((FinFr1TASS × FinFr1TASS) × ℕ) × ℕ) × ℕ)
      (hn.comp (Primrec.fst.comp Primrec.fst))
      (hc.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd
    exact Primrec.or.comp (Primrec.not.comp (Primrec.eq.comp hgi hgj).decide)
      (Primrec.eq.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).decide
  have hstart : Primrec (fun u : (FinFr1TASS × FinFr1TASS) × ℕ =>
      !(decide (u.1.1.start < u.1.1.numStates)) ||
      decide (baseDigit u.1.1.numStates u.2 u.1.1.start = u.1.2.start)) :=
    Primrec.or.comp
      (Primrec.not.comp (Primrec.nat_lt.comp (primrec_start.comp hM₁) hn).decide)
      (Primrec.eq.comp (primrec_baseDigit hn hc (primrec_start.comp hM₁))
        (primrec_start.comp hM₂)).decide
  have hacc : Primrec (fun u : (FinFr1TASS × FinFr1TASS) × ℕ =>
      (List.range u.1.1.numStates).all fun q =>
        decide (q ∈ u.1.1.accept) ==
        decide (baseDigit u.1.1.numStates u.2 q ∈ u.1.2.accept)) := by
    refine Primrec.list_all (Primrec.list_range.comp hn) ?_
    have hgq := primrec_baseDigit (hn.comp Primrec.fst) (hc.comp Primrec.fst) Primrec.snd
    exact Primrec.beq.comp
      (primrec_mem_list (α := ((FinFr1TASS × FinFr1TASS) × ℕ) × ℕ) Primrec.snd
        (primrec_accept.comp (hM₁.comp Primrec.fst))).decide
      (primrec_mem_list (α := ((FinFr1TASS × FinFr1TASS) × ℕ) × ℕ) hgq
        (primrec_accept.comp (hM₂.comp Primrec.fst))).decide
  have hdelta : Primrec (fun u : (FinFr1TASS × FinFr1TASS) × ℕ =>
      (List.range u.1.1.numStates).all fun q =>
        (List.range u.1.1.numTape).all fun x =>
          decide (mapStateOpt u.1.1.numStates u.2 (u.1.1.lookup q x) =
            u.1.2.lookup (baseDigit u.1.1.numStates u.2 q) x)) := by
    refine Primrec.list_all (Primrec.list_range.comp hn) ?_
    refine Primrec.list_all
      (Primrec.list_range.comp (primrec_numTape.comp (hM₁.comp Primrec.fst))) ?_
    have hlu₁ := primrec_lookup (hM₁.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.snd.comp Primrec.fst) Primrec.snd
    have hgq := primrec_baseDigit (α := (((FinFr1TASS × FinFr1TASS) × ℕ) × ℕ) × ℕ)
      (hn.comp (Primrec.fst.comp Primrec.fst))
      (hc.comp (Primrec.fst.comp Primrec.fst)) (Primrec.snd.comp Primrec.fst)
    have hlu₂ := primrec_lookup (hM₂.comp (Primrec.fst.comp Primrec.fst)) hgq Primrec.snd
    have hmap := primrec_mapStateOpt.comp
      (((hn.comp (Primrec.fst.comp Primrec.fst)).pair
        (hc.comp (Primrec.fst.comp Primrec.fst))).pair hlu₁)
    exact (Primrec.eq.comp hmap hlu₂).decide
  exact Primrec.and.comp (Primrec.and.comp (Primrec.and.comp hinj hstart) hacc) hdelta

/-- Deciding state-renaming isomorphism of `FinFr1TASS` is primitive recursive. -/
theorem primrecRel_stateIso : PrimrecRel FinFr1TASS.StateIso := by
  let decIso (p : FinFr1TASS × FinFr1TASS) : Bool :=
    decide (p.1.numAlpha = p.2.numAlpha) &&
    decide (p.1.numTape = p.2.numTape) &&
    decide (p.1.numStates = p.2.numStates) &&
    decide (p.1.embed = p.2.embed) &&
    decide (p.1.acceptEmpty = p.2.acceptEmpty) &&
    (List.range (p.1.numStates ^ p.1.numStates)).any (fun code => checkIsoCode p.1 p.2 code)
  have hdec : Primrec decIso := by
    have h1 := (Primrec.eq.comp (primrec_numAlpha.comp Primrec.fst)
      (primrec_numAlpha.comp Primrec.snd)).decide
    have h2 := (Primrec.eq.comp (primrec_numTape.comp Primrec.fst)
      (primrec_numTape.comp Primrec.snd)).decide
    have h3 := (Primrec.eq.comp (primrec_numStates.comp Primrec.fst)
      (primrec_numStates.comp Primrec.snd)).decide
    have h4 := (Primrec.eq.comp (primrec_embed.comp Primrec.fst)
      (primrec_embed.comp Primrec.snd)).decide
    have h5 := (Primrec.eq.comp (primrec_acceptEmpty.comp Primrec.fst)
      (primrec_acceptEmpty.comp Primrec.snd)).decide
    have h6 := Primrec.list_any
      (Primrec.list_range.comp (primrec_nat_pow.comp (primrec_numStates.comp Primrec.fst)
        (primrec_numStates.comp Primrec.fst)))
      (Primrec.to₂ primrec_checkIsoCode)
    exact Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
      (Primrec.and.comp h1 h2) h3) h4) h5) h6
  have hiff : ∀ p : FinFr1TASS × FinFr1TASS, decIso p = true ↔ p.1.StateIso p.2 := by
    rintro ⟨M₁, M₂⟩
    simp only [decIso, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range]
    constructor
    · rintro ⟨⟨⟨⟨⟨hA, hT⟩, hS⟩, hE⟩, hEmp⟩, code, _, hok⟩
      simp only [checkIsoCode, mapStateOpt, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not, decide_eq_true_eq, List.all_eq_true, List.mem_range,
        beq_iff_eq] at hok
      rcases hok with ⟨⟨⟨hinj, hst⟩, hacc⟩, hdel⟩
      let n := M₁.numStates
      have hg_lt : ∀ i : Fin n, baseDigit n code i.val < n := fun i =>
        Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) i.2)
      let fFun : Fin n → Fin n := fun i => ⟨baseDigit n code i.val, hg_lt i⟩
      have hf_inj : Function.Injective fFun := by
        intro i j hij
        have hval : baseDigit n code i.val = baseDigit n code j.val := congrArg Fin.val hij
        rcases hinj i.val i.2 j.val j.2 with hne | heq
        · exact absurd hval hne
        · exact Fin.ext heq
      let e : Fin M₁.numStates ≃ Fin M₂.numStates :=
        (Equiv.ofBijective fFun (Finite.injective_iff_bijective.mp hf_inj)).trans (finCongr hS)
      refine ⟨hA, hT, hS, hE, hEmp, e, ?_, ?_, ?_⟩
      · intro hs
        rcases hst with hnot | heq
        · exact absurd hs hnot
        · exact heq
      · intro q
        have := hacc q.val q.2
        simpa [e, fFun] using congrArg (· = true) this
      · intro q x hx
        exact of_decide_eq_true (hdel q.val q.2 x hx)
    · rintro ⟨hA, hT, hS, hE, hEmp, f, hst, hacc, hdel⟩
      refine ⟨⟨⟨⟨⟨hA, hT⟩, hS⟩, hE⟩, hEmp⟩, ?_⟩
      let n := M₁.numStates
      let g : Fin n → Fin n := fun i => (finCongr hS.symm) (f i)
      let code := encodeFinFun n g n le_rfl
      refine ⟨code, encodeFinFun_lt n g n le_rfl, ?_⟩
      have hdig : ∀ (i : ℕ) (hi : i < n), baseDigit n code i = (f ⟨i, hi⟩).val := fun i hi => by
        simpa [baseDigit, code, g] using encodeFinFun_digit n g n le_rfl i hi
      simp only [checkIsoCode, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq]
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · intro i hi j hj
        by_cases h : baseDigit n code i = baseDigit n code j
        · right
          rw [hdig i hi, hdig j hj] at h
          exact congrArg Fin.val (f.injective (Fin.ext h))
        · exact Or.inl h
      · by_cases hs : M₁.start < n
        · right; rw [hdig M₁.start hs]; exact hst hs
        · exact Or.inl hs
      · intro q hq
        rw [hdig q hq, decide_eq_decide]
        exact hacc ⟨q, hq⟩
      · intro q hq x hx
        rw [hdig q hq]
        have hd := hdel ⟨q, hq⟩ x hx
        rw [← hd]
        unfold mapStateOpt
        congr 1
        funext p
        by_cases hp : p.1 < M₁.numStates
        · simp only [hp, ↓reduceIte, ↓reduceDIte, Prod.mk.injEq, and_true]
          exact hdig p.1 hp
        · simp [hp]
  exact PrimrecPred.of_eq (Primrec.primrecPred (p := fun p => decIso p = true)
    (hdec.of_eq fun p => by cases decIso p <;> rfl)) hiff

theorem FinFr1TASS.StateIso.sameLang {M₁ M₂ : FinFr1TASS}
    (h₁ : M₁.WellFormed) (h₂ : M₂.WellFormed) (hiso : M₁.StateIso M₂) :
    M₁.SameLang M₂ := by
  rw [FinFr1TASS.sameLang_iff]
  refine ⟨hiso.numAlpha_eq, fun w => ?_⟩
  obtain ⟨f, hst, hacc, hdel⟩ := hiso.bij
  have hcast : w.map (Fin.cast hiso.numAlpha_eq) = w.map (finCongr hiso.numAlpha_eq) := rfl
  rw [FinFr1TASS.lang_eq_of_wf h₁, FinFr1TASS.lang_eq_of_wf h₂, hcast,
    ← Fr1TASS.mem_comapAlpha_langAS (M₂.toFr1TASS h₂) (finCongr hiso.numAlpha_eq)]
  have heq : (M₁.toFr1TASS h₁).langAS =
      ((M₂.toFr1TASS h₂).comapAlpha (finCongr hiso.numAlpha_eq)).langAS := by
    refine fr1tass_langAS_eq_of_iso _ _ (finCongr hiso.numTape_eq) f ?_ ?_ ?_ ?_ ?_
    · intro a
      apply Fin.ext
      rw [Fr1TASS.comapAlpha_embed]
      simp [FinFr1TASS.toFr1TASS_embed_val, hiso.embed_eq]
    · apply Fin.ext
      rw [Fr1TASS.comapAlpha_start, FinFr1TASS.toFr1TASS_start, FinFr1TASS.toFr1TASS_start]
      exact hst h₁.start_lt
    · intro q
      rw [Fr1TASS.comapAlpha_accept, FinFr1TASS.toFr1TASS_mem_accept,
        FinFr1TASS.toFr1TASS_mem_accept]
      exact hacc q
    · rw [Fr1TASS.comapAlpha_acceptEmpty, FinFr1TASS.toFr1TASS_acceptEmpty,
        FinFr1TASS.toFr1TASS_acceptEmpty]
      exact hiso.acceptEmpty_eq
    · intro q x
      rw [Fr1TASS.comapAlpha_delta]
      have hd := hdel q x.val x.2
      cases hlu₁ : M₁.lookup q.val x.val with
      | none =>
        rw [hlu₁] at hd
        rw [FinFr1TASS.toFr1TASS_delta_none h₁ hlu₁]
        exact (FinFr1TASS.toFr1TASS_delta_none h₂ hd.symm).symm
      | some v =>
        rcases v with ⟨q', oy⟩
        have hv := h₁.delta_valid q.val q.2 x.val x.2 q' oy hlu₁
        rw [hlu₁] at hd
        simp only [Option.map_some, hv.1, ↓reduceDIte] at hd
        cases oy with
        | none =>
          rw [FinFr1TASS.toFr1TASS_delta_erase h₁ hlu₁,
            FinFr1TASS.toFr1TASS_delta_erase h₂ hd.symm]
          simp
        | some y =>
          rw [FinFr1TASS.toFr1TASS_delta_write h₁ hlu₁,
            FinFr1TASS.toFr1TASS_delta_write h₂ hd.symm]
          simp
  rw [heq]

end Papers.arxiv_2309_02753
