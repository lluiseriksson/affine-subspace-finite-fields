/-
  FiniteFieldAffineStats/MainTheorems.lean

  Zero-dependency constructive Lean 4.31.0 formalization of the algebraic,
  combinatorial, Fourier-analytic, and multi-scale inductive core of:

    Lluis Eriksson,
    "Affine Subspace Statistics over General Finite Fields F_q^n:
     Dual Bose-Burton Obstructions, Quadratic-Order q-Adic Bounds,
     Exact Ternary Line Statistics, and Refutation of the Poisson 1/e Law"
    (ARR-2026-65ZC55MT378338BH, 2026).

  Strict verification contract:
    * Zero Mathlib / external dependencies
    * Zero `sorry`
    * Zero compiler warnings
    * Zero `Classical.choice` (only `propext`, `Quot.sound` permitted; audited in `AuditAxioms.lean`)
-/

namespace FiniteFieldAffineStats

-- ============================================================================
-- Section 0: Constructive Power Helpers & Verified Bivariate Ring Reflection
-- ============================================================================

theorem pow_pos_of_ge_two (q : Nat) (hq : 2 ≤ q) : ∀ n : Nat, 1 ≤ q ^ n
  | 0 => by simp
  | n + 1 => by
      have ih := pow_pos_of_ge_two q hq n
      have h1 : 1 * 2 ≤ q ^ n * q := Nat.mul_le_mul ih hq
      simpa [Nat.pow_succ] using Nat.le_trans (by omega) h1

theorem pow_ge_two_of_pos (q : Nat) (hq : 2 ≤ q) (n : Nat) (hn : 1 ≤ n) : 2 ≤ q ^ n := by
  cases n with
  | zero => omega
  | succ m =>
      have h1 : 1 ≤ q ^ m := pow_pos_of_ge_two q hq m
      have h2 : 1 * 2 ≤ q ^ m * q := Nat.mul_le_mul h1 hq
      simpa [Nat.pow_succ] using h2

theorem pow_lt_pow_right_constructive (q : Nat) (hq : 2 ≤ q) :
    ∀ {a b : Nat}, a < b → q ^ a < q ^ b := by
  intro a b hab
  induction b with
  | zero => omega
  | succ m ih =>
      have hm_pos : 1 ≤ q ^ m := pow_pos_of_ge_two q hq m
      have hstep : q ^ m < q ^ (m + 1) := by
        rw [Nat.pow_succ]
        have hmul : q ^ m * 2 ≤ q ^ m * q := Nat.mul_le_mul_left (q ^ m) hq
        omega
      by_cases hEq : a = m
      · subst hEq; exact hstep
      · have hlt : a < m := by omega
        exact Nat.lt_trans (ih hlt) hstep

theorem pow_le_pow_right_constructive (q : Nat) (hq : 2 ≤ q) {a b : Nat} (hab : a ≤ b) :
    q ^ a ≤ q ^ b := by
  by_cases hEq : a = b
  · subst hEq; exact Nat.le_refl _
  · exact Nat.le_of_lt (pow_lt_pow_right_constructive q hq (by omega))

/-- Constructive bivariate polynomial reflection over `Int` (0 `Classical.choice`). -/
inductive BExpr where
  | const : Int → BExpr
  | varX : BExpr
  | varY : BExpr
  | add : BExpr → BExpr → BExpr
  | sub : BExpr → BExpr → BExpr
  | mul : BExpr → BExpr → BExpr
  | neg : BExpr → BExpr

instance : Add BExpr := ⟨BExpr.add⟩
instance : Sub BExpr := ⟨BExpr.sub⟩
instance : Mul BExpr := ⟨BExpr.mul⟩
instance : Neg BExpr := ⟨BExpr.neg⟩

def BExpr.eval (x y : Int) : BExpr → Int
  | .const c => c
  | .varX => x
  | .varY => y
  | .add a b => a.eval x y + b.eval x y
  | .sub a b => a.eval x y - b.eval x y
  | .mul a b => a.eval x y * b.eval x y
  | .neg a => -(a.eval x y)

private theorem eval_add (x y : Int) (a b : BExpr) : (a + b).eval x y = a.eval x y + b.eval x y := rfl
private theorem eval_sub (x y : Int) (a b : BExpr) : (a - b).eval x y = a.eval x y - b.eval x y := rfl
private theorem eval_mul (x y : Int) (a b : BExpr) : (a * b).eval x y = a.eval x y * b.eval x y := rfl
private theorem eval_const (x y k : Int) : (BExpr.const k).eval x y = k := rfl
private theorem eval_varX (x y : Int) : BExpr.varX.eval x y = x := rfl
private theorem eval_varY (x y : Int) : BExpr.varY.eval x y = y := rfl
private theorem natCast_2 : ((2 : Nat) : Int) = 2 := rfl
private theorem natCast_3 : ((3 : Nat) : Int) = 3 := rfl
private theorem natCast_4 : ((4 : Nat) : Int) = 4 := rfl

abbrev BTerm := Int × Nat × Nat
abbrev BPoly := List BTerm

def powInt (z : Int) : Nat → Int
  | 0 => 1
  | n + 1 => powInt z n * z

theorem powInt_add (z : Int) (a b : Nat) : powInt z (a + b) = powInt z a * powInt z b := by
  induction b with
  | zero => simp [powInt]
  | succ k ih =>
      have hsucc : a + (k + 1) = (a + k) + 1 := Nat.add_assoc a k 1
      rw [hsucc, powInt, powInt, ih, Int.mul_assoc]

def BTerm.eval (x y : Int) (t : BTerm) : Int :=
  t.1 * powInt x t.2.1 * powInt y t.2.2

def BPoly.eval (x y : Int) : BPoly → Int
  | [] => 0
  | t :: ts => t.eval x y + BPoly.eval x y ts

def keyLt (a b : Nat × Nat) : Bool :=
  a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)

def insertTerm (c : Int) (k : Nat × Nat) : BPoly → BPoly
  | [] => if c == 0 then [] else [(c, k)]
  | (c', k') :: ts =>
      if k == k' then
        let nc := c + c'
        if nc == 0 then ts else (nc, k') :: ts
      else if keyLt k k' then
        if c == 0 then (c', k') :: ts else (c, k) :: (c', k') :: ts
      else
        (c', k') :: insertTerm c k ts

theorem insertTerm_eval (x y : Int) (c : Int) (k : Nat × Nat) (p : BPoly) :
    BPoly.eval x y (insertTerm c k p) = c * powInt x k.1 * powInt y k.2 + BPoly.eval x y p := by
  induction p with
  | nil =>
      unfold insertTerm
      cases hc : (c == 0) with
      | true =>
          have hcz : c = 0 := beq_iff_eq.mp hc
          simp [hcz, BPoly.eval]
      | false =>
          simp [BPoly.eval, BTerm.eval]
  | cons hd tl ih =>
      rcases hd with ⟨c', k'⟩
      unfold insertTerm
      cases hk : (k == k') with
      | true =>
          have hkeq : k = k' := beq_iff_eq.mp hk
          subst hkeq
          simp only [↓reduceIte]
          cases hsum : ((c + c') == 0) with
          | true =>
              have hsz : c + c' = 0 := beq_iff_eq.mp hsum
              simp only [↓reduceIte, BPoly.eval, BTerm.eval]
              have hmul : (c + c') * powInt x k.1 * powInt y k.2 =
                  c * powInt x k.1 * powInt y k.2 + c' * powInt x k.1 * powInt y k.2 := by
                simp only [Int.add_mul]
              rw [hsz, Int.zero_mul, Int.zero_mul] at hmul
              omega
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, BPoly.eval, BTerm.eval]
              have hmul : (c + c') * powInt x k.1 * powInt y k.2 =
                  c * powInt x k.1 * powInt y k.2 + c' * powInt x k.1 * powInt y k.2 := by
                simp only [Int.add_mul]
              omega
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases hlt : keyLt k k' with
          | true =>
              simp only [↓reduceIte]
              cases hc : (c == 0) with
              | true =>
                  have hcz : c = 0 := beq_iff_eq.mp hc
                  simp [hcz, BPoly.eval]
              | false =>
                  simp [BPoly.eval, BTerm.eval]
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, BPoly.eval, ih]
              omega

def addPoly (p q : BPoly) : BPoly :=
  p.foldl (fun acc t => insertTerm t.1 t.2 acc) q

theorem addPoly_eval (x y : Int) (p q : BPoly) :
    BPoly.eval x y (addPoly p q) = BPoly.eval x y p + BPoly.eval x y q := by
  unfold addPoly
  induction p generalizing q with
  | nil => simp [BPoly.eval]
  | cons hd tl ih =>
      simp only [List.foldl_cons, ih, insertTerm_eval, BPoly.eval, BTerm.eval]
      omega

def negPoly (p : BPoly) : BPoly :=
  p.map (fun t => (-t.1, t.2))

theorem negPoly_eval (x y : Int) (p : BPoly) :
    BPoly.eval x y (negPoly p) = -(BPoly.eval x y p) := by
  induction p with
  | nil => simp [negPoly, BPoly.eval]
  | cons hd tl ih =>
      simp only [negPoly, List.map_cons, BPoly.eval, BTerm.eval, Int.neg_mul]
      change -(hd.1 * powInt x hd.2.1 * powInt y hd.2.2) + BPoly.eval x y (negPoly tl) = _
      rw [ih]
      omega

def mulTermPoly (t : BTerm) (q : BPoly) : BPoly :=
  q.foldl (fun acc u => insertTerm (t.1 * u.1) (t.2.1 + u.2.1, t.2.2 + u.2.2) acc) []

theorem mulTermPoly_eval_aux (x y : Int) (t : BTerm) (q acc : BPoly) :
    BPoly.eval x y (q.foldl (fun a u => insertTerm (t.1 * u.1) (t.2.1 + u.2.1, t.2.2 + u.2.2) a) acc) =
    t.eval x y * BPoly.eval x y q + BPoly.eval x y acc := by
  induction q generalizing acc with
  | nil => simp [BPoly.eval]
  | cons u us ih =>
      simp only [List.foldl_cons, ih, insertTerm_eval, BPoly.eval, BTerm.eval, powInt_add]
      have hterm : t.1 * u.1 * (powInt x t.2.1 * powInt x u.2.1) * (powInt y t.2.2 * powInt y u.2.2) =
          (t.1 * powInt x t.2.1 * powInt y t.2.2) * (u.1 * powInt x u.2.1 * powInt y u.2.2) := by
        calc t.1 * u.1 * (powInt x t.2.1 * powInt x u.2.1) * (powInt y t.2.2 * powInt y u.2.2)
            = ((t.1 * powInt x t.2.1) * (u.1 * powInt x u.2.1)) * (powInt y t.2.2 * powInt y u.2.2) := by
                congr 1
                rw [Int.mul_assoc t.1 u.1, ← Int.mul_assoc u.1 (powInt x t.2.1),
                    Int.mul_comm u.1 (powInt x t.2.1), Int.mul_assoc (powInt x t.2.1) u.1,
                    ← Int.mul_assoc t.1 (powInt x t.2.1)]
          _ = (t.1 * powInt x t.2.1 * powInt y t.2.2) * (u.1 * powInt x u.2.1 * powInt y u.2.2) := by
                rw [Int.mul_assoc (t.1 * powInt x t.2.1) (u.1 * powInt x u.2.1),
                    ← Int.mul_assoc (u.1 * powInt x u.2.1) (powInt y t.2.2),
                    Int.mul_comm (u.1 * powInt x u.2.1) (powInt y t.2.2),
                    Int.mul_assoc (powInt y t.2.2) (u.1 * powInt x u.2.1),
                    ← Int.mul_assoc (t.1 * powInt x t.2.1) (powInt y t.2.2)]
      rw [hterm, Int.mul_add]
      omega

theorem mulTermPoly_eval (x y : Int) (t : BTerm) (q : BPoly) :
    BPoly.eval x y (mulTermPoly t q) = t.eval x y * BPoly.eval x y q := by
  unfold mulTermPoly
  rw [mulTermPoly_eval_aux]
  simp [BPoly.eval]

def mulPoly (p q : BPoly) : BPoly :=
  p.foldl (fun acc t => addPoly (mulTermPoly t q) acc) []

theorem mulPoly_eval_aux (x y : Int) (p q acc : BPoly) :
    BPoly.eval x y (p.foldl (fun a t => addPoly (mulTermPoly t q) a) acc) =
    BPoly.eval x y p * BPoly.eval x y q + BPoly.eval x y acc := by
  induction p generalizing acc with
  | nil => simp [BPoly.eval]
  | cons t ts ih =>
      rw [List.foldl_cons, ih, addPoly_eval, mulTermPoly_eval, BPoly.eval, Int.add_mul]
      omega

theorem mulPoly_eval (x y : Int) (p q : BPoly) :
    BPoly.eval x y (mulPoly p q) = BPoly.eval x y p * BPoly.eval x y q := by
  unfold mulPoly
  rw [mulPoly_eval_aux]
  simp [BPoly.eval]

def BExpr.norm : BExpr → BPoly
  | .const c => if c == 0 then [] else [(c, (0, 0))]
  | .varX => [(1, (1, 0))]
  | .varY => [(1, (0, 1))]
  | .add a b => addPoly a.norm b.norm
  | .sub a b => addPoly a.norm (negPoly b.norm)
  | .mul a b => mulPoly a.norm b.norm
  | .neg a => negPoly a.norm

theorem BExpr.norm_eval (x y : Int) (e : BExpr) :
    BPoly.eval x y e.norm = e.eval x y := by
  induction e with
  | const c =>
      unfold BExpr.norm BExpr.eval
      cases hc : (c == 0) with
      | true =>
          have hcz : c = 0 := beq_iff_eq.mp hc
          simp [hcz, BPoly.eval]
      | false =>
          simp [BPoly.eval, BTerm.eval, powInt]
  | varX => simp [BExpr.norm, BExpr.eval, BPoly.eval, BTerm.eval, powInt]
  | varY => simp [BExpr.norm, BExpr.eval, BPoly.eval, BTerm.eval, powInt]
  | add a b iha ihb =>
      simp [BExpr.norm, BExpr.eval, addPoly_eval, iha, ihb]
  | sub a b iha ihb =>
      simp [BExpr.norm, BExpr.eval, addPoly_eval, negPoly_eval, iha, ihb]; omega
  | mul a b iha ihb =>
      simp [BExpr.norm, BExpr.eval, mulPoly_eval, iha, ihb]
  | neg a iha =>
      simp [BExpr.norm, BExpr.eval, negPoly_eval, iha]

theorem bexpr_eq_of_norm (x y : Int) (e1 e2 : BExpr) (h : e1.norm = e2.norm) :
    e1.eval x y = e2.eval x y := by
  rw [← BExpr.norm_eval x y e1, ← BExpr.norm_eval x y e2, h]

def allCoeffNonneg : BPoly → Bool
  | [] => true
  | t :: ts => decide (0 ≤ t.1) && allCoeffNonneg ts

theorem powInt_nonneg (z : Int) (hz : 0 ≤ z) : ∀ n : Nat, 0 ≤ powInt z n
  | 0 => by simp [powInt]
  | n + 1 => Int.mul_nonneg (powInt_nonneg z hz n) hz

theorem bpoly_eval_nonneg_of_allCoeffNonneg (x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∀ p : BPoly, allCoeffNonneg p = true → 0 ≤ BPoly.eval x y p
  | [], _ => by simp [BPoly.eval]
  | t :: ts, h => by
      simp only [allCoeffNonneg, Bool.and_eq_true, decide_eq_true_eq] at h
      have hterm : 0 ≤ t.eval x y := by
        unfold BTerm.eval
        exact Int.mul_nonneg (Int.mul_nonneg h.1 (powInt_nonneg x hx t.2.1)) (powInt_nonneg y hy t.2.2)
      have hrest := bpoly_eval_nonneg_of_allCoeffNonneg x y hx hy ts h.2
      simp only [BPoly.eval]
      omega

theorem bexpr_nonneg_of_norm (x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) (e : BExpr)
    (h : allCoeffNonneg e.norm = true) : 0 ≤ e.eval x y := by
  rw [← BExpr.norm_eval x y e]
  exact bpoly_eval_nonneg_of_allCoeffNonneg x y hx hy e.norm h

private abbrev c (n : Int) : BExpr := .const n
private abbrev X : BExpr := .varX
private abbrev Y : BExpr := .varY

private theorem nat_le_of_int_le {a b : Nat} (h : (a : Int) ≤ (b : Int)) : a ≤ b :=
  Int.ofNat_le.mp h

private theorem nat_lt_of_int_lt {a b : Nat} (h : (a : Int) < (b : Int)) : a < b :=
  Int.ofNat_lt.mp h

private theorem nat_eq_of_int_eq {a b : Nat} (h : (a : Int) = (b : Int)) : a = b :=
  Int.ofNat.inj h

private theorem int_mul_self_nonneg (x : Int) : 0 ≤ x * x := by
  if h : 0 ≤ x then
    exact Int.mul_nonneg h h
  else
    have hn : 0 ≤ -x := by omega
    have hsq : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    rw [← hsq]
    exact Int.mul_nonneg hn hn

-- ============================================================================
-- Section 1: Theorem 1 — q-Adic Dichotomy & Refutation of the Poisson 1/e Law
-- ============================================================================

/-- (1) Exact q-adic integrality contradiction: if `q ∤ j`, then `q^(k+1) * a ≠ j * q^k`. -/
theorem q_adic_val_contradiction (q j k a : Nat) (hq : 2 ≤ q) (hndiv : j % q ≠ 0) :
    q ^ (k + 1) * a ≠ j * q ^ k := by
  intro h
  have hqk_pos : 0 < q ^ k := pow_pos_of_ge_two q hq k
  have hrew : (q * a) * q ^ k = j * q ^ k := by
    calc (q * a) * q ^ k = (q ^ k * q) * a := by
          rw [Nat.mul_assoc, Nat.mul_comm a (q ^ k), ← Nat.mul_assoc, Nat.mul_comm q (q ^ k)]
      _ = q ^ (k + 1) * a := by rw [Nat.pow_succ]
      _ = j * q ^ k := h
  have hqa : q * a = j := Nat.eq_of_mul_eq_mul_right hqk_pos hrew
  have hmod : j % q = 0 := by
    rw [← hqa, Nat.mul_mod_right]
  exact hndiv hmod

/-- (2) Constructive Weierstrass product lower-bound step:
    `(B - A)*(Q - P) ≥ B*Q - (A*Q + B*P)`. -/
theorem weierstrass_step_nat (A B P Q : Nat) (hB : 0 < B) (hQ : 0 < Q)
    (h1 : A * Q + B * P ≤ B * Q) :
    (B - A) * (Q - P) ≥ B * Q - (A * Q + B * P) := by
  have hA : A ≤ B := by
    by_cases hle : A ≤ B
    · exact hle
    · have hgt : B + 1 ≤ A := by omega
      have : (B + 1) * Q ≤ A * Q := Nat.mul_le_mul_right Q hgt
      have : B * Q + Q ≤ A * Q := by simpa [Nat.add_mul] using this
      omega
  have hP : P ≤ Q := by
    by_cases hle : P ≤ Q
    · exact hle
    · have hgt : Q + 1 ≤ P := by omega
      have : B * (Q + 1) ≤ B * P := Nat.mul_le_mul_left B hgt
      have : B * Q + B ≤ B * P := by simpa [Nat.mul_add] using this
      omega
  apply nat_le_of_int_le
  simp only [Int.natCast_sub h1, Int.natCast_mul, Int.natCast_sub hA, Int.natCast_sub hP,
      Int.natCast_add]
  have hId : ((B : Int) - A) * ((Q : Int) - P) =
      (B : Int) * Q - ((A : Int) * Q + (B : Int) * P) + (A : Int) * P := by
    simp only [Int.mul_sub, Int.sub_mul]
    omega
  rw [hId]
  have hAP : (0 : Int) ≤ (A : Int) * (P : Int) :=
    Int.mul_nonneg (Int.natCast_nonneg A) (Int.natCast_nonneg P)
  omega

/-- (3) Exact finite-product lower bound for `c_q(d, 0) = ∏_{i=1}^d (1 - q^{-i})`. -/
def cNum (q : Nat) : Nat → Nat
  | 0 => 1
  | d + 1 => cNum q d * (q ^ (d + 1) - 1)

def cDen (q : Nat) : Nat → Nat
  | 0 => 1
  | d + 1 => cDen q d * q ^ (d + 1)

theorem cDen_pos (q : Nat) (hq : 2 ≤ q) : ∀ d : Nat, 0 < cDen q d
  | 0 => by simp [cDen]
  | d + 1 => Nat.mul_pos (cDen_pos q hq d) (pow_pos_of_ge_two q hq (d + 1))

private theorem cq_step_aux (q M : Nat) (hq : 3 ≤ q) (hM : 1 ≤ M) :
    (M * q) * ((q - 2) * (M * q) + 1) ≤ ((q - 2) * M + 1) * ((M * q - 1) * q) := by
  have hMq : 1 ≤ M * q := Nat.mul_pos hM (by omega)
  apply nat_le_of_int_le
  simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_sub (by omega : 2 ≤ q),
      Int.natCast_sub hMq, Int.natCast_one, natCast_2]
  let Q : BExpr := X + c 3
  let ME : BExpr := Y + c 1
  let eDiff : BExpr :=
    ((Q - c 2) * ME + c 1) * ((ME * Q - c 1) * Q) -
    (ME * Q) * ((Q - c 2) * (ME * Q) + c 1)
  have hpos : 0 ≤ eDiff.eval ((q : Int) - 3) ((M : Int) - 1) :=
    bexpr_nonneg_of_norm _ _ (by omega) (by omega) eDiff (by decide)
  have h1 : (q : Int) - 3 + 3 = (q : Int) := by omega
  have h2 : (M : Int) - 1 + 1 = (M : Int) := by omega
  simp only [eDiff, Q, ME, c, X, Y, eval_add, eval_sub, eval_mul, eval_const, eval_varX, eval_varY, h1, h2] at hpos
  omega

theorem cq_d0_strict_lower_bound (q : Nat) (hq : 3 ≤ q) :
    ∀ d : Nat, cNum q d * ((q - 1) * q ^ d) ≥ cDen q d * ((q - 2) * q ^ d + 1) := by
  intro d
  induction d with
  | zero =>
      simp only [cNum, cDen, Nat.pow_zero, Nat.mul_one, Nat.one_mul]
      omega
  | succ m ih =>
      have hqm : 1 ≤ q ^ m := pow_pos_of_ge_two q (by omega) m
      simp only [cNum, cDen]
      have hmul := Nat.mul_le_mul_right ((q ^ (m + 1) - 1) * q) ih
      have hLHS : cNum q m * (q ^ (m + 1) - 1) * ((q - 1) * q ^ (m + 1)) =
          cNum q m * ((q - 1) * q ^ m) * ((q ^ (m + 1) - 1) * q) := by
        rw [Nat.pow_succ q m]
        ac_rfl
      rw [hLHS]
      have hStep : q ^ (m + 1) * ((q - 2) * q ^ (m + 1) + 1) ≤
          ((q - 2) * q ^ m + 1) * ((q ^ (m + 1) - 1) * q) := by
        rw [Nat.pow_succ q m]
        exact cq_step_aux q (q ^ m) hq hqm
      calc cDen q m * q ^ (m + 1) * ((q - 2) * q ^ (m + 1) + 1)
          = cDen q m * (q ^ (m + 1) * ((q - 2) * q ^ (m + 1) + 1)) := Nat.mul_assoc _ _ _
        _ ≤ cDen q m * (((q - 2) * q ^ m + 1) * ((q ^ (m + 1) - 1) * q)) :=
            Nat.mul_le_mul_left _ hStep
        _ = cDen q m * ((q - 2) * q ^ m + 1) * ((q ^ (m + 1) - 1) * q) := (Nat.mul_assoc _ _ _).symm
        _ ≤ cNum q m * ((q - 1) * q ^ m) * ((q ^ (m + 1) - 1) * q) := hmul

/-- (4) Strict corollary of Theorem 1: for EVERY `q ≥ 3` and EVERY `d ≥ 1`,
    `c_q(d, 0) > (q - 2)/(q - 1) ≥ 1/2 > 4/9`, refuting the Poisson `1/e` law globally! -/
private theorem nat_lt_of_mul_lt_mul_right_c {a b c : Nat} (h : a * c < b * c) : a < b := by
  if hlt : a < b then
    exact hlt
  else
    have hge : b ≤ a := by omega
    have hmul : b * c ≤ a * c := Nat.mul_le_mul_right c hge
    omega

theorem cq_d0_beats_half_and_four_ninths (q d : Nat) (hq : 3 ≤ q) :
    cNum q d * (q - 1) > cDen q d * (q - 2) ∧
    2 * cNum q d > cDen q d ∧
    9 * cNum q d > 4 * cDen q d := by
  have h1 := cq_d0_strict_lower_bound q hq d
  have hden_pos : 0 < cDen q d := cDen_pos q (by omega) d
  have hstrict : cDen q d * (q - 2) * q ^ d < cNum q d * (q - 1) * q ^ d := by
    have hlt : cDen q d * ((q - 2) * q ^ d) < cDen q d * ((q - 2) * q ^ d + 1) :=
      Nat.mul_lt_mul_of_pos_left (by omega) hden_pos
    have hrew1 : cDen q d * (q - 2) * q ^ d = cDen q d * ((q - 2) * q ^ d) := Nat.mul_assoc _ _ _
    have hrew2 : cNum q d * (q - 1) * q ^ d = cNum q d * ((q - 1) * q ^ d) := Nat.mul_assoc _ _ _
    rw [hrew1, hrew2]
    exact Nat.lt_of_lt_of_le hlt h1
  have hmain : cDen q d * (q - 2) < cNum q d * (q - 1) :=
    nat_lt_of_mul_lt_mul_right_c hstrict
  have hhalf : cDen q d < 2 * cNum q d := by
    have h2 : cDen q d * (q - 1) ≤ cDen q d * (2 * (q - 2)) :=
      Nat.mul_le_mul_left _ (by omega)
    have h3 : cDen q d * (2 * (q - 2)) < 2 * cNum q d * (q - 1) := by
      have htmp := Nat.mul_lt_mul_of_pos_left hmain (by omega : 0 < 2)
      have hr1 : 2 * (cDen q d * (q - 2)) = cDen q d * (2 * (q - 2)) := by ac_rfl
      have hr2 : 2 * (cNum q d * (q - 1)) = 2 * cNum q d * (q - 1) := by ac_rfl
      rw [hr1, hr2] at htmp
      exact htmp
    exact nat_lt_of_mul_lt_mul_right_c (Nat.lt_of_le_of_lt h2 h3)
  have h49 : 4 * cDen q d < 9 * cNum q d := by omega
  exact ⟨hmain, hhalf, h49⟩

-- ============================================================================
-- Section 2: Theorem 2 — Dual Bose-Burton Hyperplane Theorem & Coprime Ceiling
-- ============================================================================

/-- (5) Exact incidence identity cleared of `(q - 1)`:
    `(q^c - 1) - q * (q^(c-1) - 1) = q - 1` for all `q ≥ 2, c ≥ 1`. -/
theorem dual_incidence_theta_identity (q c : Nat) (hq : 2 ≤ q) (hc : 1 ≤ c) :
    (q ^ c - 1) + q = q * (q ^ (c - 1) - 1) + (q - 1) + q := by
  have h1 : 1 ≤ q ^ (c - 1) := pow_pos_of_ge_two q hq (c - 1)
  have hpow : q ^ c = q * q ^ (c - 1) := by
    cases c with
    | zero => omega
    | succ m => simp only [Nat.add_sub_cancel, Nat.pow_succ, Nat.mul_comm]
  rw [hpow]
  have h2 : 1 ≤ q * q ^ (c - 1) := Nat.mul_pos (by omega) h1
  apply nat_eq_of_int_eq
  simp only [Int.natCast_add, Int.natCast_sub h2, Int.natCast_mul, Int.natCast_sub h1,
      Int.natCast_sub (by omega : 1 ≤ q), Int.natCast_one, Int.mul_sub, Int.mul_one]
  omega

/-- (6) Exact projective difference identity cleared of `(q - 1)`:
    `(q^c - 1) - (q^(c-1) - 1) = (q - 1) * q^(c-1)`. -/
theorem dual_incidence_theta_diff (q c : Nat) (hq : 2 ≤ q) (hc : 1 ≤ c) :
    (q ^ c - 1) - (q ^ (c - 1) - 1) = (q - 1) * q ^ (c - 1) := by
  have h1 : 1 ≤ q ^ (c - 1) := pow_pos_of_ge_two q hq (c - 1)
  have hpow : q ^ c = q * q ^ (c - 1) := by
    cases c with
    | zero => omega
    | succ m => simp only [Nat.add_sub_cancel, Nat.pow_succ, Nat.mul_comm]
  rw [hpow]
  have h2 : 1 ≤ q * q ^ (c - 1) := Nat.mul_pos (by omega) h1
  have hle : q ^ (c - 1) - 1 ≤ q * q ^ (c - 1) - 1 := by
    have : 1 * q ^ (c - 1) ≤ q * q ^ (c - 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  apply nat_eq_of_int_eq
  simp only [Int.natCast_sub hle, Int.natCast_sub h2, Int.natCast_sub h1, Int.natCast_mul,
      Int.natCast_sub (by omega : 1 ≤ q), Int.natCast_one, Int.sub_mul, Int.one_mul]
  omega

/-- (7) Dual Bose-Burton subtraction:
    `|PG(d-k, q)| - 1 = q * |PG(d-k-1, q)|`, cleared of `(q - 1)`. -/
theorem dual_bose_burton_minus_one (q h : Nat) (hq : 2 ≤ q) (_hh : 1 ≤ h) :
    (q ^ (h + 1) - 1) - (q - 1) = q * (q ^ h - 1) := by
  have h1 : 1 ≤ q ^ h := pow_pos_of_ge_two q hq h
  rw [Nat.pow_succ]
  have h2 : q ≤ q ^ h * q := by
    have := Nat.mul_le_mul_right q h1
    simpa using this
  apply nat_eq_of_int_eq
  simp only [Int.natCast_sub (by omega : q - 1 ≤ q ^ h * q - 1),
      Int.natCast_sub (by omega : 1 ≤ q ^ h * q),
      Int.natCast_sub (by omega : 1 ≤ q),
      Int.natCast_mul, Int.natCast_sub h1, Int.natCast_one, Int.mul_sub, Int.mul_one]
  have hcomm : ((q ^ h : Nat) : Int) * (q : Int) = (q : Int) * ((q ^ h : Nat) : Int) := Int.mul_comm _ _
  omega

/-- (8) Exact affine-plane line statistics fraction: `1 - (q - 1)/(q^2 - 1) = q / (q + 1)`. -/
theorem affine_plane_exact_fraction (q : Nat) (hq : 2 ≤ q) :
    ((q * q - 1) - (q - 1)) * (q + 1) = q * (q * q - 1) := by
  have hq2 : q ≤ q * q := by
    have := Nat.mul_le_mul_left q hq
    omega
  apply nat_eq_of_int_eq
  simp only [Int.natCast_mul, Int.natCast_sub (by omega : q - 1 ≤ q * q - 1),
      Int.natCast_sub (by omega : 1 ≤ q * q), Int.natCast_sub (by omega : 1 ≤ q),
      Int.natCast_add, Int.natCast_one]
  let e1 : BExpr := ((X * X - c 1) - (X - c 1)) * (X + c 1)
  let e2 : BExpr := X * (X * X - c 1)
  exact bexpr_eq_of_norm (q : Int) 0 e1 e2 (by decide)

/-- (9) Strict coprime ceiling bound: `(q^d - 1)/(q^(d+1) - 1) < 1/q`. -/
theorem coprime_ceiling_strict_lt (q d : Nat) (hq : 2 ≤ q) (_hd : 1 ≤ d) :
    q * (q ^ d - 1) < q ^ (d + 1) - 1 := by
  have h1 : 1 ≤ q ^ d := pow_pos_of_ge_two q hq d
  rw [Nat.pow_succ]
  have h2 : 1 ≤ q ^ d * q := Nat.mul_pos h1 (by omega)
  apply nat_lt_of_int_lt
  simp only [Int.natCast_mul, Int.natCast_sub h1, Int.natCast_sub h2, Int.natCast_one,
      Int.mul_sub, Int.mul_one]
  have hcomm : (q : Int) * ((q ^ d : Nat) : Int) = ((q ^ d : Nat) : Int) * (q : Int) := Int.mul_comm _ _
  omega

-- ============================================================================
-- Section 3: Theorem 3 — Exact Finite-n Ternary Line Statistics & Stability
-- ============================================================================

/-- (10) Exact finite-n cancellation in `F_3^n` (cancels ALL lower-order `1/(N-1)` terms):
    `3*p*(N - 1) - 6*p*(p - 1) - 3*p = 3*p*(N - 2*p)`. -/
theorem f3_finite_n_cancellation (p N : Int) :
    3 * p * (N - 1) - 6 * p * (p - 1) - 3 * p = 3 * p * (N - 2 * p) := by
  let e1 : BExpr := c 3 * X * (Y - c 1) - c 6 * X * (X - c 1) - c 3 * X
  let e2 : BExpr := c 3 * X * (Y - c 2 * X)
  exact bexpr_eq_of_norm p N e1 e2 (by decide)

/-- (11) Outer density regime (`α ≤ 1/3` or `α ≥ 2/3`):
    `2*N^2 - 9*p*(N - p) = (N - 3*p)*(2*N - 3*p) ≥ 0`. -/
theorem f3_outer_density_identity (p N : Int) :
    2 * N * N - 9 * p * (N - p) = (N - 3 * p) * (2 * N - 3 * p) := by
  let e1 : BExpr := c 2 * Y * Y - c 9 * X * (Y - X)
  let e2 : BExpr := (Y - c 3 * X) * (c 2 * Y - c 3 * X)
  exact bexpr_eq_of_norm p N e1 e2 (by decide)

theorem f3_outer_density_nonneg (p N : Int) (hN : 0 ≤ N) (h : 3 * p ≤ N ∨ 2 * N ≤ 3 * p) :
    0 ≤ 2 * N * N - 9 * p * (N - p) := by
  rw [f3_outer_density_identity]
  cases h with
  | inl h1 =>
      exact Int.mul_nonneg (by omega) (by omega)
  | inr h1 =>
      have hneg : (N - 3 * p) * (2 * N - 3 * p) = (3 * p - N) * (3 * p - 2 * N) := by
        let e1 : BExpr := (Y - c 3 * X) * (c 2 * Y - c 3 * X)
        let e2 : BExpr := (c 3 * X - Y) * (c 3 * X - c 2 * Y)
        exact bexpr_eq_of_norm p N e1 e2 (by decide)
      rw [hneg]
      exact Int.mul_nonneg (by omega) (by omega)

/-- (12) Exact positivity identity for `RHS(α) = 2/3 - 3α + 6α^2 - 3α^3` on `[1/3, 2/3]`:
    `3*(2*N^3 - 9*p*N^2 + 18*p^2*N - 9*p^3) = 2*N^3 + (3*p - N)^2 * (4*N - 3*p)`. -/
theorem f3_rhs_positivity_identity (p N : Int) :
    3 * (2 * N * N * N - 9 * p * N * N + 18 * p * p * N - 9 * p * p * p) =
    2 * N * N * N + (3 * p - N) * (3 * p - N) * (4 * N - 3 * p) := by
  let e1 : BExpr := c 3 * (c 2 * Y * Y * Y - c 9 * X * Y * Y + c 18 * X * X * Y - c 9 * X * X * X)
  let e2 : BExpr := c 2 * Y * Y * Y + (c 3 * X - Y) * (c 3 * X - Y) * (c 4 * Y - c 3 * X)
  exact bexpr_eq_of_norm p N e1 e2 (by decide)

/-- (13) Exact two-sided bounds `2/9 ≤ RHS(α) ≤ 4/9` on `[1/3, 2/3]`. -/
theorem f3_rhs_bounds_on_mid (p N : Int) (hlo : N ≤ 3 * p) (hhi : 3 * p ≤ 2 * N) :
    2 * N * N * N ≤ 3 * (2 * N * N * N - 9 * p * N * N + 18 * p * p * N - 9 * p * p * p) ∧
    3 * (2 * N * N * N - 9 * p * N * N + 18 * p * p * N - 9 * p * p * p) ≤ 4 * N * N * N := by
  constructor
  · rw [f3_rhs_positivity_identity]
    have hsq : 0 ≤ (3 * p - N) * (3 * p - N) := int_mul_self_nonneg _
    have hlin : 0 ≤ 4 * N - 3 * p := by omega
    have hprod := Int.mul_nonneg hsq hlin
    omega
  · let N_e : BExpr := X + Y
    let P3_e : BExpr := c 2 * X + Y
    let R27 : BExpr :=
      c 54 * N_e * N_e * N_e - c 81 * P3_e * N_e * N_e +
      c 54 * P3_e * P3_e * N_e - c 9 * P3_e * P3_e * P3_e
    let eGap : BExpr := c 36 * N_e * N_e * N_e - R27
    have hpos : 0 ≤ eGap.eval (3 * p - N) (2 * N - 3 * p) :=
      bexpr_nonneg_of_norm _ _ (by omega) (by omega) eGap (by decide)
    have hEq : 9 * (4 * N * N * N - 3 * (2 * N * N * N - 9 * p * N * N + 18 * p * p * N - 9 * p * p * p)) =
        eGap.eval (3 * p - N) (2 * N - 3 * p) := by
      let eL : BExpr := c 9 * (c 4 * Y * Y * Y - c 3 * (c 2 * Y * Y * Y - c 9 * X * Y * Y + c 18 * X * X * Y - c 9 * X * X * X))
      let N_s : BExpr := (c 3 * X - Y) + (c 2 * Y - c 3 * X)
      let P3_s : BExpr := c 2 * (c 3 * X - Y) + (c 2 * Y - c 3 * X)
      let eR : BExpr := c 36 * N_s * N_s * N_s -
        (c 54 * N_s * N_s * N_s - c 81 * P3_s * N_s * N_s +
         c 54 * P3_s * P3_s * N_s - c 9 * P3_s * P3_s * P3_s)
      exact bexpr_eq_of_norm p N eL eR (by decide)
    omega

/-- (14) MASTER FOURIER IDENTITY FOR THEOREM 3:
    `3*(RHS^2 - LHS^2) = (3*p - N)^2 * (4*N^4 + N*(2*N - 3*p)^3)`. -/
theorem f3_master_fourier_identity (p N : Int) :
    3 * ((2 * N * N * N - 9 * p * N * N + 18 * p * p * N - 9 * p * p * p) *
         (2 * N * N * N - 9 * p * N * N + 18 * p * p * N - 9 * p * p * p) -
         27 * p * p * (N - p) * (N - p) * (3 * p * p - 3 * p * N + N * N)) =
    (3 * p - N) * (3 * p - N) *
      (4 * N * N * N * N + N * (2 * N - 3 * p) * (2 * N - 3 * p) * (2 * N - 3 * p)) := by
  let R : BExpr := c 2 * Y * Y * Y - c 9 * X * Y * Y + c 18 * X * X * Y - c 9 * X * X * X
  let L2 : BExpr := c 27 * X * X * (Y - X) * (Y - X) * (c 3 * X * X - c 3 * X * Y + Y * Y)
  let e1 : BExpr := c 3 * (R * R - L2)
  let U : BExpr := c 3 * X - Y
  let V : BExpr := c 2 * Y - c 3 * X
  let e2 : BExpr := U * U * (c 4 * Y * Y * Y * Y + Y * V * V * V)
  exact bexpr_eq_of_norm p N e1 e2 (by decide)

/-- (15) Nonnegativity & quantitative stability bound for Theorem 3 on `[1/3, 2/3]`:
    `3*(RHS^2 - LHS^2) ≥ 4 * N^4 * (3*p - N)^2 ≥ 0`. -/
theorem f3_master_fourier_nonneg_and_stability (p N : Int) (hlo : N ≤ 3 * p) (hhi : 3 * p ≤ 2 * N) :
    3 * ((2 * N * N * N - 9 * p * N * N + 18 * p * p * N - 9 * p * p * p) *
         (2 * N * N * N - 9 * p * N * N + 18 * p * p * N - 9 * p * p * p) -
         27 * p * p * (N - p) * (N - p) * (3 * p * p - 3 * p * N + N * N)) ≥
    4 * N * N * N * N * (3 * p - N) * (3 * p - N) := by
  rw [f3_master_fourier_identity]
  have hN : 0 ≤ N := by omega
  have hV : 0 ≤ 2 * N - 3 * p := by omega
  have hU2 : 0 ≤ (3 * p - N) * (3 * p - N) := int_mul_self_nonneg _
  have hV3 : 0 ≤ (2 * N - 3 * p) * (2 * N - 3 * p) * (2 * N - 3 * p) :=
    Int.mul_nonneg (Int.mul_nonneg hV hV) hV
  have hNV3 : 0 ≤ N * ((2 * N - 3 * p) * (2 * N - 3 * p) * (2 * N - 3 * p)) :=
    Int.mul_nonneg hN hV3
  have htail : 0 ≤ (3 * p - N) * (3 * p - N) *
      (N * (2 * N - 3 * p) * (2 * N - 3 * p) * (2 * N - 3 * p)) := by
    have hassoc : N * (2 * N - 3 * p) * (2 * N - 3 * p) * (2 * N - 3 * p) =
        N * ((2 * N - 3 * p) * (2 * N - 3 * p) * (2 * N - 3 * p)) := by
      rw [Int.mul_assoc N, Int.mul_assoc N]
    rw [hassoc]
    exact Int.mul_nonneg hU2 hNV3
  have hsplit : (3 * p - N) * (3 * p - N) *
      (4 * N * N * N * N + N * (2 * N - 3 * p) * (2 * N - 3 * p) * (2 * N - 3 * p)) =
      4 * N * N * N * N * (3 * p - N) * (3 * p - N) +
      (3 * p - N) * (3 * p - N) * (N * (2 * N - 3 * p) * (2 * N - 3 * p) * (2 * N - 3 * p)) := by
    rw [Int.mul_add]
    congr 1
    ac_rfl
  rw [hsplit]
  omega

/-- (15b) Global stability on outer density intervals `[0, 1/3]` and `[2/3, 1]`:
    Both `(1/3)*(1-3α)*(2-3α)` (on `[0, 1/3]`) and `2/3 - 6α(1-α)^2` (on `[2/3, 1]`)
    dominate `(3/2)*(α - 1/3)^2` globally! -/
theorem f3_global_stability_outer_lo (p N : Int) (hp : 0 ≤ p) (hlo : 3 * p ≤ N) :
    3 * (3 * p - N) * (3 * p - N) ≤ 6 * (N - 3 * p) * (2 * N - 3 * p) := by
  have hid : 6 * (N - 3 * p) * (2 * N - 3 * p) - 3 * (3 * p - N) * (3 * p - N) =
      9 * (N - 3 * p) * (N - p) := by
    let e1 : BExpr := c 6 * (Y - c 3 * X) * (c 2 * Y - c 3 * X) - c 3 * (c 3 * X - Y) * (c 3 * X - Y)
    let e2 : BExpr := c 9 * (Y - c 3 * X) * (Y - X)
    exact bexpr_eq_of_norm p N e1 e2 (by decide)
  have hpos : 0 ≤ 9 * (N - 3 * p) * (N - p) :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
  omega

theorem f3_global_stability_outer_hi (p N : Int) (hlo : 2 * N ≤ 3 * p) (hhi : p ≤ N) :
    (3 * p - N) * (3 * p - N) * N ≤ 4 * N * N * N - 36 * p * (N - p) * (N - p) := by
  have hid : 4 * N * N * N - 36 * p * (N - p) * (N - p) - (3 * p - N) * (3 * p - N) * N =
      3 * (N - p) * (4 * (3 * p - 2 * N) * (3 * p - 2 * N) +
        9 * (3 * p - 2 * N) * (N - p) + 3 * (N - p) * (N - p)) := by
    let U : BExpr := Y - X
    let V : BExpr := c 3 * X - c 2 * Y
    let e1 : BExpr := c 4 * Y * Y * Y - c 36 * X * U * U - (c 3 * X - Y) * (c 3 * X - Y) * Y
    let e2 : BExpr := c 3 * U * (c 4 * V * V + c 9 * V * U + c 3 * U * U)
    exact bexpr_eq_of_norm p N e1 e2 (by decide)
  have hU : 0 ≤ N - p := by omega
  have hV : 0 ≤ 3 * p - 2 * N := by omega
  have h1 : 0 ≤ 4 * (3 * p - 2 * N) * (3 * p - 2 * N) :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) hV) hV
  have h2 : 0 ≤ 9 * (3 * p - 2 * N) * (N - p) :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) hV) hU
  have h3 : 0 ≤ 3 * (N - p) * (N - p) :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) hU) hU
  have htot : 0 ≤ 3 * (N - p) * (4 * (3 * p - 2 * N) * (3 * p - 2 * N) +
      9 * (3 * p - 2 * N) * (N - p) + 3 * (N - p) * (N - p)) :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) hU) (by omega)
  omega

/-- (15c) Exact Case 2 ceiling on `[2/3, 1]`: `6α(1 - α)^2 ≤ 4/9`, i.e., `2/3 - 6α(1-α)^2 ≥ 2/9`. -/
theorem f3_case2_upper_four_ninths (p N : Int) (hlo : 2 * N ≤ 3 * p) (hhi : p ≤ N) :
    54 * p * (N - p) * (N - p) ≤ 4 * N * N * N := by
  have hid : 4 * N * N * N - 54 * p * (N - p) * (N - p) =
      4 * (3 * p - 2 * N) * (3 * p - 2 * N) * (3 * p - 2 * N) +
      36 * (3 * p - 2 * N) * (3 * p - 2 * N) * (N - p) +
      54 * (3 * p - 2 * N) * (N - p) * (N - p) := by
    let U : BExpr := Y - X
    let V : BExpr := c 3 * X - c 2 * Y
    let e1 : BExpr := c 4 * Y * Y * Y - c 54 * X * U * U
    let e2 : BExpr := c 4 * V * V * V + c 36 * V * V * U + c 54 * V * U * U
    exact bexpr_eq_of_norm p N e1 e2 (by decide)
  have hU : 0 ≤ N - p := by omega
  have hV : 0 ≤ 3 * p - 2 * N := by omega
  have h1 : 0 ≤ 4 * (3 * p - 2 * N) * (3 * p - 2 * N) * (3 * p - 2 * N) :=
    Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) hV) hV) hV
  have h2 : 0 ≤ 36 * (3 * p - 2 * N) * (3 * p - 2 * N) * (N - p) :=
    Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) hV) hV) hU
  have h3 : 0 ≤ 54 * (3 * p - 2 * N) * (N - p) * (N - p) :=
    Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) hV) hU) hU
  omega

/-- (16) Sharp `r(L) = 2` extremal polynomial identity for ALL `q ≥ 2` and `2 ≤ m1, m2 ≤ q`:
    `(q^2 + 1)*(m1 + m2) - 2*q*m1*m2 - 2*q = (q - m1)*(q*m2 - 1) + (q - m2)*(q*m1 - 1) ≥ 0`. -/
theorem qary_pair_extremal_identity (q m1 m2 : Int) :
    (q * q + 1) * (m1 + m2) - 2 * q * m1 * m2 - 2 * q =
    (q - m1) * (q * m2 - 1) + (q - m2) * (q * m1 - 1) := by
  simp only [Int.mul_add, Int.add_mul, Int.sub_mul, Int.mul_sub, Int.mul_one, Int.one_mul]
  have h1 : q * q * m1 = q * (q * m1) := Int.mul_assoc _ _ _
  have h2 : q * q * m2 = q * (q * m2) := Int.mul_assoc _ _ _
  have h3 : m1 * (q * m2) = q * m1 * m2 := by
    rw [← Int.mul_assoc, Int.mul_comm m1 q]
  have h4 : m2 * (q * m1) = q * m1 * m2 := by
    rw [← Int.mul_assoc, Int.mul_comm m2 q, Int.mul_assoc, Int.mul_comm m2 m1, ← Int.mul_assoc]
  have h5 : 2 * q * m1 * m2 = q * m1 * m2 + q * m1 * m2 := by
    have : 2 * q = q + q := by omega
    rw [this, Int.add_mul, Int.add_mul]
  omega

theorem qary_pair_extremal_nonneg (q m1 m2 : Int) (hq : 2 ≤ q)
    (hm1_lo : 2 ≤ m1) (hm1_hi : m1 ≤ q) (hm2_lo : 2 ≤ m2) (hm2_hi : m2 ≤ q) :
    0 ≤ (q * q + 1) * (m1 + m2) - 2 * q * m1 * m2 - 2 * q := by
  rw [qary_pair_extremal_identity]
  have hqm1 : 1 ≤ q * m1 := by
    have := Int.mul_le_mul hq hm1_lo (by omega) (by omega)
    omega
  have hqm2 : 1 ≤ q * m2 := by
    have := Int.mul_le_mul hq hm2_lo (by omega) (by omega)
    omega
  have t1 : 0 ≤ (q - m1) * (q * m2 - 1) := Int.mul_nonneg (by omega) (by omega)
  have t2 : 0 ≤ (q - m2) * (q * m1 - 1) := Int.mul_nonneg (by omega) (by omega)
  omega

/-- (17) For every `q ≥ 2`, `γ_q = (q^2 - q + 1)/q^2 ≥ 3/4 > 1/2`, so for all `s ≥ 3`,
    `1 - (s - 1)*γ_q ≤ 0`. -/
theorem qary_gamma_ge_three_quarters (q : Nat) (hq : 2 ≤ q) :
    3 * (q * q) ≤ 4 * (q * q - q + 1) := by
  have hq2 : q ≤ q * q := by
    have := Nat.mul_le_mul_left q hq
    omega
  apply nat_le_of_int_le
  simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_sub hq2, Int.natCast_one, natCast_3, natCast_4]
  have hsq : 0 ≤ ((q : Int) - 2) * ((q : Int) - 2) := int_mul_self_nonneg _
  have hid : (4 * ((q : Int) * q - q + 1) - 3 * ((q : Int) * q)) = ((q : Int) - 2) * ((q : Int) - 2) := by
    let e1 : BExpr := c 4 * (X * X - X + c 1) - c 3 * (X * X)
    let e2 : BExpr := (X - c 2) * (X - c 2)
    exact bexpr_eq_of_norm (q : Int) 0 e1 e2 (by decide)
  omega

theorem qary_bonferroni_s_ge_3 (q s : Nat) (hq : 2 ≤ q) (hs : 3 ≤ s) :
    q * q ≤ (s - 1) * (q * q - q + 1) := by
  have h34 := qary_gamma_ge_three_quarters q hq
  have h2 : 2 * (q * q - q + 1) ≤ (s - 1) * (q * q - q + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  omega

/-- (18) Weighted pair-sum upper bound: if `2 * t ≤ q * W` (`t ≥ 1`), then `2*(t - 1)*W ≤ q*W^2`. -/
theorem qary_pair_sum_bound (q t W : Nat) (ht : 1 ≤ t) (hW : 2 * t ≤ q * W) :
    2 * (t - 1) * W ≤ q * W * W := by
  have h1 : 2 * (t - 1) ≤ q * W := by omega
  have h2 := Nat.mul_le_mul_right W h1
  simpa [Nat.mul_assoc] using h2

private theorem qary_ratio_cross_aux (q A B : Nat) (hq : 2 ≤ q) (hA : 1 ≤ A) (hAB : A < B) :
    (A - 1) * (B * q - 1) < (A * q - 1) * (B - 1) := by
  have hAq : 1 ≤ A * q := Nat.mul_pos hA (by omega)
  have hBq : 1 ≤ B * q := Nat.mul_pos (by omega) (by omega)
  apply nat_lt_of_int_lt
  simp only [Int.natCast_mul, Int.natCast_sub hA, Int.natCast_sub (by omega : 1 ≤ B),
      Int.natCast_sub hAq, Int.natCast_sub hBq, Int.natCast_one]
  have hId : (((A : Int) * q - 1) * ((B : Int) - 1)) -
      (((A : Int) - 1) * ((B : Int) * q - 1)) =
      ((q : Int) - 1) * ((B : Int) - (A : Int)) := by
    simp only [Int.mul_sub, Int.sub_mul, Int.mul_one, Int.one_mul]
    have hcomm : (A : Int) * q * (B : Int) = (A : Int) * ((B : Int) * q) := by
      rw [Int.mul_assoc, Int.mul_comm (q : Int) (B : Int)]
    have hA' : (q : Int) * (A : Int) = (A : Int) * q := Int.mul_comm _ _
    have hB' : (q : Int) * (B : Int) = (B : Int) * q := Int.mul_comm _ _
    omega
  have hpos : (0 : Int) < ((q : Int) - 1) * ((B : Int) - (A : Int)) :=
    Int.mul_pos (by omega) (by omega)
  omega

/-- (19) Strict Gaussian q-binomial inequality `c_2^{(q)}(D, r) < c_1^{(q)}(D, r)^2`. -/
theorem qary_c2_lt_c1_sq (q D r : Nat) (hq : 2 ≤ q) (hr : 1 ≤ r) (hrD : r < D) :
    (q ^ (r - 1) - 1) * (q ^ D - 1) < (q ^ r - 1) * (q ^ (D - 1) - 1) := by
  have hrm1 : 1 ≤ q ^ (r - 1) := pow_pos_of_ge_two q hq (r - 1)
  have hrp : q ^ r = q ^ (r - 1) * q := by
    cases r with
    | zero => omega
    | succ r' => simp [Nat.pow_succ]
  have hDp : q ^ D = q ^ (D - 1) * q := by
    cases D with
    | zero => omega
    | succ D' => simp [Nat.pow_succ]
  have hlt : q ^ (r - 1) < q ^ (D - 1) :=
    pow_lt_pow_right_constructive q hq (by omega)
  rw [hrp, hDp]
  exact qary_ratio_cross_aux q (q ^ (r - 1)) (q ^ (D - 1)) hq hrm1 hlt

/-- (20) Exact q-adic scaling bound `c_1^{(q)}(d+j, j) < q^{-d}`. -/
theorem qary_c1_lt_inv_qd (q d j : Nat) (hq : 2 ≤ q) (hd : 1 ≤ d) (_hj : 1 ≤ j) :
    q ^ d * (q ^ j - 1) < q ^ (d + j) - 1 := by
  have h1 : 1 ≤ q ^ j := pow_pos_of_ge_two q hq j
  have h3 : 2 ≤ q ^ d := pow_ge_two_of_pos q hq d hd
  rw [Nat.pow_add]
  have h2 : 1 ≤ q ^ d * q ^ j := Nat.mul_pos (by omega) h1
  apply nat_lt_of_int_lt
  simp only [Int.natCast_mul, Int.natCast_sub h1, Int.natCast_sub h2, Int.natCast_one,
      Int.mul_sub, Int.mul_one]
  omega

/-- (21) Exact closed-form base case `R_q(1) = 1/q` for `R_q(m) = L_q(m) + q^{-m}*(1 - m*(q-1)*alpha + q*B)`.
    Cleared by `q`: `((q - 1)*alpha - q*B) + (1 - (q - 1)*alpha + q*B) = 1` identically for ALL `q ≥ 2`! -/
theorem qary_R_base_exact (q alpha B : Int) :
    ((q - 1) * alpha - q * B) + (1 - (q - 1) * alpha + q * B) = 1 := by
  omega

/-- (22) Exact closed-form recurrence `R_q(m) = (1/q)*R_q(m-1) + ((q-1)/q)*L_q(m-1)` for ALL `q ≥ 2, m ≥ 2`
    with `R_q(m) = L_q(m) + q^{-m}*(1 - m*(q-1)*alpha + q*B)`. -/
theorem qary_R_recurrence_exact (q Q m alpha B : Int) :
    ((q * Q - 1) * alpha - q * Q * B + (1 - m * (q - 1) * alpha + q * B)) =
    ((Q - 1) * alpha - Q * B + (1 - (m - 1) * (q - 1) * alpha + q * B)) +
    (q - 1) * ((Q - 1) * alpha - Q * B) := by
  have hstep : m * (q - 1) * alpha = (m - 1) * (q - 1) * alpha + (q - 1) * alpha := by
    have : m * (q - 1) = (m - 1) * (q - 1) + (q - 1) := by
      simp only [Int.sub_mul, Int.one_mul]; omega
    rw [this, Int.add_mul]
  rw [hstep]
  simp only [Int.sub_mul, Int.mul_sub, Int.mul_one, Int.one_mul]
  have h1 : q * (Q * B) = q * Q * B := (Int.mul_assoc q Q B).symm
  have h2 : q * (Q * alpha) = q * Q * alpha := (Int.mul_assoc q Q alpha).symm
  omega

/-- (23) Regime 1 endpoint dominance ratio: `q^2 - q + 1 < 2 * q * (q - 1)` for all `q ≥ 2`. -/
theorem qary_regime1_ratio_lt_one (q : Nat) (hq : 2 ≤ q) :
    q * q - q + 1 < 2 * q * (q - 1) := by
  have hq2 : q ≤ q * q := by
    have := Nat.mul_le_mul_left q hq
    omega
  apply nat_lt_of_int_lt
  simp only [Int.natCast_add, Int.natCast_sub hq2, Int.natCast_mul,
      Int.natCast_sub (by omega : 1 ≤ q), Int.natCast_one, natCast_2]
  have hpos : 0 < ((q : Int) - 1) * ((q : Int) - 1) := Int.mul_pos (by omega) (by omega)
  have hid : 2 * (q : Int) * ((q : Int) - 1) - ((q : Int) * (q : Int) - (q : Int) + 1) =
      ((q : Int) - 1) * ((q : Int) - 1) + ((q : Int) - 2) := by
    let e1 : BExpr := c 2 * X * (X - c 1) - (X * X - X + c 1)
    let e2 : BExpr := (X - c 1) * (X - c 1) + (X - c 2)
    exact bexpr_eq_of_norm (q : Int) 0 e1 e2 (by decide)
  omega

/-- (24) Regime 2 parabola floor at BOTH endpoints `u_hi = 1/q` and `u_lo = (q^2 - 1)/q^4`. -/
theorem qary_regime2_parabola_at_uhi (q : Nat) (hq : 2 ≤ q) :
    2 * q * q * (q - 1) + q ^ 2 * (q * q - q + 1) < 2 * q ^ 4 := by
  have hq2 : q ≤ q * q := by
    have := Nat.mul_le_mul_left q hq; omega
  apply nat_lt_of_int_lt
  simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_sub (by omega : 1 ≤ q),
      Int.natCast_sub hq2, Int.natCast_one, natCast_2]
  have hp2 : ((q ^ 2 : Nat) : Int) = (q : Int) * q := by simp [Nat.pow_succ]
  have hp4 : ((q ^ 4 : Nat) : Int) = (q : Int) * q * q * q := by simp [Nat.pow_succ]
  rw [hp2, hp4]
  have hrew : (2 * ((q : Int) * q * q * q) - ((q : Int) * q) * ((q : Int) * q - q + 1)) -
      2 * (q : Int) * q * (q - 1) =
      ((q : Int) * q) * (((q : Int) - 1) * (q - 1) + q) := by
    let e1 : BExpr := c 2 * (X * X * X * X) - (X * X) * (X * X - X + c 1) - c 2 * X * X * (X - c 1)
    let e2 : BExpr := (X * X) * ((X - c 1) * (X - c 1) + X)
    exact bexpr_eq_of_norm (q : Int) 0 e1 e2 (by decide)
  have hpos : (0 : Int) < ((q : Int) * q) * (((q : Int) - 1) * (q - 1) + q) :=
    Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by
      have := Int.mul_nonneg (by omega : (0 : Int) ≤ q - 1) (by omega : (0 : Int) ≤ q - 1)
      omega)
  omega

theorem qary_regime2_parabola_at_ulo (q : Nat) (hq : 2 ≤ q) :
    2 * q ^ 6 * (q - 1) + (q * q - q + 1) * (q * q - 1) * (q * q - 1) <
    2 * q ^ 5 * (q * q - 1) := by
  have hq2 : q ≤ q * q := by
    have := Nat.mul_le_mul_left q hq; omega
  have h1q2 : 1 ≤ q * q := by omega
  apply nat_lt_of_int_lt
  simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_sub (by omega : 1 ≤ q),
      Int.natCast_sub hq2, Int.natCast_sub h1q2, Int.natCast_one, natCast_2]
  have hp5 : ((q ^ 5 : Nat) : Int) = (q : Int) * q * q * q * q := by simp [Nat.pow_succ]
  have hp6 : ((q ^ 6 : Nat) : Int) = (q : Int) * q * q * q * q * q := by simp [Nat.pow_succ]
  rw [hp5, hp6]
  let Q : BExpr := X + c 2
  let eDiff : BExpr :=
    (c 2 * (Q * Q * Q * Q * Q) * (Q * Q - c 1) -
      (c 2 * (Q * Q * Q * Q * Q * Q) * (Q - c 1) +
       (Q * Q - Q + c 1) * (Q * Q - c 1) * (Q * Q - c 1))) - c 1
  have hpos : 0 ≤ eDiff.eval ((q : Int) - 2) 0 :=
    bexpr_nonneg_of_norm _ _ (by omega) (by omega) eDiff (by decide)
  have hqsub : (q : Int) - 2 + 2 = (q : Int) := by omega
  simp only [eDiff, Q, c, X, eval_add, eval_sub, eval_mul, eval_const, eval_varX, hqsub] at hpos
  omega

/-- (25) Exact second-order gap constant identity for ALL prime powers `q ≥ 2`:
    `C_q - 1 / ((q - 1)^2 * (q + 1)) = (q^3 - 2*q + 1) / (2*q*(q - 1)^2*(q + 1))`. -/
theorem qary_gap_leading_coeff_identity (q : Int) :
    (q * q - q + 1) * (q + 1) - 2 * q = q * q * q - 2 * q + 1 := by
  let e1 : BExpr := (X * X - X + c 1) * (X + c 1) - c 2 * X
  let e2 : BExpr := X * X * X - c 2 * X + c 1
  exact bexpr_eq_of_norm q 0 e1 e2 (by decide)

-- ============================================================================
-- Section 5: Theorem 5 — Dimension-(d+2) Closed Form & Uniform d-Monotonicity
-- ============================================================================

/-- (26) Theorem 5(a) Inequality 1 (`ρ_neq^(2) > g_2(W_min)` for ALL `q ≥ 2, d ≥ 2`). -/
theorem thm5_m2_rneq2_gt_g2min (q a : Int) (hq : 2 ≤ q) (ha : q ≤ a) :
    0 < 2 * a * a * q * q * q * q * q * q - 5 * a * a * q * q * q * q * q +
        3 * a * a * q * q * q * q + a * a * q * q - a * a * q +
        2 * a * q * q * q * q * q - 2 * a * q * q * q * q -
        2 * a * q * q * q + 2 * a * q * q +
        q * q * q * q * q - 3 * q * q * q * q + 2 * q * q * q - q * q + 3 * q - 2 := by
  let Q : BExpr := X + c 2
  let A : BExpr := Q + Y
  let e : BExpr :=
    (c 2 * A * A * Q * Q * Q * Q * Q * Q - c 5 * A * A * Q * Q * Q * Q * Q +
     c 3 * A * A * Q * Q * Q * Q + A * A * Q * Q - A * A * Q +
     c 2 * A * Q * Q * Q * Q * Q - c 2 * A * Q * Q * Q * Q -
     c 2 * A * Q * Q * Q + c 2 * A * Q * Q +
     Q * Q * Q * Q * Q - c 3 * Q * Q * Q * Q + c 2 * Q * Q * Q - Q * Q + c 3 * Q - c 2) - c 1
  have hpos : 0 ≤ e.eval (q - 2) (a - q) :=
    bexpr_nonneg_of_norm _ _ (by omega) (by omega) e (by decide)
  have h1 : q - 2 + 2 = q := by omega
  have h2 : q + (a - q) = a := by omega
  simp only [e, A, Q, c, X, Y, eval_add, eval_sub, eval_mul, eval_const, eval_varX, eval_varY, h1, h2] at hpos
  omega

/-- (27) Theorem 5(a) Inequality 2 (`g_2(W_0) > g_2(W_min)` for ALL `q ≥ 2, d ≥ 2`). -/
theorem thm5_m2_g2W0_gt_g2min (q a : Int) (hq : 2 ≤ q) (ha : q ≤ a) :
    0 < a * a * q * q * q * q * q * q - a * a * q * q * q * q * q -
        a * a * q * q * q * q + a * a * q * q + a * a * q - a * a +
        2 * a * q * q * q * q * q - 6 * a * q * q * q * q +
        4 * a * q * q * q + 4 * a * q * q - 6 * a * q + 2 * a := by
  let Q : BExpr := X + c 2
  let A : BExpr := Q + Y
  let e : BExpr :=
    (A * A * Q * Q * Q * Q * Q * Q - A * A * Q * Q * Q * Q * Q -
     A * A * Q * Q * Q * Q + A * A * Q * Q + A * A * Q - A * A +
     c 2 * A * Q * Q * Q * Q * Q - c 6 * A * Q * Q * Q * Q +
     c 4 * A * Q * Q * Q + c 4 * A * Q * Q - c 6 * A * Q + c 2 * A) - c 1
  have hpos : 0 ≤ e.eval (q - 2) (a - q) :=
    bexpr_nonneg_of_norm _ _ (by omega) (by omega) e (by decide)
  have h1 : q - 2 + 2 = q := by omega
  have h2 : q + (a - q) = a := by omega
  simp only [e, A, Q, c, X, Y, eval_add, eval_sub, eval_mul, eval_const, eval_varX, eval_varY, h1, h2] at hpos
  omega

/-- (28) Theorem 5(a) Inequality 3 (`g_1(W_0) > g_2(W_min)` for ALL `q ≥ 2, d ≥ 2`). -/
theorem thm5_m2_g1W0_gt_g2min (q a : Int) (hq : 2 ≤ q) (ha : q ≤ a) :
    0 < a * a * q * q * q * q - 3 * a * a * q * q * q + 2 * a * a * q * q +
        a * a * q - a * a + 2 * a * q * q * q - 2 * a * q * q -
        2 * a * q + 2 * a + q * q * q * q - 3 * q * q * q + 5 * q - 3 := by
  let Q : BExpr := X + c 2
  let A : BExpr := Q + Y
  let e : BExpr :=
    (A * A * Q * Q * Q * Q - c 3 * A * A * Q * Q * Q + c 2 * A * A * Q * Q +
     A * A * Q - A * A + c 2 * A * Q * Q * Q - c 2 * A * Q * Q -
     c 2 * A * Q + c 2 * A + Q * Q * Q * Q - c 3 * Q * Q * Q + c 5 * Q - c 3) - c 1
  have hpos : 0 ≤ e.eval (q - 2) (a - q) :=
    bexpr_nonneg_of_norm _ _ (by omega) (by omega) e (by decide)
  have h1 : q - 2 + 2 = q := by omega
  have h2 : q + (a - q) = a := by omega
  simp only [e, A, Q, c, X, Y, eval_add, eval_sub, eval_mul, eval_const, eval_varX, eval_varY, h1, h2] at hpos
  omega

/-- (29) Theorem 5(a) Inequality 4 (`g_2(W_min) > ρ_eq^(1)` for ALL `q ≥ 2, d ≥ 2`). -/
theorem thm5_m2_g2min_gt_req1 (q a : Int) (hq : 2 ≤ q) (ha : q ≤ a) :
    0 < a * a * q * q * q * q - a * a * q * q * q - a * a * q + a * a -
        2 * a * q * q * q + 2 * a * q * q + 2 * a * q - 2 * a -
        q * q * q * q + 3 * q * q * q - 2 * q * q - q + 1 := by
  let Q : BExpr := X + c 2
  let A : BExpr := Q + Y
  let e : BExpr :=
    (A * A * Q * Q * Q * Q - A * A * Q * Q * Q - A * A * Q + A * A -
     c 2 * A * Q * Q * Q + c 2 * A * Q * Q + c 2 * A * Q - c 2 * A -
     Q * Q * Q * Q + c 3 * Q * Q * Q - c 2 * Q * Q - Q + c 1) - c 1
  have hpos : 0 ≤ e.eval (q - 2) (a - q) :=
    bexpr_nonneg_of_norm _ _ (by omega) (by omega) e (by decide)
  have h1 : q - 2 + 2 = q := by omega
  have h2 : q + (a - q) = a := by omega
  simp only [e, A, Q, c, X, Y, eval_add, eval_sub, eval_mul, eval_const, eval_varX, eval_varY, h1, h2] at hpos
  omega

/-- (30) Uniform `d`-monotonicity 1 for Theorem 5(b):
    `y_min(d) = (q^(d-k) - 1)/(q^(d+m) - 1)` is strictly increasing in `d`. -/
theorem qary_ymin_strictly_increasing_in_d (q d k m : Nat) (hq : 2 ≤ q) (hd : k < d) (hm : 1 ≤ m) :
    (q ^ (d - k) - 1) * (q ^ (d + 1 + m) - 1) <
    (q ^ (d + 1 - k) - 1) * (q ^ (d + m) - 1) := by
  have h1 : 1 ≤ q ^ (d - k) := pow_pos_of_ge_two q hq (d - k)
  have hpowA : q ^ (d + 1 - k) = q ^ (d - k) * q := by
    have : d + 1 - k = (d - k) + 1 := by omega
    rw [this, Nat.pow_succ]
  have hpowB : q ^ (d + 1 + m) = q ^ (d + m) * q := by
    have : d + 1 + m = (d + m) + 1 := by omega
    rw [this, Nat.pow_succ]
  have hlt : q ^ (d - k) < q ^ (d + m) :=
    pow_lt_pow_right_constructive q hq (by omega)
  rw [hpowA, hpowB]
  exact qary_ratio_cross_aux q (q ^ (d - k)) (q ^ (d + m)) hq h1 hlt

/-- (31) Uniform `d`-monotonicity 2 for Theorem 5(b):
    `(q^D - 1)/(q^(D-1) - 1)` is strictly decreasing in `D ≥ 2`. -/
private theorem qary_ratioD_aux (q A : Nat) (hq : 2 ≤ q) (hA : 1 ≤ A) :
    (A * q * q - 1) * (A - 1) < (A * q - 1) * (A * q - 1) := by
  have hAq : 1 ≤ A * q := Nat.mul_pos hA (by omega)
  have hAqq : 1 ≤ A * q * q := Nat.mul_pos hAq (by omega)
  apply nat_lt_of_int_lt
  simp only [Int.natCast_mul, Int.natCast_sub hAqq, Int.natCast_sub hA, Int.natCast_sub hAq,
      Int.natCast_one]
  have hId : (((A : Int) * q - 1) * ((A : Int) * q - 1)) -
      (((A : Int) * q * q - 1) * ((A : Int) - 1)) =
      (A : Int) * ((q : Int) - 1) * ((q : Int) - 1) := by
    let e1 : BExpr := (Y * X - c 1) * (Y * X - c 1) - (Y * X * X - c 1) * (Y - c 1)
    let e2 : BExpr := Y * (X - c 1) * (X - c 1)
    exact bexpr_eq_of_norm (q : Int) (A : Int) e1 e2 (by decide)
  have hpos : (0 : Int) < (A : Int) * ((q : Int) - 1) * ((q : Int) - 1) :=
    Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by omega)
  omega

theorem qary_ratioD_strictly_decreasing (q D : Nat) (hq : 2 ≤ q) (hD : 2 ≤ D) :
    (q ^ (D + 1) - 1) * (q ^ (D - 1) - 1) < (q ^ D - 1) * (q ^ D - 1) := by
  have hDm1 : 1 ≤ q ^ (D - 1) := pow_pos_of_ge_two q hq (D - 1)
  have hpD : q ^ D = q ^ (D - 1) * q := by
    cases D with
    | zero => omega
    | succ d' => simp [Nat.pow_succ]
  have hpDp1 : q ^ (D + 1) = q ^ (D - 1) * q * q := by
    rw [Nat.pow_succ, hpD]
  rw [hpDp1, hpD]
  exact qary_ratioD_aux q (q ^ (D - 1)) hq hDm1

/-- (32) Exact closed-form asymptotic limit for Theorem 5(a) (`k = 1`, `m = 2`, `d → ∞`). -/
theorem thm5_m2_asymptotic_closed_form (q : Int) :
    2 * q * q * q * (q + 1) - (q * q - q + 1) * (q + 1) =
    (q + 1) * (2 * q * q * q - q * q + q - 1) := by
  let e1 : BExpr := c 2 * X * X * X * (X + c 1) - (X * X - X + c 1) * (X + c 1)
  let e2 : BExpr := (X + c 1) * (c 2 * X * X * X - X * X + X - c 1)
  exact bexpr_eq_of_norm q 0 e1 e2 (by decide)

end FiniteFieldAffineStats
