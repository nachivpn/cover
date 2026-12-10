{-# OPTIONS --safe --without-K #-}

module Instances.STPC.Completeness where

open import Instances.STPC.Calculus

open import Function using (_∘_)
open import Data.Empty using (⊥ ; ⊥-elim)
open import Data.Unit using (⊤ ; tt)
open import Data.Sum using (_⊎_ ; inj₁ ; inj₂)
open import Data.Product
  using (Σ ; ∃ ; ∃₂ ; _,_ ; -,_ ; proj₁ ; proj₂ ; uncurry) renaming (_×_  to  _×′_)
open import Relation.Binary.PropositionalEquality using (_≡_)
  renaming (refl to ≡-refl ; sym to ≡-sym ; trans to ≡-trans
  ; cong to ≡-cong ; cong₂ to ≡-cong₂ ; subst to ≡-subst)
open import Relation.Binary.PropositionalEquality.Properties
  using () renaming (isEquivalence to ≡-equiv)
open import Instances.STPC.Conversion
open import Instances.STPC.Categorical.Semantics

open import Family.Base Ctx
open import Family.CartesianClosure Ctx hiding (apply)
open import Family.Cocartesian Ctx
open import Family.Monad Ctx

open _→̇_

--------------------------------
-- Base interaction structure --
--------------------------------

open import Family.InteractionSystem Ctx

data ℙ : Ctx → Set where
  abort : Γ ⊢ 𝟘 → ℙ Γ
  match : Γ ⊢ (a + b) → ℙ Γ

ℝ : ℙ Γ → Set
ℝ (abort t) = ⊥
ℝ (match t) = ⊤ ⊎ ⊤

𝕟 : (p : ℙ Γ) → ℝ p → Ctx
𝕟 (match {Γ} {a} {b} x) (inj₁ _) = [] `, a
𝕟 (match {Γ} {a} {b} x) (inj₂ _) = [] `, b

ℐ : IntStr
ℐ = record { ℙ = ℙ ; ℝ = ℝ ; 𝕟 = 𝕟 }

-----------------
-- Cover monad --
-----------------

open FreeMonad ℐ
  using (kleisliTriple)
  renaming (T-Fam to K ; _T-≋_ to _K-≋_)

open K ; open _K-≋_

open KleisliTripleProperties kleisliTriple
  using ()
  renaming (T to 𝒦 ; T₀ to 𝒦' ; T₁ to 𝒦-map ; point to 𝒦-point ; join to 𝒦-join)

open import Algebra.Lib
open import Algebra.Category 𝒦
  using (Algebra ; arr)
open import Algebra.Model Atom
  using (STPCModel ; MonadAlgebraModel ;_∼)

------------------------
-- Model construction --
------------------------

Tm' : Ty → Psh
Tm' a = record
  { Fam     = λ Γ → Tm Γ a
  ; _≋_     = _≡_
  ; ≋-equiv = λ _ → ≡-equiv
  }

private
  collect : K (Tm' a) Γ → Tm Γ a
  collect (return t)
    = t
  collect (branch (abort t) _)
    = abort t
  collect (branch (match t) h)
    = match t (collect (h (inj₁ tt))) (collect (h (inj₂ tt)))

  collect-pres-≋ : Pres-≋ (𝒦' (Tm' a)) (Tm' a) collect
  collect-pres-≋ (return t)
    = t
  collect-pres-≋ (branch (abort t) h)
    = ≡-refl
  collect-pres-≋ (branch (match t) h)
    = ≡-cong₂ (match t)
      (collect-pres-≋ (h (inj₁ tt)))
      (collect-pres-≋ (h (inj₂ tt)))

collect' : 𝒦' (Tm' a) →̇ Tm' a
collect' .fun    = collect
collect' .pres-≋ = collect-pres-≋

private
  collect'-commute : (m : K (𝒦' (Tm' a)) Γ)
    → (collect' ∘' 𝒦-map collect') .apply m ≡ (collect' ∘' 𝒦-join) .apply m
  collect'-commute (return x)
    = ≡-refl
  collect'-commute (branch (abort t) x)
    = ≡-refl
  collect'-commute (branch (match t) h)
    = ≡-cong₂ (match t)
        (collect'-commute (h (inj₁ tt)))
        (collect'-commute (h (inj₂ tt)))
        
Tm₊ : Ty → Algebra
Tm₊ a = record
  { A        = Tm' a
  ; action   = collect'
  ; commute  = proof-≈̇ collect'-commute
  ; identity = proof-≈̇ (λ {w} _ → ≡-refl)
  }
  
𝒩 : MonadAlgebraModel _
𝒩 = record
  { 𝒞 = 𝒲̂
  ; T = 𝒦
  ; cartesian = 𝒲̂-cartesian
  ; cocartesian = 𝒲̂-cocartesian
  ; Vι = Tm₊ ∘ 𝕡
  }

𝒩∼ : STPCModel _
𝒩∼ = 𝒩 ∼

open Algebra renaming (A to ∣_∣ ; action to localize)
open Interpretation 𝒩∼ using (⟦_⟧ ; ⟦_⟧ᶜ ; eval)

---------------------
-- Residualization --
---------------------

unitTm' : ⊤' →̇ Tm' 𝟙
unitTm' .fun    = λ _ → unit
unitTm' .pres-≋ = λ _ → ≡-refl

pairTm' : Tm' a ×' Tm' b →̇ Tm' (a × b)
pairTm' .fun    (elem (t , u))  = pair t u
pairTm' .pres-≋ (proof (p , q)) = ≡-cong₂ pair p q

inlTm' : Tm' a →̇ Tm' (a + b)
inlTm' .fun    = inl
inlTm' .pres-≋ = ≡-cong inl

inrTm' : Tm' b →̇ Tm' (a + b)
inrTm' .fun    = inr
inrTm' .pres-≋ = ≡-cong inr

fstTm' : Tm' (a × b) →̇ Tm' a
fstTm' .fun    = fst
fstTm' .pres-≋ = ≡-cong fst

sndTm' : Tm' (a × b) →̇ Tm' b
sndTm' .fun    = snd
sndTm' .pres-≋ = ≡-cong snd

𝟘-register' : Tm' 𝟘 →̇ 𝒦' ⊥'
𝟘-register' .fun    t      = branch (abort t) λ ()
𝟘-register' .pres-≋ ≡-refl = branch (abort _) λ ()

+-register' : Tm' (a + b) →̇ 𝒦' (Tm' a ⊎' Tm' b)
+-register' .fun    t = branch (match t) (λ
  { (inj₁ _) → return (inj₁ (var zero))
  ; (inj₂ _) → return (inj₂ (var zero))
  })
+-register' .pres-≋ ≡-refl = branch (match _) λ
  { (inj₁ _) → return (inj₁ ≡-refl)
  ; (inj₂ _) → return (inj₂ ≡-refl)
  }

reify : ∀ a → ∣ ⟦ a ⟧ ∣ →̇ Tm' a
reify (𝕡 x)   = id'
reify 𝟙       = unitTm'
reify 𝟘       = Tm₊ 𝟘 .localize ∘' 𝒦-map abort'
reify (a × b) = pairTm' ∘' (reify a ×'-map reify b)
reify (a + b) = Tm₊ (a + b) .localize ∘' 𝒦-map [ inlTm' ∘' reify a , inrTm' ∘' reify b ]'

reflect : ∀ a → Tm' a →̇ ∣ ⟦ a ⟧ ∣
reflect (𝕡 x)   = id'
reflect 𝟙       = unit'
reflect 𝟘       = 𝟘-register'
reflect (a × b) = ⟨ reflect a ∘' fstTm' , reflect b ∘' sndTm' ⟩'
reflect (a + b) = 𝒦-map [ inj₁' ∘' reflect a , inj₂' ∘' reflect b ]' ∘' +-register'

-------------------
-- Normalization --
-------------------

Sub' : Ctx → Psh
Sub' Δ = record
  { Fam     = λ Γ → Sub Γ Δ
  ; _≋_     = _≡_
  ; ≋-equiv = λ _ → ≡-equiv
  }

reflectSub : Sub' Δ →̇ ∣ ⟦ Δ ⟧ᶜ ∣
reflectSub .fun []       = tt
reflectSub .fun (s `, t) = elem (reflectSub .apply s , reflect _ .apply t)
reflectSub {Δ} .pres-≋ ≡-refl = ≋[  ∣ ⟦ Δ ⟧ᶜ ∣ ]-refl

quot : ∣ ⟦ Γ ⟧ᶜ ∣ →̇ ∣ ⟦ a ⟧ ∣ → Γ ⊢ a
quot {Γ} {a} f = reify a .apply ((f ∘' reflectSub) .apply idˢ[ Γ ])

norm : Γ ⊢ a → Γ ⊢ a
norm t = quot (eval t .arr)

-----------------
-- Correctness --
-----------------

Val'- : Ty → Psh
Val'- = ∣_∣ ∘ ⟦_⟧

Val' : Ctx → Ty → Set
Val' Γ a = Val'- a ₀ Γ

Env'- : Ctx → Psh
Env'- = ∣_∣ ∘ ⟦_⟧ᶜ

Env' : Ctx → Ctx → Set
Env' Γ a = Env'- a ₀ Γ

module _ {a : Ty} (X : Psh) (L : ∀ {Δ} → Tm Δ a → X ₀ Δ → Set) where
  ℒᴷ : Tm Γ a → K X Γ → Set
  ℒᴷ t (return x)           = L t x
  ℒᴷ t (branch (abort s) _) = t ≈ abort s
  ℒᴷ t (branch (match s) h) = ∃₂ λ t₁ t₂
    →  ℒᴷ t₁ (h (inj₁ tt))
    ×′ ℒᴷ t₂ (h (inj₂ tt))
    ×′ t ≈ match s t₁ t₂

mutual
  ℒ₊ : Tm Γ (a + b) → (Val' Γ a) ⊎ (Val' Γ b) → Set
  ℒ₊ t (inj₁ x) = ∃ λ t' → ℒ _ t' x ×′ t ≈ inl t'
  ℒ₊ t (inj₂ y) = ∃ λ t' → ℒ _ t' y ×′ t ≈ inr t'

  ℒ₀ : Tm Γ 𝟘 → ⊥' ₀ Γ → Set
  ℒ₀ t ()

  ℒ : (a : Ty) → (t : Tm Γ a) → (x : Val' Γ a) → Set
  ℒ (𝕡 ι)   t x = t ≈ x
  ℒ 𝟙       t x = ⊤
  ℒ 𝟘       t m = ℒᴷ ⊥' ℒ₀ t m
  ℒ (a × b) t p = ℒ a (fst t) (π₁' .apply p) ×′ ℒ b (snd t) (π₂' .apply p)
  ℒ (a + b) t m = ℒᴷ (Val'- a ⊎' Val'- b) ℒ₊ t m

ℒˢ : {Γ : Ctx} (Δ : Ctx) → Sub Γ Δ → Env' Γ Δ → Set
ℒˢ []       []       tt             = ⊤
ℒˢ (Δ `, a) (s `, t) (elem (δ , x)) = ℒˢ Δ s δ ×′ ℒ a t x

module _ {a : Ty} (X : Psh)
  {L : {Δ : Ctx} → Tm Δ a → X ₀ Δ → Set}
  (L-prepend : {Δ : Ctx} {t u : Tm Δ a} (x : X ₀ Δ) → t ≈ u → L u x → L t x)
  where
  ℒᴷ-prepend : {t u : Tm Γ a} (k : K X Γ)
      → t ≈ u
      → ℒᴷ X L u k
      → ℒᴷ X L t k
  ℒᴷ-prepend (return x)   t≈u uLx
    = L-prepend x t≈u uLx
  ℒᴷ-prepend (branch (abort s) _) t≈u uLx
    = ≈-trans t≈u uLx
  ℒᴷ-prepend (branch (match s) h) t≈u (t₁ , t₂ , q₁ , q₂ , u≈matchxt₁t₂)
    = t₁ , t₂ , q₁ , q₂ , ≈-trans t≈u u≈matchxt₁t₂

ℒ-prepend : (a : Ty) {t u : Tm Γ a} {x : Val' Γ a}
  → t ≈ u → ℒ a u x → ℒ a t x
ℒ-prepend (𝕡 x)   t≈u uLx
  = ≈-trans t≈u uLx
ℒ-prepend 𝟙        t≈u uLx
  = tt
ℒ-prepend 𝟘     {x = k}  t≈u uLx
  = ℒᴷ-prepend ⊥' (λ ()) k t≈u uLx
ℒ-prepend (a × b) t≈u (uLx , uLy)
  = (ℒ-prepend a (con-fst t≈u) uLx) , ℒ-prepend b (con-snd t≈u) uLy
ℒ-prepend (a + b) {x = k} t≈u uLx
  = ℒᴷ-prepend (Val'- a ⊎' Val'- b) ℒ₊-prepend k t≈u uLx
  where
  ℒ₊-prepend : {t u : Tm Δ (a + b)} (x : (Val'- a ⊎' Val'- b) ₀ Δ)
    → t ≈ u → ℒ₊ u x → ℒ₊ t x
  ℒ₊-prepend (inj₁ x) t≈u (u' , p , u≈inlu')
    = u' , p , ≈-trans t≈u u≈inlu'
  ℒ₊-prepend  (inj₂ y) t≈u (u' , p , u≈inru')
    = u' , p , ≈-trans t≈u u≈inru'

ℒ-reflect : (a : Ty) (t : Tm Γ a) → ℒ a t (reflect a .apply t)
ℒ-reflect (𝕡 x)    t
  = ≈-refl
ℒ-reflect 𝟙        t
  = tt
ℒ-reflect 𝟘        t
  = exp-𝟘 t
ℒ-reflect (a × b)  t
  = ℒ-reflect a (fst t) , ℒ-reflect b (snd t)
ℒ-reflect (a + b)  t
  = inl x₀
  , inr x₀
  , (x₀ , ℒ-reflect a x₀ , ≈-refl)
  , (x₀ , ℒ-reflect b x₀ , ≈-refl)
  , exp-+ t

ℒˢ-reflect : (s : Sub Γ Δ) → ℒˢ Δ s (reflectSub .apply s)
ℒˢ-reflect []       = tt
ℒˢ-reflect (s `, t) = (ℒˢ-reflect s) , (ℒ-reflect _ t)

mutual
  ℒᴷ₊-build : {t : Tm Γ (a + b)} (k : K (Val'- a ⊎' Val'- b) Γ)
    → ℒᴷ (Val'- a ⊎' Val'- b) ℒ₊ t k
    → t ≈ reify (a + b) .apply k
  ℒᴷ₊-build (return (inj₁ x)) (t' , p , t≈inlt')
    = ≈-trans t≈inlt' (con-inl (ℒ-build _ p))
  ℒᴷ₊-build (return (inj₂ y)) (t' , p , t≈inrt')
    = ≈-trans t≈inrt' (con-inr (ℒ-build _ p))
  ℒᴷ₊-build (branch (abort s) _) tLk
    = tLk
  ℒᴷ₊-build (branch (match s) h) (t₁ , t₂ , q₁ , q₂ , t≈matchst₁t₂)
    = ≈-trans t≈matchst₁t₂
      (con-match ≈-refl
        (ℒᴷ₊-build (h (inj₁ tt)) q₁)
        (ℒᴷ₊-build (h (inj₂ tt)) q₂))

  ℒᴷ₀-build : {t : Tm Γ 𝟘} (k : K ⊥' Γ)
    → ℒᴷ ⊥' ℒ₀ t k
    → t ≈ reify 𝟘 .apply k
  ℒᴷ₀-build (branch (abort s) _) tLk
    = tLk
  ℒᴷ₀-build (branch (match s) h) (t₁ , t₂ , q₁ , q₂ , t≈matchst₁t₂)
    = ≈-trans t≈matchst₁t₂
      (con-match ≈-refl
        (ℒᴷ₀-build (h (inj₁ tt)) q₁)
        (ℒᴷ₀-build (h (inj₂ tt)) q₂))

  ℒ-build : (a : Ty) {t : Tm Γ a} {x : Val' Γ a}
    → ℒ a t x → t ≈ reify a .apply x
  ℒ-build (𝕡 x) tLx = tLx
  ℒ-build 𝟙 tLx
    = exp-𝟙 _
  ℒ-build 𝟘 {x = k} tLx
    = ℒᴷ₀-build k tLx
  ℒ-build (a × b) (p , q)
    = ≈-trans (exp-× _) (con-pair (ℒ-build a p) (ℒ-build b q))
  ℒ-build (a + b) {x = k} tLx
    = ℒᴷ₊-build k tLx

Fund : Tm Δ a → Set
Fund {Δ} {a} t = ∀ {Γ} {s : Sub Γ Δ} {δ : Env' Γ Δ}
  → (sLδ : ℒˢ Δ s δ) → ℒ a (substTm s t) (eval t .arr .apply δ)

fundCollect : {t : Tm Γ a} (k : K (Tm' a) Γ)
  → ℒᴷ (Tm' a) _≈_ t k
  → t ≈ collect' .apply k
fundCollect (return x) tLk
  = tLk
fundCollect (branch (abort s) _) tLk
  = tLk
fundCollect (branch (match s) h) (t₁ , t₂ , q₁ , q₂ , t≈matchst₁t₂)
  = ≈-trans t≈matchst₁t₂
    (con-match ≈-refl
      (fundCollect (h (inj₁ tt)) q₁)
      (fundCollect (h (inj₂ tt)) q₂))

module _ {a : Ty} (X : Psh) {L : {Δ : Ctx} → Tm Δ a → X ₀ Δ → Set} where

  join-pres-ℒᴷ : {t : Tm Γ a} (k : K (𝒦' X) Γ)
    → ℒᴷ (𝒦' X) (ℒᴷ X L) t k
    → ℒᴷ X L t (𝒦-join .apply k)
  join-pres-ℒᴷ (return x)           tLk
    = tLk
  join-pres-ℒᴷ (branch (abort s) _) tLk
    = tLk
  join-pres-ℒᴷ (branch (match s) h) (t₁ , t₂ , q₁ , q₂ , t≈matchst₁t₂)
    = t₁
    , t₂
    , join-pres-ℒᴷ (h (inj₁ tt)) q₁
    , join-pres-ℒᴷ (h (inj₂ tt)) q₂
    , t≈matchst₁t₂

-- Note: perm* functions should be generalised using algbera homomorphisms
permFst : (t : Tm Γ (a × b)) (k : K (Val'- (a × b)) Γ)
    → ℒᴷ (Val'- (a × b)) (ℒ (a × b)) t k
    → ℒᴷ (Val'- a) (ℒ a) (fst t) (𝒦-map π₁' .apply k)
permFst t (return x)   tLk
  = proj₁ tLk
permFst t (branch (abort s) _) tLk
  = ≈-trans (con-fst tLk) per-𝟘-×1
permFst t (branch (match s) h) (t₁ , t₂ , q₁ , q₂ , t≈matchst₁t₂)
  = fst t₁
  , fst t₂
  , permFst t₁ (h (inj₁ tt)) q₁
  , permFst t₂ (h (inj₂ tt)) q₂
  , ≈-trans (con-fst t≈matchst₁t₂) per-+-×1

permSnd : (t : Tm Γ (a × b)) (k : K (Val'- (a × b)) Γ)
    → ℒᴷ (Val'- (a × b)) (ℒ (a × b)) t k
    → ℒᴷ (Val'- b) (ℒ b) (snd t) (𝒦-map π₂' .apply k)
permSnd t (return x)   tLk
  = proj₂ tLk
permSnd t (branch (abort s) _) tLk
  = ≈-trans (con-snd tLk) per-𝟘-×2
permSnd t (branch (match s) h) (t₁ , t₂ , q₁ , q₂ , t≈matchst₁t₂)
  = snd t₁
  , snd t₂
  , permSnd t₁ (h (inj₁ tt)) q₁
  , permSnd t₂ (h (inj₂ tt)) q₂
  , ≈-trans (con-snd t≈matchst₁t₂) per-+-×2

permAbort : (t : Tm Γ 𝟘) (k : K ⊥' Γ)
    → ℒ 𝟘 t k
    → ℒᴷ (Val'- a) (ℒ a) (abort t) (𝒦-map abort' .apply k)
permAbort t (branch (abort s) _) tLk
  = ≈-trans (con-abort tLk) per-𝟘-𝟘
permAbort t (branch (match s) h) (t₁ , t₂ , q₁ , q₂ , t≈matchst₁t₂)
  = abort t₁
  , abort t₂
  , permAbort t₁ (h (inj₁ tt)) q₁
  , permAbort t₂ (h (inj₂ tt)) q₂
  , ≈-trans (con-abort t≈matchst₁t₂) per-+-𝟘

permMatch : (t : Tm Γ (a + b)) (k : K (Val'- a ⊎' Val'- b) Γ) 
    (t₁ : Tm ([] `, a) c) (g₁ : Val'- a →̇ Val'- c)
    (t₂ : Tm ([] `, b) c) (g₂ : Val'- b →̇ Val'- c)
    → ℒ (a + b) t k
    → ({Δ : Ctx} {u : Tm Δ a} {x : Val' Δ a} → ℒ a u x → ℒ c (substTm ([] `, u) t₁) (g₁ .apply x))
    → ({Δ : Ctx} {u : Tm Δ b} {x : Val' Δ b} → ℒ b u x → ℒ c (substTm ([] `, u) t₂) (g₂ .apply x))
    → ℒᴷ (Val'- c) (ℒ c)
         (match t t₁ t₂)
         (𝒦-map [ g₁ , g₂ ]' .apply k)
permMatch {c = c} t (return (inj₁ x)) t₁ g₁ t₂ g₂ (t' , p , tr) q r
  = ℒ-prepend c (≈-trans (con-match tr ≈-refl ≈-refl) (red-+1 t' t₁ t₂)) (q p)
permMatch {c = c} t (return (inj₂ y)) t₁ g₁ t₂ g₂ (t' , p , tr) q r
  = ℒ-prepend c (≈-trans (con-match tr ≈-refl ≈-refl) (red-+2 t' t₁ t₂)) (r p)
permMatch t (branch (abort s) _) t₁ g₁ t₂ g₂ p q r
  = ≈-trans (con-match p ≈-refl ≈-refl) per-𝟘-+
permMatch t (branch (match s) h) t₁ g₁ t₂ g₂ (t₃ , t₄ , p₁ , p₂ , t≈matchxt₃t₄) q r
  = match t₃ t₁ t₂
  , match t₄ t₁ t₂
  , permMatch t₃ (h (inj₁ tt)) t₁ g₁ t₂ g₂ p₁ q r
  , permMatch t₄ (h (inj₂ tt)) t₁ g₁ t₂ g₂ p₂ q r
  , ≈-trans (con-match t≈matchxt₃t₄ ≈-refl ≈-refl) per-+-+

fundLoc : (a : Ty) {t : Tm Γ a} {k : K (Val'- a) Γ}
    → ℒᴷ (Val'- a) (ℒ a) t k
    → ℒ a t (localize ⟦ a ⟧ .apply k)
fundLoc (𝕡 x) {k = k} tLk
  = fundCollect k tLk
fundLoc 𝟙 {k = k} tLk
  = tt
fundLoc 𝟘 {k = k} tLk
  = join-pres-ℒᴷ ⊥' k tLk
fundLoc (a × b) {t = t} {k = k} tLk
  = fundLoc a (permFst t k tLk)
  , fundLoc b (permSnd t k tLk)
fundLoc (a + b) {k = k} tLk
  = join-pres-ℒᴷ (Val'- a ⊎' Val'- b) k tLk

fund-var : (v : Var Δ a) {s : Sub Γ Δ} {δ : Env' Γ Δ}
  → (sLδ : ℒˢ Δ s δ)
  → ℒ a (substVar s v) (eval (var v) .arr .apply δ)
fund-var v0       {s = _ `, _}  (_ , sLδ) = sLδ
fund-var (succ v) {s = _ `, _} (sLδ  , _tLx) = fund-var v sLδ

fund : (t : Tm Δ a) → Fund t
fund (var x) {Γ} {s} {δ} sLδ
  = fund-var x sLδ
fund unit {Γ} {s} {δ} sLδ
  = tt
fund {a = a} (abort t) {Γ} {s} {δ} sLδ
  = let k = eval t .arr .apply δ
    in fundLoc a (permAbort (substTm s t) k (fund t sLδ))
fund {a = a × b} (pair t u) {Γ} {s} {δ} sLδ
  = ℒ-prepend a red-×1 (fund t sLδ)
  , ℒ-prepend b red-×2 (fund u sLδ)
fund (fst t) {Γ} {s} {δ} sLδ
  = proj₁ (fund t sLδ)
fund (snd t) {Γ} {s} {δ} sLδ
  = proj₂ (fund t sLδ)
fund (inl t) {Γ} {s} {δ} sLδ
  = substTm s t
  , fund t sLδ
  , ≈-refl
fund (inr t) {Γ} {s} {δ} sLδ
  = substTm s t
  , fund t sLδ
  , ≈-refl
fund {a = a} (match t t₁ t₂) {Γ} {s} {δ} sLδ
  = let k = eval t .arr .apply δ
    in fundLoc a
      (permMatch (substTm s t) k
        t₁ (eval t₁ .arr ∘' ⟨ unit' , id' ⟩')
        t₂ (eval t₂ .arr ∘' ⟨ unit' , id' ⟩')
        (fund t sLδ)
        (λ z → fund t₁ (tt , z))
        (λ z → fund t₂ (tt , z)))

quotTm-retracts-eval : (t : Tm Γ a) → t ≈ quot (eval t .arr)
quotTm-retracts-eval t = ℒ-build _
  (ℒ-prepend _
    (≡-to-≈ (≡-sym (substTm-pres-idˢ t)))
    (fund t (ℒˢ-reflect idˢ)))

-- normalization is sound
norm-sound : {t u : Tm Γ a} → norm t ≡ norm u → t ≈ u
norm-sound {Γ} {a} {t} {u} nt≡nu = ≈-trans
  (quotTm-retracts-eval t)
  (≈-trans
    (≡-to-≈ nt≡nu)
    (≈-sym (quotTm-retracts-eval u)))
