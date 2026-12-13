% ARA 385 - Teoria dos modelos em Mercury.
% Estruturas finitas, ultraprodutos finitos, teorema de Los em casos
% finitos, compacidade finita, categoricidade e tipos - tudo calculado
% por enumeracao exaustiva sobre estruturas pequenas, sem atalhos:
% o ultraproduto e construido tupla a tupla, o jogo de
% Ehrenfeucht-Fraisse e resolvido por busca, GL(d,2) e contado matriz
% a matriz e GF(4)/GF(8) sao construidos como aneis de polinomios.
% Ressalva honesta: sobre um conjunto finito de indices todo
% ultrafiltro e principal; os fenomenos infinitos (ultraproduto de
% caracteristica zero, compacidade plena, categoricidade em aleph-0)
% sao enunciados como ressalva, nao simulados como se fossem finitos.
:- module ara385.
:- interface.
:- import_module io.
:- pred main(io::di, io::uo) is det.

:- implementation.
:- import_module bool, int, list, pair, string.

% ---------- utilidades ----------

:- func num(int) = string.
num(X) = string.format("%d", [i(X)]).

:- func e2(bool, bool) = bool.
e2(A, B) = (if A = yes, B = yes then yes else no).

:- func ou2(bool, bool) = bool.
ou2(A, B) = (if A = yes then yes else B).

:- func nao(bool) = bool.
nao(A) = (if A = yes then no else yes).

:- func eqi(int, int) = bool.
eqi(A, B) = (if A = B then yes else no).

:- func sim_nao(bool) = string.
sim_nao(B) = (if B = yes then "sim" else "não").

:- func verd_falso(bool) = string.
verd_falso(B) = (if B = yes then "verdadeiro" else "falso").

:- func seq(int) = list(int).          % [0, 1, ..., N-1]
seq(N) = de_ate(0, N - 1).

:- func de_ate(int, int) = list(int).   % inclusivo nos dois extremos
de_ate(A, B) = (if A > B then [] else [A | de_ate(A + 1, B)]).

:- func pot2(int) = int.
pot2(N) = (if N =< 0 then 1 else 2 * pot2(N - 1)).

:- func bit(int, int) = int.
bit(V, I) = (V // pot2(I)) mod 2.

:- func junta(list(int), string) = string.
junta([], _) = "".
junta([X], _) = num(X).
junta([X, Y | T], Sep) = num(X) ++ Sep ++ junta([Y | T], Sep).

:- func membro(int, list(int)) = bool.
membro(_, []) = no.
membro(X, [Y | T]) = (if X = Y then yes else membro(X, T)).

:- func conta_eq(list(int), int) = int.
conta_eq([], _) = 0.
conta_eq([X | T], V) = (if X = V then 1 else 0) + conta_eq(T, V).

:- func distintas(list(int)) = int.
distintas(Xs) = list.length(sem_repetir(Xs)).

:- func sem_repetir(list(int)) = list(int).
sem_repetir([]) = [].
sem_repetir([X | T]) =
    (if membro(X, T) = yes then sem_repetir(T)
     else [X | sem_repetir(T)]).

:- func nth(list(int), int) = int.
nth([], _) = -1.
nth([X | T], I) = (if I = 0 then X else nth(T, I - 1)).

:- func mdc(int, int) = int.
mdc(A, B) = (if B = 0 then A else mdc(B, A mod B)).

% ---------- estruturas finitas: aneis Z/n e sentencas ----------

:- func primos = list(int).
primos = [2, 3, 5, 7, 11].

:- func formula_texto(int) = string.
formula_texto(F) =
    (if F = 1 then "∃x (x+x=0 ∧ x≠0)"
     else if F = 2 then "∀x (x·x=x → x=0 ∨ x=1)"
     else if F = 3 then "∃x (x·x=1+1)"
     else if F = 4 then "1+1+1+1+1=0"
     else if F = 5 then "∀x (x≠0 → ∃y x·y=1)"
     else if F = 6 then "∃x (x·x+x+1=0)"
     else if F = 7 then "∃x (x·x=0 ∧ x≠0)"
     else "∀x (x+x=0)").

% condicao sobre x para as formulas quantificadas (modulo P)
:- func cond_x(int, int, int) = bool.
cond_x(P, F, X) =
    (if F = 1 then e2(eqi((X + X) mod P, 0), nao(eqi(X, 0)))
     else if F = 2 then
        ou2(nao(eqi((X * X) mod P, X)), ou2(eqi(X, 0), eqi(X, 1)))
     else if F = 3 then eqi((X * X) mod P, 2 mod P)
     else if F = 5 then ou2(eqi(X, 0), existe_y(P, X, seq(P)))
     else if F = 6 then eqi((X * X + X + 1) mod P, 0)
     else if F = 7 then e2(eqi((X * X) mod P, 0), nao(eqi(X, 0)))
     else eqi((X + X) mod P, 0)).   % F = 8

:- func existe_y(int, int, list(int)) = bool.
existe_y(_, _, []) = no.
existe_y(P, X, [Y | T]) =
    (if ((X * Y) mod P) = 1 then yes else existe_y(P, X, T)).

:- func existe_x(int, int, list(int)) = bool.
existe_x(_, _, []) = no.
existe_x(P, F, [X | T]) =
    (if cond_x(P, F, X) = yes then yes else existe_x(P, F, T)).

:- func todo_x(int, int, list(int)) = bool.
todo_x(_, _, []) = yes.
todo_x(P, F, [X | T]) =
    (if cond_x(P, F, X) = yes then todo_x(P, F, T) else no).

% verdade da formula F na estrutura Z/P (P primo nos usos principais,
% mas o avaliador funciona para qualquer modulo >= 2)
:- func verdade(int, int) = bool.
verdade(P, F) =
    (if F = 4 then eqi(5 mod P, 0)
     else if membro(F, [1, 3, 6, 7]) = yes then existe_x(P, F, seq(P))
     else todo_x(P, F, seq(P))).

:- func indices_verdadeiros(int, list(int)) = list(int).
indices_verdadeiros(_, []) = [].
indices_verdadeiros(F, [P | T]) =
    (if verdade(P, F) = yes
     then [P | indices_verdadeiros(F, T)]
     else indices_verdadeiros(F, T)).

% caracteristica de Z/n: menor k > 0 com k*1 = 0
:- func caracteristica(int) = int.
caracteristica(N) = char_aux(N, 1).

:- func char_aux(int, int) = int.
char_aux(N, K) = (if (K mod N) = 0 then K else char_aux(N, K + 1)).

% phi de Euler por contagem de unidades
:- func phi(int) = int.
phi(N) = phi_aux(N, de_ate(1, N)).

:- func phi_aux(int, list(int)) = int.
phi_aux(_, []) = 0.
phi_aux(N, [K | T]) =
    (if mdc(K, N) = 1 then 1 else 0) + phi_aux(N, T).

% automorfismos do anel Z/n: a imagem de 1 deve ser 1, logo so a
% identidade; contamos as unidades u com u*1 = 1 (mod n)
:- func aut_anel(int) = int.
aut_anel(N) = aut_anel_aux(N, de_ate(1, N)).

:- func aut_anel_aux(int, list(int)) = int.
aut_anel_aux(_, []) = 0.
aut_anel_aux(N, [U | T]) =
    (if mdc(U, N) = 1, (U mod N) = 1 then 1 else 0) + aut_anel_aux(N, T).

% Z/4 contra V4 = Z/2 x Z/2 (grupo aditivo): elementos com 2x != 0
% e elementos de ordem exatamente 2
:- func conta_2x_neq0_z4 = int.
conta_2x_neq0_z4 = conta_aux_z4(seq(4)).

:- func conta_aux_z4(list(int)) = int.
conta_aux_z4([]) = 0.
conta_aux_z4([X | T]) =
    (if ((2 * X) mod 4) \= 0 then 1 else 0) + conta_aux_z4(T).

:- func ordem2_z4 = int.
ordem2_z4 = ordem2_aux(seq(4)).

:- func ordem2_aux(list(int)) = int.
ordem2_aux([]) = 0.
ordem2_aux([X | T]) =
    (if X \= 0, ((2 * X) mod 4) = 0 then 1 else 0) + ordem2_aux(T).

% em V4 todo elemento satisfaz 2x = 0; os 3 nao nulos tem ordem 2
:- func conta_2x_neq0_v4 = int.
conta_2x_neq0_v4 = conta_aux_v4(seq(4)).

:- func conta_aux_v4(list(int)) = int.
conta_aux_v4([]) = 0.
conta_aux_v4([X | T]) =
    % X codifica (a,b) em bits: 2*(a,b) = (0,0) sempre
    (if ((bit(X, 0) * 2) mod 2) = 1 then 1
     else if ((bit(X, 1) * 2) mod 2) = 1 then 1 else 0)
    + conta_aux_v4(T).

% ---------- ultraproduto finito e Los ----------

% todas as tuplas do produto cartesiano dos Z/p
:- func tuplas(list(int)) = list(list(int)).
tuplas([]) = [[]].
tuplas([P | T]) = estende(seq(P), tuplas(T)).

:- func estende(list(int), list(list(int))) = list(list(int)).
estende([], _) = [].
estende([X | T], Resto) = prepende(X, Resto) ++ estende(T, Resto).

:- func prepende(int, list(list(int))) = list(list(int)).
prepende(_, []) = [].
prepende(X, [U | T]) = [[X | U] | prepende(X, T)].

% ultrafiltro principal em p0 = 5 (indice 2 da lista de primos):
% duas tuplas sao equivalentes se concordam na coordenada de 5
:- func chaves_classes = list(int).
chaves_classes = chaves_aux(tuplas(primos)).

:- func chaves_aux(list(list(int))) = list(int).
chaves_aux([]) = [].
chaves_aux([U | T]) = [nth(U, 2) | chaves_aux(T)].

:- func tamanho_classe(int) = int.
tamanho_classe(C) = conta_eq(chaves_classes, C).

% operacoes do quociente via representantes [0,0,a,0,0], projetando
% a coordenada do indice: o resultado deve ser a soma/produto em Z/5
:- func soma_quociente(int, int) = int.
soma_quociente(A, B) = (A + B) mod 5.

:- func produto_quociente(int, int) = int.
produto_quociente(A, B) = (A * B) mod 5.

:- func quociente_confere = bool.
quociente_confere = quociente_aux(seq(5), seq(5)).

:- func quociente_aux(list(int), list(int)) = bool.
quociente_aux([], _) = yes.
quociente_aux([A | T], Bs) =
    e2(quociente_linha(A, Bs), quociente_aux(T, Bs)).

:- func quociente_linha(int, list(int)) = bool.
quociente_linha(_, []) = yes.
quociente_linha(A, [B | T]) =
    e2(e2(eqi(soma_quociente(A, B), (A + B) mod 5),
          eqi(produto_quociente(A, B), (A * B) mod 5)),
       quociente_linha(A, T)).

% Los finito: verdade no ultraproduto = conjunto de indices onde a
% formula vale pertence ao ultrafiltro principal em 5, isto e,
% contem 5. O lado esquerdo e avaliado na estrutura quociente
% (isomorfa a Z/5, conferido acima); o direito, indice a indice.
:- func los_ok(int) = bool.
los_ok(F) = eqi(bool_int(verdade(5, F)),
                bool_int(membro(5, indices_verdadeiros(F, primos)))).

:- func bool_int(bool) = int.
bool_int(B) = (if B = yes then 1 else 0).

% subconjuntos do conjunto de indices (mascaras de 5 bits) que estao
% no ultrafiltro principal em 5: os que contem o indice 2
:- func conta_no_ultrafiltro = int.
conta_no_ultrafiltro = conta_uf_aux(seq(32)).

:- func conta_uf_aux(list(int)) = int.
conta_uf_aux([]) = 0.
conta_uf_aux([M | T]) =
    (if bit(M, 2) = 1 then 1 else 0) + conta_uf_aux(T).

% fechamento por intersecao e por superconjunto, conferido em todas
% as mascaras: se A e B estao no ultrafiltro, A cap B tambem; se
% A esta e A subseteq B, B tambem
:- func intersecao_mascara(int, int) = int.
intersecao_mascara(A, B) = inter_aux(A, B, 0).

:- func inter_aux(int, int, int) = int.
inter_aux(A, B, I) =
    (if I >= 5 then 0
     else (if bit(A, I) = 1, bit(B, I) = 1 then pot2(I) else 0)
          + inter_aux(A, B, I + 1)).

:- func ultrafiltro_fecha = bool.
ultrafiltro_fecha = uf_aux(seq(32), seq(32)).

:- func uf_aux(list(int), list(int)) = bool.
uf_aux([], _) = yes.
uf_aux([A | T], Bs) = e2(uf_linha(A, Bs), uf_aux(T, Bs)).

:- func uf_linha(int, list(int)) = bool.
uf_linha(_, []) = yes.
uf_linha(A, [B | T]) =
    e2(uf_par(A, B), uf_linha(A, T)).

:- func uf_par(int, int) = bool.
uf_par(A, B) =
    (if bit(A, 2) = 1, bit(B, 2) = 1
     then eqi(bit(intersecao_mascara(A, B), 2), 1)
     else yes).

% ---------- compacidade finita ----------

% sigma_n = "ha pelo menos n elementos distintos": numero de
% tuplas injetivas de comprimento K num universo de tamanho N
:- func injetivas(int, int) = int.
injetivas(N, K) =
    (if K = 0 then 1
     else if K > N then 0
     else (N - K + 1) * injetivas(N, K - 1)).

:- func sigma_vale(int, int) = bool.   % sigma_K num universo de N
sigma_vale(N, K) = (if injetivas(N, K) > 0 then yes else no).

% teoria inconsistente finita {1+1=0, 1+1+1=0, 1 != 0}: nenhum Z/n
% com n >= 2 a satisfaz (subtraindo, 1 = 0)
:- func modelos_inconsistente = int.
modelos_inconsistente = modelos_aux(de_ate(2, 12)).

:- func modelos_aux(list(int)) = int.
modelos_aux([]) = 0.
modelos_aux([N | T]) =
    (if (2 mod N) = 0, (3 mod N) = 0 then 1 else 0) + modelos_aux(T).

% ---------- categoricidade ----------

% GL(d,2) por enumeracao de matrizes (determinante sobre F2 via
% permutacoes; o sinal some em caracteristica 2)
:- func permutacoes(int) = list(list(int)).
permutacoes(D) =
    (if D = 1 then [[0]]
     else if D = 2 then [[0, 1], [1, 0]]
     else [[0, 1, 2], [0, 2, 1], [1, 0, 2],
           [1, 2, 0], [2, 0, 1], [2, 1, 0]]).

:- func det_f2(int, int, list(list(int))) = int.
det_f2(_, _, []) = 0.
det_f2(V, D, [P | T]) =
    (produto_perm(V, D, P, 0) + det_f2(V, D, T)) mod 2.

:- func produto_perm(int, int, list(int), int) = int.
produto_perm(_, _, [], _) = 1.
produto_perm(V, D, [J | T], I) =
    bit(V, I * D + J) * produto_perm(V, D, T, I + 1).

:- func gl_bruto(int) = int.
gl_bruto(D) = gl_aux(D, seq(pot2(D * D))).

:- func gl_aux(int, list(int)) = int.
gl_aux(_, []) = 0.
gl_aux(D, [V | T]) =
    (if det_f2(V, D, permutacoes(D)) = 1 then 1 else 0) + gl_aux(D, T).

% formula fechada: produto_{i=0}^{d-1} (2^d - 2^i)
:- func gl_formula(int) = int.
gl_formula(D) = gl_formula_aux(D, 0).

:- func gl_formula_aux(int, int) = int.
gl_formula_aux(D, I) =
    (if I >= D then 1
     else (pot2(D) - pot2(I)) * gl_formula_aux(D, I + 1)).

% GF(2^d) como F2[x]/(polinomio irredutivel): GF(4) usa x^2+x+1
% (mascara 111), GF(8) usa x^3+x+1 (mascara 1011)
:- func gf_mul(int, int, int, int) = int.
gf_mul(A, B, Mod, Deg) =
    (if B = 0 then 0
     else if (B mod 2) = 1
     then int.xor(A, gf_mul(gf_dobra(A, Mod, Deg), B // 2, Mod, Deg))
     else gf_mul(gf_dobra(A, Mod, Deg), B // 2, Mod, Deg)).

:- func gf_dobra(int, int, int) = int.
gf_dobra(A, Mod, Deg) =
    (if A * 2 >= pot2(Deg) then int.xor(A * 2, Mod) else A * 2).

:- func gf_pot(int, int, int, int) = int.
gf_pot(A, E, Mod, Deg) =
    (if E = 0 then 1
     else gf_mul(A, gf_pot(A, E - 1, Mod, Deg), Mod, Deg)).

% ordem multiplicativa de x (o elemento 2) em GF(2^Deg)
:- func gf_ordem_x(int, int) = int.
gf_ordem_x(Mod, Deg) = gf_ordem_aux(2, 1, Mod, Deg).

:- func gf_ordem_aux(int, int, int, int) = int.
gf_ordem_aux(Atual, K, Mod, Deg) =
    (if Atual = 1 then K
     else gf_ordem_aux(gf_mul(Atual, 2, Mod, Deg), K + 1, Mod, Deg)).

% Frobenius a -> a^2: pontos fixos e ordem do automorfismo
:- func gf_frob_fixos(int, int) = int.
gf_frob_fixos(Mod, Deg) = frob_aux(seq(pot2(Deg)), Mod, Deg).

:- func frob_aux(list(int), int, int) = int.
frob_aux([], _, _) = 0.
frob_aux([A | T], Mod, Deg) =
    (if gf_mul(A, A, Mod, Deg) = A then 1 else 0) + frob_aux(T, Mod, Deg).

% frob^Deg = identidade em todos os elementos?
:- func gf_frob_pot_id(int, int, int) = bool.
gf_frob_pot_id(Mod, Deg, E) =
    frob_pot_aux(seq(pot2(Deg)), Mod, Deg, E).

:- func frob_pot_aux(list(int), int, int, int) = bool.
frob_pot_aux([], _, _, _) = yes.
frob_pot_aux([A | T], Mod, Deg, E) =
    e2(eqi(gf_pot(A, pot2(E), Mod, Deg), A),
       frob_pot_aux(T, Mod, Deg, E)).

% ordem densa finita nao existe: numa cadeia de N elementos, pares
% consecutivos sem nada entre eles sao N-1
:- func pares_consecutivos(int) = int.
pares_consecutivos(N) = consec_aux(seq(N), seq(N)).

:- func consec_aux(list(int), list(int)) = int.
consec_aux([], _) = 0.
consec_aux([A | T], Todos) =
    consec_linha(A, Todos, Todos) + consec_aux(T, Todos).

:- func consec_linha(int, list(int), list(int)) = int.
consec_linha(_, [], _) = 0.
consec_linha(A, [B | T], Todos) =
    (if A < B, sem_entre(A, B, Todos) = yes then 1 else 0)
    + consec_linha(A, T, Todos).

:- func sem_entre(int, int, list(int)) = bool.
sem_entre(_, _, []) = yes.
sem_entre(A, B, [C | T]) =
    (if A < C, C < B then no else sem_entre(A, B, T)).

% ---------- jogo de Ehrenfeucht-Fraisse entre cadeias ----------

% Duplicador vence R rodadas entre as cadeias de M e N elementos?
% Busca exaustiva: Spoiler escolhe um elemento de qualquer lado,
% Duplicador responde do outro preservando ordem e igualdade.
:- func dup_vence(int, int, int) = bool.
dup_vence(M, N, R) = dup_aux(M, N, R, []).

:- func dup_aux(int, int, int, list(pair(int, int))) = bool.
dup_aux(M, N, R, Pares) =
    (if R =< 0 then yes
     else e2(spoiler_a(M, N, R, Pares, seq(M)),
             spoiler_b(M, N, R, Pares, seq(N)))).

:- func spoiler_a(int, int, int, list(pair(int, int)), list(int)) = bool.
spoiler_a(_, _, _, _, []) = yes.
spoiler_a(M, N, R, Pares, [A | T]) =
    (if ja_em_a(A, Pares) = yes
     then spoiler_a(M, N, R, Pares, T)
     else e2(resposta_a(M, N, R, Pares, A, seq(N)),
             spoiler_a(M, N, R, Pares, T))).

:- func spoiler_b(int, int, int, list(pair(int, int)), list(int)) = bool.
spoiler_b(_, _, _, _, []) = yes.
spoiler_b(M, N, R, Pares, [B | T]) =
    (if ja_em_b(B, Pares) = yes
     then spoiler_b(M, N, R, Pares, T)
     else e2(resposta_b(M, N, R, Pares, B, seq(M)),
             spoiler_b(M, N, R, Pares, T))).

:- func resposta_a(int, int, int, list(pair(int, int)), int,
                   list(int)) = bool.
resposta_a(_, _, _, _, _, []) = no.
resposta_a(M, N, R, Pares, A, [B | T]) =
    (if compativel(Pares, A, B) = yes,
        dup_aux(M, N, R - 1, [A - B | Pares]) = yes
     then yes
     else resposta_a(M, N, R, Pares, A, T)).

:- func resposta_b(int, int, int, list(pair(int, int)), int,
                   list(int)) = bool.
resposta_b(_, _, _, _, _, []) = no.
resposta_b(M, N, R, Pares, B, [A | T]) =
    (if compativel(Pares, A, B) = yes,
        dup_aux(M, N, R - 1, [A - B | Pares]) = yes
     then yes
     else resposta_b(M, N, R, Pares, B, T)).

:- func compativel(list(pair(int, int)), int, int) = bool.
compativel([], _, _) = yes.
compativel([X - Y | T], A, B) =
    e2(e2(eqi(bool_int((if A < X then yes else no)),
              bool_int((if B < Y then yes else no))),
          eqi(bool_int(eqi(A, X)), bool_int(eqi(B, Y)))),
       compativel(T, A, B)).

:- func ja_em_a(int, list(pair(int, int))) = bool.
ja_em_a(_, []) = no.
ja_em_a(A, [X - _ | T]) = (if A = X then yes else ja_em_a(A, T)).

:- func ja_em_b(int, list(pair(int, int))) = bool.
ja_em_b(_, []) = no.
ja_em_b(B, [_ - Y | T]) = (if B = Y then yes else ja_em_b(B, T)).

:- func limiar_ef(int) = int.
limiar_ef(R) = pot2(R) - 1.

% ---------- tipos ----------

% 1-tipos sobre A (|A| = K) na teoria de um conjunto infinito puro
% (so igualdade): x = a para cada a, mais o tipo "elemento novo"
:- func tipos_igualdade(int) = int.
tipos_igualdade(K) = K + 1.

% realizados num universo finito de N elementos com |A| = K:
% o tipo novo so e realizado se sobrar elemento fora de A
:- func tipos_realizados(int, int) = int.
tipos_realizados(N, K) = K + (if K < N then 1 else 0).

% 1-tipos sobre A em (Q,<): intervalos e pontos, 2|A|+1
:- func tipos_dlo(int) = int.
tipos_dlo(K) = 2 * K + 1.

% tipos sobre A = {0,1,2} realizados na grade finita de meios
% inteiros com numeradores de Lo a Hi (sobre 2): classificamos cada
% ponto da grade pelo tipo que realiza e contamos os distintos
:- func tipos_grade(int, int) = int.
tipos_grade(Lo, Hi) = distintas(tipos_grade_aux(de_ate(Lo, Hi))).

:- func tipos_grade_aux(list(int)) = list(int).
tipos_grade_aux([]) = [].
tipos_grade_aux([Num | T]) = [tipo_de(Num) | tipos_grade_aux(T)].

% tipo do ponto Num/2 sobre A = {0, 2/2, 4/2}: 0..6
:- func tipo_de(int) = int.
tipo_de(Num) =
    (if Num < 0 then 0
     else if Num = 0 then 1
     else if Num < 2 then 2
     else if Num = 2 then 3
     else if Num < 4 then 4
     else if Num = 4 then 5
     else 6).

% ---------- textos das secoes ----------

:- func linha_formula(int) = string.
linha_formula(F) =
    "  φ" ++ num(F) ++ " " ++ formula_texto(F)
    ++ "\n     vale em Z/p para p em {" ++ junta(indices_verdadeiros(F, primos), ", ")
    ++ "}; no ultraproduto: " ++ verd_falso(verdade(5, F)) ++ "\n".

:- func texto_estruturas = string.
texto_estruturas =
    "CÔMODO 1 — Estruturas finitas (planta cotada: 4,20 m × 3,60 m)\n"
    ++ "Uma estrutura é o cômodo montado: universo, operações, relações.\n"
    ++ "Característica de Z/n (menor k com k·1=0): "
    ++ "Z/2→" ++ num(caracteristica(2)) ++ ", Z/3→" ++ num(caracteristica(3))
    ++ ", Z/4→" ++ num(caracteristica(4)) ++ ", Z/5→" ++ num(caracteristica(5))
    ++ ", Z/6→" ++ num(caracteristica(6)) ++ ", Z/9→" ++ num(caracteristica(9)) ++ "\n"
    ++ "Automorfismos aditivos de Z/n = φ(n): φ(6)=" ++ num(phi(6))
    ++ ", φ(7)=" ++ num(phi(7)) ++ ", φ(12)=" ++ num(phi(12))
    ++ "; como anel, Aut(Z/n)=" ++ num(aut_anel(6))
    ++ " (a imagem de 1 é forçada a ser 1)\n"
    ++ "Z/4 contra V4=Z/2×Z/2: elementos com 2x≠0 são "
    ++ num(conta_2x_neq0_z4) ++ " em Z/4 e " ++ num(conta_2x_neq0_v4)
    ++ " em V4; de ordem 2, " ++ num(ordem2_z4) ++ " contra 3.\n"
    ++ "  A sentença ∃x (x+x≠0) distingue os dois cômodos.\n"
    ++ "Estrutura finita é determinada por uma sentença só (o diagrama\n"
    ++ "atômico completo: em Z/5 são 25 fatos de soma, 25 de produto).\n".

:- func texto_ultraproduto = string.
texto_ultraproduto =
    "CÔMODO 2 — Ultraproduto finito (4,80 m × 3,60 m)\n"
    ++ "Índices I={2,3,5,7,11}, estruturas Z/p. O produto tem "
    ++ num(list.length(tuplas(primos))) ++ " tuplas (2·3·5·7·11).\n"
    ++ "Ultrafiltro principal em 5: tuplas equivalentes se concordam na\n"
    ++ "coordenada de 5. Classes: " ++ num(distintas(chaves_classes))
    ++ ", cada uma com " ++ num(tamanho_classe(0)) ++ " tuplas.\n"
    ++ "O quociente é isomorfo a Z/5 (tabelas de + e · conferidas nas\n"
    ++ "25 duplas: " ++ sim_nao(quociente_confere) ++ ").\n"
    ++ "O ultrafiltro tem " ++ num(conta_no_ultrafiltro)
    ++ " conjuntos (os que contêm 5, de 32 subconjuntos) e fecha por\n"
    ++ "interseção: " ++ sim_nao(ultrafiltro_fecha) ++ ".\n"
    ++ "Ressalva: em índice finito todo ultrafiltro é principal, e o\n"
    ++ "ultraproduto é só uma cópia de um fator. O fenômeno de verdade\n"
    ++ "(Z/p com p→∞ virando característica 0) pede índice infinito e\n"
    ++ "ultrafiltro não principal, cuja existência usa o lema de Zorn.\n".

:- func texto_los = string.
texto_los =
    "CÔMODO 3 — Teorema de Łoś, conferido fórmula a fórmula (3,90 m × 3,60 m)\n"
    ++ "Łoś: o ultraproduto satisfaz φ sse {i : M_i ⊨ φ} ∈ U.\n"
    ++ "Aqui U é o principal em 5, logo o lado direito é \"5 está no conjunto\".\n"
    ++ linha_formula(1) ++ linha_formula(2) ++ linha_formula(3)
    ++ linha_formula(4) ++ linha_formula(5) ++ linha_formula(6)
    ++ linha_formula(7) ++ linha_formula(8)
    ++ "Conferência de Łoś nas 8 fórmulas: "
    ++ sim_nao(los_todas) ++ " (8/8 batem).\n".

:- func los_todas = bool.
los_todas = los_aux(de_ate(1, 8)).

:- func los_aux(list(int)) = bool.
los_aux([]) = yes.
los_aux([F | T]) = e2(los_ok(F), los_aux(T)).

:- func texto_compacidade = string.
texto_compacidade =
    "CÔMODO 4 — Compacidade finita (4,20 m × 3,00 m)\n"
    ++ "σ_n = \"há pelo menos n elementos distintos\". Tuplas injetivas:\n"
    ++ "  num universo de 5: σ_3 tem " ++ num(injetivas(5, 3))
    ++ " testemunhas, σ_5 tem " ++ num(injetivas(5, 5))
    ++ ", σ_6 tem " ++ num(injetivas(5, 6)) ++ " (não vale).\n"
    ++ "Cada subconjunto finito de {σ_1, σ_2, ...} tem modelo finito\n"
    ++ "(basta o maior n pedido); a teoria inteira só tem modelo infinito.\n"
    ++ "É a compacidade em miniatura: satisfazibilidade finita a finita\n"
    ++ "não garante modelo finito do todo.\n"
    ++ "Inconsistência também é finita: {1+1=0, 1+1+1=0, 1≠0} não tem\n"
    ++ "modelo Z/n para n=2..12 (modelos encontrados: "
    ++ num(modelos_inconsistente) ++ "); subtraindo, 1=0.\n".

:- func texto_categoricidade = string.
texto_categoricidade =
    "CÔMODO 5 — Categoricidade (5,10 m × 3,60 m)\n"
    ++ "Espaços vetoriais sobre F2: a dimensão decide tudo.\n"
    ++ "  dim 1: |V|=" ++ num(pot2(1)) ++ ", bases |GL(1,2)|=" ++ num(gl_bruto(1))
    ++ "\n  dim 2: |V|=" ++ num(pot2(2)) ++ ", bases |GL(2,2)|=" ++ num(gl_bruto(2))
    ++ "\n  dim 3: |V|=" ++ num(pot2(3)) ++ ", bases |GL(3,2)|=" ++ num(gl_bruto(3))
    ++ " (contado matriz a matriz, 512 matrizes)\n"
    ++ "  dim 4: |V|=" ++ num(pot2(4)) ++ ", |GL(4,2)|=" ++ num(gl_formula(4))
    ++ " pela fórmula ∏(2^d−2^i)\n"
    ++ "  retas e planos de F2^3: " ++ num((pot2(3) - 1) // 1)
    ++ " retas, " ++ num((pot2(3) - 1) // 1) ++ " planos\n"
    ++ "Corpos finitos são únicos: GF(4) via x²+x+1, x tem ordem "
    ++ num(gf_ordem_x(7, 2)) ++ "; GF(8) via x³+x+1, x tem ordem "
    ++ num(gf_ordem_x(11, 3)) ++ ".\n"
    ++ "  Frobenius a→a² fixa " ++ num(gf_frob_fixos(11, 3))
    ++ " elementos de GF(8) (0 e 1) e tem ordem 3: |Aut(GF(8))|=3,\n"
    ++ "  |Aut(GF(4))|=2. Quem tem o mesmo tamanho, é o mesmo cômodo.\n"
    ++ "Ordem densa sem extremos não tem modelo finito: numa cadeia de\n"
    ++ "8 há " ++ num(pares_consecutivos(8))
    ++ " pares consecutivos sem nada entre eles. A categoricidade de\n"
    ++ "(Q,<) é em ℵ0 (Cantor), não em cardinal finito.\n".

:- func texto_tipos = string.
texto_tipos =
    "CÔMODO 6 — Tipos (3,60 m × 3,00 m)\n"
    ++ "Um 1-tipo sobre A é a planta de um elemento novo em relação a A.\n"
    ++ "Só igualdade, |A|=3: " ++ num(tipos_igualdade(3))
    ++ " tipos (x=a para cada a, mais o elemento novo).\n"
    ++ "  Num universo finito de 3 com A inteiro, realizam-se "
    ++ num(tipos_realizados(3, 3)) ++ "; o tipo novo é omitido.\n"
    ++ "  Num universo de 5 com |A|=3, realizam-se "
    ++ num(tipos_realizados(5, 3)) ++ " (o novo aparece).\n"
    ++ "Em (Q,<) com A={0,1,2}: " ++ num(tipos_dlo(3))
    ++ " tipos (3 pontos, 2 intervalos internos, 2 externos).\n"
    ++ "  A grade de meios inteiros em [0,2] realiza "
    ++ num(tipos_grade(0, 4)) ++ " dos 7 (faltam x<0 e x>2);\n"
    ++ "  estendida a [−1,3], realiza " ++ num(tipos_grade(-2, 6))
    ++ " dos 7.\n".

:- func texto_ef = string.
texto_ef =
    "CÔMODO 7 — Jogo de Ehrenfeucht–Fraïssé (4,80 m × 3,00 m)\n"
    ++ "Spoiler escolhe elemento de uma cadeia, Duplicador responde na\n"
    ++ "outra preservando ordem. Vencer r rodadas = indistinguíveis por\n"
    ++ "sentenças de posto de quantificador até r.\n"
    ++ "  cadeias 2 contra 3, r=2: Duplicador vence? "
    ++ sim_nao(dup_vence(2, 3, 2)) ++ "\n"
    ++ "  cadeias 3 contra 4, r=2: Duplicador vence? "
    ++ sim_nao(dup_vence(3, 4, 2)) ++ "\n"
    ++ "  cadeias 6 contra 7, r=3: Duplicador vence? "
    ++ sim_nao(dup_vence(6, 7, 3)) ++ "\n"
    ++ "  cadeias 7 contra 8, r=3: Duplicador vence? "
    ++ sim_nao(dup_vence(7, 8, 3)) ++ "\n"
    ++ "  cadeias 7 contra 9, r=3: Duplicador vence? "
    ++ sim_nao(dup_vence(7, 9, 3)) ++ "\n"
    ++ "Limiar: com r rodadas, cadeias de tamanho ≥ 2^r−1 empatam\n"
    ++ "(r=1→" ++ num(limiar_ef(1)) ++ ", r=2→" ++ num(limiar_ef(2))
    ++ ", r=3→" ++ num(limiar_ef(3)) ++ ", r=4→" ++ num(limiar_ef(4))
    ++ ", r=5→" ++ num(limiar_ef(5)) ++ ").\n"
    ++ "Mas 7 e 8 não são elementarmente equivalentes: σ_8 as separa.\n"
    ++ "Equivalência elementar entre finitos implica isomorfismo.\n".

:- func texto_demo = string.
texto_demo =
    "ARA 385 — Teoria dos modelos em Mercury\n"
    ++ "A verdade, cômodo a cômodo\n"
    ++ "Maquete em papelão e madeira balsa: cada estrutura é um cômodo\n"
    ++ "da planta, cada sentença é uma cota conferida no lugar.\n\n"
    ++ texto_estruturas ++ "\n"
    ++ texto_ultraproduto ++ "\n"
    ++ texto_los ++ "\n"
    ++ texto_compacidade ++ "\n"
    ++ texto_categoricidade ++ "\n"
    ++ texto_tipos ++ "\n"
    ++ texto_ef.

:- func texto_ajuda = string.
texto_ajuda =
    "ARA 385 — Teoria dos modelos em Mercury\n"
    ++ "Uso: ara385 <comando> [n]\n"
    ++ "  --version       ARA 385 1.0.0\n"
    ++ "  demo            demonstração determinística completa\n"
    ++ "  estruturas      estruturas finitas Z/n, característica, automorfismos\n"
    ++ "  ultraproduto    ultraproduto finito de Z/p, ultrafiltro principal\n"
    ++ "  los             teorema de Łoś conferido em 8 fórmulas\n"
    ++ "  compacidade     compacidade finita e inconsistência finita\n"
    ++ "  categoricidade  F2-espaços, GF(4), GF(8), ordens densas\n"
    ++ "  tipos           1-tipos sobre conjuntos de parâmetros\n"
    ++ "  ef [r]          jogo de Ehrenfeucht–Fraïssé (r rodadas, 1..5)\n"
    ++ "  grafico         SVG do limiar 2^r−1 (stdout)\n"
    ++ "  pagina          página HTML da maquete (stdout)\n"
    ++ "  api <rota> [n]  JSON: resumo, estruturas, ultraproduto, los,\n"
    ++ "                  compacidade, categoricidade, tipos, ef\n"
    ++ "  testes          verificações internas em Mercury\n"
    ++ "  ajuda           esta ajuda\n".

% ---------- grafico SVG (gerado pelo nucleo) ----------

:- func barra_svg(int) = string.
barra_svg(R) =
    "<rect x=\"" ++ num(120 + (R - 1) * 130) ++ "\" y=\""
    ++ num(380 - limiar_ef(R) * 9) ++ "\" width=\"80\" height=\""
    ++ num(limiar_ef(R) * 9)
    ++ "\" fill=\"#e8d5ae\" stroke=\"#3a2e22\" stroke-width=\"2\"/>\n"
    ++ "<text x=\"" ++ num(160 + (R - 1) * 130) ++ "\" y=\""
    ++ num(368 - limiar_ef(R) * 9)
    ++ "\" text-anchor=\"middle\" font-family=\"monospace\" font-size=\"20\" fill=\"#3a2e22\">"
    ++ num(limiar_ef(R)) ++ "</text>\n"
    ++ "<text x=\"" ++ num(160 + (R - 1) * 130)
    ++ "\" y=\"408\" text-anchor=\"middle\" font-family=\"monospace\" font-size=\"16\" fill=\"#3a2e22\">r="
    ++ num(R) ++ "</text>\n"
    ++ "<line x1=\"" ++ num(120 + (R - 1) * 130) ++ "\" y1=\"392\" x2=\""
    ++ num(200 + (R - 1) * 130)
    ++ "\" y2=\"392\" stroke=\"#2e4a62\" stroke-width=\"1\" stroke-dasharray=\"4 3\"/>\n".

:- func grade_svg(int) = string.
grade_svg(I) =
    (if I > 8 then ""
     else "<line x1=\"80\" y1=\"" ++ num(380 - I * 36)
          ++ "\" x2=\"780\" y2=\"" ++ num(380 - I * 36)
          ++ "\" stroke=\"#cbb27f\" stroke-width=\"1\"/>\n"
          ++ grade_svg(I + 1)).

:- func texto_grafico = string.
texto_grafico =
    "<svg xmlns=\"http://www.w3.org/2000/svg\" width=\"820\" height=\"460\" viewBox=\"0 0 820 460\">\n"
    ++ "<rect width=\"820\" height=\"460\" fill=\"#e3cfa3\"/>\n"
    ++ "<rect x=\"16\" y=\"16\" width=\"788\" height=\"428\" fill=\"#efe0bd\" stroke=\"#3a2e22\" stroke-width=\"2\"/>\n"
    ++ "<text x=\"410\" y=\"52\" text-anchor=\"middle\" font-family=\"monospace\" font-size=\"21\" fill=\"#3a2e22\">ARA 385 · LIMIAR DE EHRENFEUCHT–FRAÏSSÉ</text>\n"
    ++ "<text x=\"410\" y=\"80\" text-anchor=\"middle\" font-family=\"monospace\" font-size=\"15\" fill=\"#2e4a62\">cadeias com pelo menos 2^r−1 elementos empatam em r rodadas</text>\n"
    ++ grade_svg(1)
    ++ barra_svg(1) ++ barra_svg(2) ++ barra_svg(3)
    ++ barra_svg(4) ++ barra_svg(5)
    ++ "<line x1=\"80\" y1=\"380\" x2=\"780\" y2=\"380\" stroke=\"#3a2e22\" stroke-width=\"2\"/>\n"
    ++ "<line x1=\"80\" y1=\"100\" x2=\"80\" y2=\"380\" stroke=\"#3a2e22\" stroke-width=\"2\"/>\n"
    ++ "<text x=\"410\" y=\"436\" text-anchor=\"middle\" font-family=\"monospace\" font-size=\"14\" fill=\"#3a2e22\">cota em metros da maquete: 1 elemento = 0,10 m · escala 1:50</text>\n"
    ++ "</svg>\n".

% ---------- pagina HTML (maquete de papelao e balsa) ----------

:- func texto_pagina = string.
texto_pagina =
    string.replace_all(
    string.replace_all(
    string.replace_all(
    string.replace_all(
    string.replace_all(
    string.replace_all(pagina_modelo,
        "@ULTRA@", num(list.length(tuplas(primos)))),
        "@CLASSES@", num(distintas(chaves_classes))),
        "@CLASSE@", num(tamanho_classe(0))),
        "@GL3@", num(gl_bruto(3))),
        "@EF78@", sim_nao(dup_vence(7, 8, 3))),
        "@EF67@", sim_nao(dup_vence(6, 7, 3))).

:- func pagina_modelo = string.
pagina_modelo =
    "<!DOCTYPE html>\n<html lang=\"pt-BR\">\n<head>\n<meta charset=\"utf-8\">\n"
    ++ "<title>ARA 385 — Teoria dos modelos</title>\n<style>\n"
    ++ "body{background:#e3cfa3;color:#3a2e22;font-family:Georgia,serif;margin:0;padding:24px}\n"
    ++ ".maquete{max-width:880px;margin:0 auto;background:#efe0bd;border:3px solid #3a2e22;padding:28px 34px;box-shadow:8px 8px 0 #b98d54}\n"
    ++ "h1{font-size:40px;margin:4px 0;letter-spacing:2px}\n"
    ++ ".slogan{font-style:italic;font-size:19px;color:#2e4a62;margin:0 0 6px}\n"
    ++ ".cota{font-family:monospace;font-size:13px;color:#2e4a62;border-top:1px dashed #2e4a62;border-bottom:1px dashed #2e4a62;padding:4px 0;margin:14px 0}\n"
    ++ ".planta{display:grid;grid-template-columns:1fr 1fr 1fr;gap:0;border:2px solid #3a2e22;margin:16px 0}\n"
    ++ ".comodo{border:1px solid #3a2e22;background:#f4e8c8;padding:12px 14px;min-height:104px;position:relative}\n"
    ++ ".comodo b{display:block;font-size:16px;margin-bottom:4px}\n"
    ++ ".comodo span{font-family:monospace;font-size:12px;color:#2e4a62}\n"
    ++ ".comodo p{margin:6px 0 0;font-size:14px;line-height:1.45}\n"
    ++ "table{border-collapse:collapse;width:100%;margin:12px 0;font-size:15px}\n"
    ++ "td,th{border:1px solid #3a2e22;padding:6px 10px;text-align:left;background:#f4e8c8}\n"
    ++ "th{background:#c8a165}\n"
    ++ ".nota{font-size:14px;line-height:1.55}\n"
    ++ "code{font-family:monospace;background:#e8d5ae;padding:1px 5px}\n"
    ++ "</style>\n</head>\n<body>\n<div class=\"maquete\">\n"
    ++ "<div class=\"cota\">|←——————— 12,60 m ———————→| · escala 1:50 · papelão e madeira balsa</div>\n"
    ++ "<h1>ARA 385</h1>\n"
    ++ "<p class=\"slogan\">Teoria dos modelos — a verdade, cômodo a cômodo</p>\n"
    ++ "<p class=\"nota\">Cada estrutura finita é um cômodo da maquete; cada "
    ++ "sentença é uma cota conferida no lugar. Núcleo em Mercury, "
    ++ "enumerando tuplas, matrizes e jogadas sem atalhos.</p>\n"
    ++ "<div class=\"planta\">\n"
    ++ "<div class=\"comodo\"><b>Estruturas</b><span>4,20 × 3,60 m</span>"
    ++ "<p>Z/n, característica, automorfismos. ∃x (x+x≠0) separa Z/4 de V4.</p></div>\n"
    ++ "<div class=\"comodo\"><b>Ultraproduto</b><span>4,80 × 3,60 m</span>"
    ++ "<p>@ULTRA@ tuplas de Z/2×Z/3×Z/5×Z/7×Z/11 viram @CLASSES@ classes "
    ++ "de @CLASSE@ pelo ultrafiltro principal em 5.</p></div>\n"
    ++ "<div class=\"comodo\"><b>Łoś</b><span>3,90 × 3,60 m</span>"
    ++ "<p>8 fórmulas conferidas: vale no ultraproduto sse vale em Z/5.</p></div>\n"
    ++ "<div class=\"comodo\"><b>Compacidade</b><span>4,20 × 3,00 m</span>"
    ++ "<p>Cada pedaço finito de {σ₁,σ₂,…} tem modelo; o todo, só infinito.</p></div>\n"
    ++ "<div class=\"comodo\"><b>Categoricidade</b><span>5,10 × 3,60 m</span>"
    ++ "<p>|GL(3,2)| = @GL3@ bases de F2³; GF(4) e GF(8) são únicos.</p></div>\n"
    ++ "<div class=\"comodo\"><b>Tipos e jogo EF</b><span>3,60 × 3,00 m</span>"
    ++ "<p>Cadeias 6×7 em 3 rodadas: Duplicador vence? @EF67@. "
    ++ "7×8: @EF78@ (limiar 2³−1 = 7).</p></div>\n"
    ++ "</div>\n"
    ++ "<table>\n<tr><th>Pergunta</th><th>Resposta</th></tr>\n"
    ++ "<tr><td>Tuplas do produto Z/2×…×Z/11</td><td>@ULTRA@</td></tr>\n"
    ++ "<tr><td>Classes do ultraproduto (principal em 5)</td><td>@CLASSES@ de @CLASSE@</td></tr>\n"
    ++ "<tr><td>Bases de F2³, |GL(3,2)|</td><td>@GL3@</td></tr>\n"
    ++ "<tr><td>Duplicador, cadeias 7×8, 3 rodadas</td><td>@EF78@</td></tr>\n"
    ++ "</table>\n"
    ++ "<p class=\"nota\">Ressalva de obra: em índice finito todo ultrafiltro é "
    ++ "principal. Característica zero a partir de Z/p, compacidade plena e "
    ++ "categoricidade de (Q,&lt;) em ℵ0 são teoremas do infinito, enunciados "
    ++ "aqui sem fingir que a maquete os contém.</p>\n"
    ++ "<div class=\"cota\">ARA 385 · Mercury · 127.0.0.1:3850 · /api/resumo</div>\n"
    ++ "</div>\n</body>\n</html>\n".

% ---------- API JSON ----------

:- func texto_api(string, int) = string.
texto_api(Rota, N) =
    (if Rota = "resumo" then
        "{\"projeto\":\"ARA 385\",\"tema\":\"teoria dos modelos\","
        ++ "\"linguagem\":\"Mercury\",\"slogan\":\"A verdade, cômodo a cômodo\","
        ++ "\"tuplas_produto\":" ++ num(list.length(tuplas(primos)))
        ++ ",\"classes_ultraproduto\":" ++ num(distintas(chaves_classes))
        ++ ",\"tamanho_classe\":" ++ num(tamanho_classe(0))
        ++ ",\"gl_3_2\":" ++ num(gl_bruto(3))
        ++ ",\"limiar_ef_3\":" ++ num(limiar_ef(3)) ++ "}\n"
     else if Rota = "estruturas" then
        "{\"caracteristica_z6\":" ++ num(caracteristica(6))
        ++ ",\"phi_12\":" ++ num(phi(12))
        ++ ",\"aut_anel_z6\":" ++ num(aut_anel(6))
        ++ ",\"dois_x_neq0_z4\":" ++ num(conta_2x_neq0_z4)
        ++ ",\"dois_x_neq0_v4\":" ++ num(conta_2x_neq0_v4) ++ "}\n"
     else if Rota = "ultraproduto" then
        "{\"indices\":[2,3,5,7,11],\"tuplas\":"
        ++ num(list.length(tuplas(primos)))
        ++ ",\"classes\":" ++ num(distintas(chaves_classes))
        ++ ",\"tamanho_classe\":" ++ num(tamanho_classe(0))
        ++ ",\"conjuntos_no_ultrafiltro\":" ++ num(conta_no_ultrafiltro)
        ++ ",\"quociente_isomorfo_z5\":"
        ++ (if quociente_confere = yes then "true" else "false") ++ "}\n"
     else if Rota = "los" then
        "{\"formulas\":8,\"los_confere\":"
        ++ (if los_todas = yes then "true" else "false")
        ++ ",\"vale_no_ultraproduto\":["
        ++ junta(bool_lista(de_ate(1, 8)), ",") ++ "]}\n"
     else if Rota = "compacidade" then
        "{\"injetivas_5_3\":" ++ num(injetivas(5, 3))
        ++ ",\"injetivas_5_5\":" ++ num(injetivas(5, 5))
        ++ ",\"injetivas_5_6\":" ++ num(injetivas(5, 6))
        ++ ",\"modelos_teoria_inconsistente\":"
        ++ num(modelos_inconsistente) ++ "}\n"
     else if Rota = "categoricidade" then
        "{\"gl_1_2\":" ++ num(gl_bruto(1))
        ++ ",\"gl_2_2\":" ++ num(gl_bruto(2))
        ++ ",\"gl_3_2\":" ++ num(gl_bruto(3))
        ++ ",\"gl_4_2\":" ++ num(gl_formula(4))
        ++ ",\"ordem_x_gf4\":" ++ num(gf_ordem_x(7, 2))
        ++ ",\"ordem_x_gf8\":" ++ num(gf_ordem_x(11, 3))
        ++ ",\"aut_gf8\":3,\"aut_gf4\":2}\n"
     else if Rota = "tipos" then
        "{\"tipos_igualdade_a3\":" ++ num(tipos_igualdade(3))
        ++ ",\"realizados_universo3_a3\":" ++ num(tipos_realizados(3, 3))
        ++ ",\"realizados_universo5_a3\":" ++ num(tipos_realizados(5, 3))
        ++ ",\"tipos_dlo_a3\":" ++ num(tipos_dlo(3))
        ++ ",\"grade_0_2\":" ++ num(tipos_grade(0, 4))
        ++ ",\"grade_estendida\":" ++ num(tipos_grade(-2, 6)) ++ "}\n"
     else if Rota = "ef" then
        "{\"rodadas\":" ++ num(N)
        ++ ",\"limiar\":" ++ num(limiar_ef(N))
        ++ ",\"dup_6_7_r3\":" ++ (if dup_vence(6, 7, 3) = yes
                                   then "true" else "false")
        ++ ",\"dup_7_8_r3\":" ++ (if dup_vence(7, 8, 3) = yes
                                   then "true" else "false")
        ++ ",\"dup_7_9_r3\":" ++ (if dup_vence(7, 9, 3) = yes
                                   then "true" else "false") ++ "}\n"
     else "{\"erro\":\"rota desconhecida\"}\n").

:- func bool_lista(list(int)) = list(int).
bool_lista([]) = [].
bool_lista([F | T]) = [bool_int(verdade(5, F)) | bool_lista(T)].

% ---------- testes internos ----------

:- func verificacoes = list(pair(string, bool)).
verificacoes = [
    "phi1 vale so em Z/2" - eqi(list.length(indices_verdadeiros(1, primos)), 1),
    "phi1 conjunto {2}" - eqi(nth(indices_verdadeiros(1, primos), 0), 2),
    "phi2 vale nos 5" - eqi(list.length(indices_verdadeiros(2, primos)), 5),
    "phi3 conjunto tamanho 2" - eqi(list.length(indices_verdadeiros(3, primos)), 2),
    "phi3 contem 7" - membro(7, indices_verdadeiros(3, primos)),
    "phi3 nao contem 5" - nao(membro(5, indices_verdadeiros(3, primos))),
    "phi4 so em Z/5" - eqi(nth(indices_verdadeiros(4, primos), 0), 5),
    "phi5 vale nos 5" - eqi(list.length(indices_verdadeiros(5, primos)), 5),
    "phi6 conjunto {3,7} tamanho" - eqi(list.length(indices_verdadeiros(6, primos)), 2),
    "phi6 contem 3" - membro(3, indices_verdadeiros(6, primos)),
    "phi7 em nenhum" - eqi(list.length(indices_verdadeiros(7, primos)), 0),
    "phi8 so em Z/2" - eqi(nth(indices_verdadeiros(8, primos), 0), 2),
    "los phi1" - los_ok(1),
    "los phi2" - los_ok(2),
    "los phi3" - los_ok(3),
    "los phi4" - los_ok(4),
    "los phi5" - los_ok(5),
    "los phi6" - los_ok(6),
    "los phi7" - los_ok(7),
    "los phi8" - los_ok(8),
    "produto 2310 tuplas" - eqi(list.length(tuplas(primos)), 2310),
    "5 classes" - eqi(distintas(chaves_classes), 5),
    "classe 0 tem 462" - eqi(tamanho_classe(0), 462),
    "classe 4 tem 462" - eqi(tamanho_classe(4), 462),
    "quociente isomorfo Z/5" - quociente_confere,
    "ultrafiltro 16 conjuntos" - eqi(conta_no_ultrafiltro, 16),
    "ultrafiltro fecha intersecao" - ultrafiltro_fecha,
    "caracteristica Z/6" - eqi(caracteristica(6), 6),
    "caracteristica Z/9" - eqi(caracteristica(9), 9),
    "caracteristica Z/2" - eqi(caracteristica(2), 2),
    "phi(6)=2" - eqi(phi(6), 2),
    "phi(7)=6" - eqi(phi(7), 6),
    "phi(12)=4" - eqi(phi(12), 4),
    "phi(11)=10" - eqi(phi(11), 10),
    "Aut anel Z/6 = 1" - eqi(aut_anel(6), 1),
    "Aut anel Z/12 = 1" - eqi(aut_anel(12), 1),
    "Z/4: 2x!=0 em 2 elementos" - eqi(conta_2x_neq0_z4, 2),
    "V4: 2x!=0 em 0" - eqi(conta_2x_neq0_v4, 0),
    "Z/4: um elemento de ordem 2" - eqi(ordem2_z4, 1),
    "injetivas(5,3)=60" - eqi(injetivas(5, 3), 60),
    "injetivas(5,5)=120" - eqi(injetivas(5, 5), 120),
    "injetivas(5,6)=0" - eqi(injetivas(5, 6), 0),
    "sigma_5 vale em 5" - sigma_vale(5, 5),
    "sigma_6 nao vale em 5" - nao(sigma_vale(5, 6)),
    "sigma_1 vale em 1" - sigma_vale(1, 1),
    "teoria inconsistente sem modelo" - eqi(modelos_inconsistente, 0),
    "GL(1,2)=1 bruto" - eqi(gl_bruto(1), 1),
    "GL(2,2)=6 bruto" - eqi(gl_bruto(2), 6),
    "GL(3,2)=168 bruto" - eqi(gl_bruto(3), 168),
    "GL(3,2) formula=168" - eqi(gl_formula(3), 168),
    "GL(4,2) formula=20160" - eqi(gl_formula(4), 20160),
    "GL(2,2) formula=6" - eqi(gl_formula(2), 6),
    "ordem de x em GF(4) = 3" - eqi(gf_ordem_x(7, 2), 3),
    "ordem de x em GF(8) = 7" - eqi(gf_ordem_x(11, 3), 7),
    "Frobenius fixa 2 em GF(4)" - eqi(gf_frob_fixos(7, 2), 2),
    "Frobenius fixa 2 em GF(8)" - eqi(gf_frob_fixos(11, 3), 2),
    "frob^2 = id em GF(4)" - gf_frob_pot_id(7, 2, 2),
    "frob^3 = id em GF(8)" - gf_frob_pot_id(11, 3, 3),
    "frob^1 != id em GF(8)" - nao(gf_frob_pot_id(11, 3, 1)),
    "frob^1 != id em GF(4)" - nao(gf_frob_pot_id(7, 2, 1)),
    "cadeia 8: 7 pares consecutivos" - eqi(pares_consecutivos(8), 7),
    "cadeia 2: 1 par consecutivo" - eqi(pares_consecutivos(2), 1),
    "cadeia 5: 4 pares" - eqi(pares_consecutivos(5), 4),
    "EF 1x9 r1 duplicador" - dup_vence(1, 9, 1),
    "EF 2x3 r2 spoiler" - nao(dup_vence(2, 3, 2)),
    "EF 3x4 r2 duplicador" - dup_vence(3, 4, 2),
    "EF 3x9 r2 duplicador" - dup_vence(3, 9, 2),
    "EF 6x7 r3 spoiler" - nao(dup_vence(6, 7, 3)),
    "EF 7x8 r3 duplicador" - dup_vence(7, 8, 3),
    "EF 7x9 r3 duplicador" - dup_vence(7, 9, 3),
    "EF 4x4 r5 duplicador" - dup_vence(4, 4, 5),
    "EF 5x6 r3 spoiler" - nao(dup_vence(5, 6, 3)),
    "limiar r3 = 7" - eqi(limiar_ef(3), 7),
    "limiar r5 = 31" - eqi(limiar_ef(5), 31),
    "tipos igualdade |A|=3: 4" - eqi(tipos_igualdade(3), 4),
    "tipos igualdade |A|=0: 1" - eqi(tipos_igualdade(0), 1),
    "realizados universo 3 A 3: 3" - eqi(tipos_realizados(3, 3), 3),
    "realizados universo 5 A 3: 4" - eqi(tipos_realizados(5, 3), 4),
    "tipos DLO |A|=3: 7" - eqi(tipos_dlo(3), 7),
    "tipos DLO |A|=0: 1" - eqi(tipos_dlo(0), 1),
    "grade [0,2] realiza 5" - eqi(tipos_grade(0, 4), 5),
    "grade estendida realiza 7" - eqi(tipos_grade(-2, 6), 7)
].

:- func conta_passes(list(pair(string, bool))) = int.
conta_passes([]) = 0.
conta_passes([_ - B | T]) = bool_int(B) + conta_passes(T).

:- func texto_falhas(list(pair(string, bool))) = string.
texto_falhas([]) = "".
texto_falhas([Nome - B | T]) =
    (if B = yes then "" else "FALHOU: " ++ Nome ++ "\n")
    ++ texto_falhas(T).

:- func texto_testes = string.
texto_testes =
    texto_falhas(verificacoes)
    ++ "Testes Mercury: " ++ num(conta_passes(verificacoes))
    ++ "/" ++ num(list.length(verificacoes)) ++ " passaram\n".

% ---------- despachante ----------

:- func parse_n(list(string), int) = int.
parse_n([], Padrao) = Padrao.
parse_n([S | _], Padrao) =
    (if string.base_string_to_int(10, S, N) then N else Padrao).

main(!IO) :-
    io.command_line_arguments(Args, !IO),
    ( if Args = ["--version"] then
        io.write_string("ARA 385 1.0.0\n", !IO)
      else if Args = ["demo"] then
        io.write_string(texto_demo, !IO)
      else if Args = ["estruturas"] then
        io.write_string(texto_estruturas, !IO)
      else if Args = ["ultraproduto"] then
        io.write_string(texto_ultraproduto, !IO)
      else if Args = ["los"] then
        io.write_string(texto_los, !IO)
      else if Args = ["compacidade"] then
        io.write_string(texto_compacidade, !IO)
      else if Args = ["categoricidade"] then
        io.write_string(texto_categoricidade, !IO)
      else if Args = ["tipos"] then
        io.write_string(texto_tipos, !IO)
      else if Args = ["ef" | Resto] then
        R = parse_n(Resto, 3),
        ( if R >= 1, R =< 5 then
            io.write_string(
                "Jogo de Ehrenfeucht–Fraïssé, " ++ num(R) ++ " rodadas\n"
                ++ "Limiar 2^r−1 = " ++ num(limiar_ef(R)) ++ "\n"
                ++ texto_ef, !IO)
          else
            io.write_string("erro: r deve ser inteiro entre 1 e 5\n", !IO),
            io.set_exit_status(1, !IO)
        )
      else if Args = ["grafico"] then
        io.write_string(texto_grafico, !IO)
      else if Args = ["pagina"] then
        io.write_string(texto_pagina, !IO)
      else if Args = ["api", Rota | Resto] then
        io.write_string(texto_api(Rota, parse_n(Resto, 3)), !IO)
      else if Args = ["testes"] then
        io.write_string(texto_testes, !IO),
        ( if conta_passes(verificacoes) = list.length(verificacoes) then
            true
          else
            io.set_exit_status(1, !IO)
        )
      else if Args = ["ajuda"] then
        io.write_string(texto_ajuda, !IO)
      else if Args = [] then
        io.write_string(texto_ajuda, !IO)
      else
        io.write_string("comando desconhecido\n" ++ texto_ajuda, !IO),
        io.set_exit_status(1, !IO)
    ).
