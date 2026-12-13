# ARA 385 — Teoria dos modelos em Mercury

![logo](assets/logo.svg)

**A verdade, cômodo a cômodo**

![demo](assets/demo.gif)

Uma maquete de arquitetura em papelão e madeira balsa: cada estrutura
finita é um cômodo da planta baixa, cada sentença é uma cota conferida
no lugar, e os teoremas clássicos da teoria dos modelos — Łoś,
compacidade, categoricidade, tipos — são verificados por enumeração
exaustiva sobre estruturas pequenas. Todo o núcleo matemático é
escrito em **Mercury**, a linguagem lógica funcional com modos e
determinismo declarados: o compilador confere, cômodo a cômodo, que
cada predicado produz exatamente uma resposta.

![print](assets/print.png)

![gráfico](assets/grafico.svg)

## Perguntas e respostas

| Pergunta | Resposta |
|---|---|
| Tuplas do produto Z/2×Z/3×Z/5×Z/7×Z/11? | **2310** (2·3·5·7·11) |
| Classes do ultraproduto pelo ultrafiltro principal em 5? | **5 classes de 462** tuplas; o quociente é isomorfo a Z/5 |
| Conjuntos no ultrafiltro principal em 5? | **16** dos 32 subconjuntos (os que contêm 5) |
| φ₃ = ∃x (x·x=1+1) vale onde? | em Z/2 e Z/7; no ultraproduto, **falso** |
| φ₄ = 1+1+1+1+1=0 vale onde? | só em Z/5; no ultraproduto, **verdadeiro** |
| Łoś confere nas 8 fórmulas testadas? | **sim, 8/8** |
| Testemunhas de σ₃ num universo de 5? | **60** tuplas injetivas; σ₆ tem **0** |
| Modelos de {1+1=0, 1+1+1=0, 1≠0} entre Z/2…Z/12? | **0** (subtraindo, 1=0) |
| Bases de F2³, ou seja, \|GL(3,2)\|? | **168**, contado matriz a matriz (512 matrizes) |
| \|GL(4,2)\| pela fórmula ∏(2^d−2^i)? | **20160** |
| Ordem de x em GF(4) e em GF(8)? | **3** e **7** (gerador do grupo multiplicativo) |
| \|Aut(GF(4))\| e \|Aut(GF(8))\|? | **2** e **3** (potências do Frobenius) |
| 1-tipos sobre A={0,1,2} em (ℚ,<)? | **7**; a grade em [0,2] realiza 5, a estendida realiza 7 |
| Duplicador vence cadeias 6×7 em 3 rodadas de EF? | **não**; 7×8 e 7×9, **sim** (limiar 2³−1 = 7) |

## Como rodar

Requer o Mercury 22.01.8. Atenção: o pacote `mercury` dos repositórios
do Ubuntu **não** é a linguagem Mercury. Use os pacotes `.deb` oficiais
do [mercurylang.org](https://dl.mercurylang.org/deb/) para o Ubuntu
24.04 (noble), extraídos sem apt global:

```sh
mkdir -p ~/mercury-ara385/debs ~/mercury-ara385/root
cd ~/mercury-ara385/debs
for p in mercury-tools mercury-llc mercury-llc-dev mercury-gc mercury-gc-dev; do
  curl -sL -O "https://dl.mercurylang.org/deb/pool/main/m/mercury/${p}_22.01.8-1~noble_amd64.deb"
done
for d in *.deb; do dpkg-deb -x "$d" ~/mercury-ara385/root; done
```

O lançador procura o `mmc` nesta ordem: `$MMC`,
`~/mercury-ara385/root/usr/bin/mmc`, `./mercury/root/usr/bin/mmc` e
`mmc` no PATH. Na primeira execução ele compila o núcleo na grade
`asm_fast.gc` para `build/` e reutiliza o binário enquanto a fonte não
mudar.

```sh
chmod +x bin/ara385
./bin/ara385 --version
./bin/ara385 demo
./bin/ara385 los
make test
make serve   # http://127.0.0.1:3850
```

Saída real de `./bin/ara385 ultraproduto`:

```text
CÔMODO 2 — Ultraproduto finito (4,80 m × 3,60 m)
Índices I={2,3,5,7,11}, estruturas Z/p. O produto tem 2310 tuplas (2·3·5·7·11).
Ultrafiltro principal em 5: tuplas equivalentes se concordam na
coordenada de 5. Classes: 5, cada uma com 462 tuplas.
O quociente é isomorfo a Z/5 (tabelas de + e · conferidas nas
25 duplas: sim).
O ultrafiltro tem 16 conjuntos (os que contêm 5, de 32 subconjuntos) e fecha por
interseção: sim.
```

## Comandos

| Comando | O que faz |
|---|---|
| `--version` | `ARA 385 1.0.0` |
| `demo` | demonstração determinística completa (94 linhas) |
| `estruturas` | Z/n: característica, automorfismos, Z/4 contra V4 |
| `ultraproduto` | ultraproduto finito e ultrafiltro principal |
| `los` | teorema de Łoś conferido em 8 fórmulas |
| `compacidade` | compacidade finita e inconsistência finita |
| `categoricidade` | espaços sobre F2, GF(4), GF(8), ordens densas |
| `tipos` | 1-tipos sobre conjuntos de parâmetros |
| `ef [r]` | jogo de Ehrenfeucht–Fraïssé (r de 1 a 5) |
| `grafico` | SVG do limiar 2^r−1 (stdout) |
| `pagina` | página HTML da maquete (stdout) |
| `api <rota> [n]` | JSON: `resumo`, `estruturas`, `ultraproduto`, `los`, `compacidade`, `categoricidade`, `tipos`, `ef` |
| `testes` | 82 verificações internas em Mercury |
| `ajuda` | ajuda |

## Web e API

`make serve` sobe um despachante Python mínimo em **127.0.0.1:3850**
(o núcleo é todo Mercury; o despachante só repassa rotas, porque a
biblioteca padrão do Mercury não expõe um servidor HTTP simples). A
página é a planta baixa da maquete: papelão, balsa, cotas tracejadas e
cômodos nomeados, sem gradiente nem efeito de vidro.

- `GET /` — página da maquete
- `GET /api/resumo`, `/api/estruturas`, `/api/ultraproduto`, `/api/los`,
  `/api/compacidade`, `/api/categoricidade`, `/api/tipos` — JSON
- `GET /api/ef?n=3` — JSON do jogo EF (`n` de 1 a 5; fora disso, 400)
- rota desconhecida: 404; método diferente de GET: 405

Exemplo real de `GET /api/resumo`:

```json
{"projeto":"ARA 385","tema":"teoria dos modelos","linguagem":"Mercury","slogan":"A verdade, cômodo a cômodo","tuplas_produto":2310,"classes_ultraproduto":5,"tamanho_classe":462,"gl_3_2":168,"limiar_ef_3":7}
```

## A matemática, cômodo a cômodo

**Cômodo 1 — estruturas finitas.** Uma estrutura é universo mais
operações e relações interpretadas. Em Z/n, a característica é n,
os automorfismos aditivos são φ(n) e os de anel são só a identidade,
porque a imagem de 1 é forçada. Z/4 e V4=Z/2×Z/2 têm o mesmo tamanho
e são separados pela sentença ∃x (x+x≠0): em Z/4 há 2 elementos com
2x≠0, em V4 nenhum. Uma estrutura finita é determinada, a menos de
isomorfismo, por uma única sentença: o diagrama atômico completo.

**Cômodo 2 — ultraproduto finito.** Com índices {2,3,5,7,11} e
estruturas Z/p, o produto tem 2310 tuplas. O ultrafiltro principal em
5 identifica tuplas que concordam na coordenada de 5: restam 5 classes
de 462, e o quociente é isomorfo a Z/5, com as tabelas de soma e
produto conferidas nas 25 duplas. O ultrafiltro tem 16 conjuntos e o
fechamento por interseção é conferido em todas as máscaras.

**Cômodo 3 — Łoś.** O teorema de Łoś diz que o ultraproduto satisfaz
φ se, e somente se, {i : M_i ⊨ φ} pertence ao ultrafiltro. Aqui isso
vira "5 está no conjunto de índices onde φ vale", e as 8 fórmulas de
teste — de ∃x (x+x=0 ∧ x≠0), que só vale em Z/2, a ∃x (x·x+x+1=0),
que vale em Z/3 e Z/7 — conferem uma a uma.

**Cômodo 4 — compacidade finita.** σ_n afirma que há pelo menos n
elementos distintos. Num universo de 5, σ₃ tem 60 testemunhas
injetivas, σ₅ tem 120 e σ₆ tem 0. Cada subconjunto finito de
{σ₁, σ₂, …} tem modelo finito, mas a teoria inteira só tem modelo
infinito: é a compacidade em miniatura. No outro sentido, a
inconsistência também é finita: {1+1=0, 1+1+1=0, 1≠0} não tem modelo
algum, e isso se vê subtraindo as duas primeiras sentenças.

**Cômodo 5 — categoricidade.** Espaços vetoriais sobre F2 são
decididos pela dimensão: |GL(1,2)|=1, |GL(2,2)|=6 e |GL(3,2)|=168 são
contados matriz a matriz pelo determinante sobre F2, e |GL(4,2)|=20160
vem da fórmula ∏(2^d−2^i). Corpos finitos são únicos: GF(4) e GF(8)
são construídos como F2[x] módulo polinômio irredutível, x gera o
grupo multiplicativo (ordens 3 e 7) e os automorfismos são as
potências do Frobenius (2 e 3). Já a ordem densa sem extremos não tem
modelo finito — numa cadeia de 8 há 7 pares consecutivos — e a
categoricidade de (ℚ,<) é em ℵ0, pelo teorema de Cantor.

**Cômodo 6 — tipos.** Um 1-tipo sobre A é a planta de um elemento novo
em relação aos parâmetros. Só com igualdade e |A|=3 há 4 tipos, mas
num universo de 3 elementos o tipo "elemento novo" é omitido. Em
(ℚ,<) com A={0,1,2} há 7 tipos; a grade de meios inteiros em [0,2]
realiza 5 deles e a grade estendida a [−1,3] realiza os 7.

**Cômodo 7 — jogo de Ehrenfeucht–Fraïssé.** Spoiler e Duplicador
alternam escolhas entre duas cadeias; vencer r rodadas equivale a ser
indistinguível por sentenças de posto de quantificador até r. A busca
exaustiva mostra o limiar clássico: cadeias com pelo menos 2^r−1
elementos empatam. Em 3 rodadas, 6×7 é vitória do Spoiler e 7×8 e 7×9
são do Duplicador — embora σ₈ separe 7 de 8, porque equivalência
elementar entre estruturas finitas implica isomorfismo.

## Ressalvas honestas

Este agente trabalha só com casos finitos, e isso muda os teoremas:

- Sobre um conjunto finito de índices, **todo ultrafiltro é
  principal**; o ultraproduto é apenas uma cópia de um fator. O
  fenômeno clássico — ultraproduto dos Z/p com p→∞ tendo
  característica 0 — pede índice infinito e ultrafiltro não principal,
  cuja existência usa o lema de Zorn. Nada disso é simulado aqui.
- A "compacidade" mostrada é a sombra finita do teorema: satisfazer
  cada pedaço finito não garante modelo finito do todo. O teorema de
  compacidade pleno fala de modelos em geral, possivelmente infinitos.
- Categoricidade aqui é em cardinal finito (dimensão, ordem do corpo).
  A categoricidade de (ℚ,<) em ℵ0 e a dos corpos algebricamente
  fechados em cardinais não enumeráveis são enunciadas, não
  demonstradas pela maquete.
- Os tipos contados são 1-tipos sobre conjuntos finitos de parâmetros
  em teorias concretas (igualdade pura e ordem densa), não o espaço de
  Stone inteiro.

## Testes

```sh
make test
```

Roda 82 verificações internas em Mercury (conjuntos de verdade das 8
fórmulas, Łoś fórmula a fórmula, contagens do ultraproduto,
fechamento do ultrafiltro, característica, φ, GL(d,2) bruto e pela
fórmula, ordens em GF(4)/GF(8), Frobenius, pares consecutivos, jogo
EF resolvido por busca, tipos e grades) e os testes de integração da
CLI, da API e do gráfico determinístico.

## Licença

MIT — allyxzs. Veja [LICENSE](LICENSE).
