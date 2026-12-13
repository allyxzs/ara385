#!/bin/sh
# Testes de integração do ARA 385.
set -eu
cd "$(dirname "$0")/.."
falhas=0
total=0
conferir() {
    total=$((total + 1))
    if [ "$1" = "$2" ]; then
        :
    else
        falhas=$((falhas + 1))
        echo "FALHOU: $3 (esperado [$2], obtido [$1])"
    fi
}
contem() {
    total=$((total + 1))
    case "$1" in
        *"$2"*) : ;;
        *) falhas=$((falhas + 1)); echo "FALHOU: $3 não contém [$2]" ;;
    esac
}

conferir "$(./bin/ara385 --version)" "ARA 385 1.0.0" "versão"
demo=$(./bin/ara385 demo)
contem "$demo" "produto tem 2310 tuplas" "demo ultraproduto"
contem "$demo" "Classes: 5, cada uma com 462 tuplas" "demo classes"
contem "$demo" "Conferência de Łoś nas 8 fórmulas: sim" "demo Łoś"
contem "$demo" "σ_3 tem 60 testemunhas" "demo compacidade"
contem "$demo" "|GL(3,2)|=168" "demo categoricidade"
contem "$demo" "grade de meios inteiros em [0,2] realiza 5 dos 7" "demo tipos"
contem "$demo" "cadeias 7 contra 8, r=3: Duplicador vence? sim" "demo EF"
contem "$demo" "cadeias 6 contra 7, r=3: Duplicador vence? não" "demo EF spoiler"
contem "$(./bin/ara385 estruturas)" "φ(12)=4" "estruturas"
contem "$(./bin/ara385 ultraproduto)" "16 conjuntos" "ultraproduto"
contem "$(./bin/ara385 los)" "vale em Z/p para p em {3, 7}" "los"
contem "$(./bin/ara385 compacidade)" "modelos encontrados: 0" "compacidade"
contem "$(./bin/ara385 categoricidade)" "ordem 7" "categoricidade"
contem "$(./bin/ara385 tipos)" "7 tipos" "tipos"
contem "$(./bin/ara385 ef 3)" "Limiar 2^r−1 = 7" "ef"
contem "$(./bin/ara385 api resumo)" '"linguagem":"Mercury"' "api resumo"
contem "$(./bin/ara385 api ultraproduto)" '"tuplas":2310' "api ultraproduto"
contem "$(./bin/ara385 api los)" '"vale_no_ultraproduto":[0,1,0,1,1,0,0,0]' "api los"
contem "$(./bin/ara385 api categoricidade)" '"gl_3_2":168' "api categoricidade"
contem "$(./bin/ara385 api ef 3)" '"dup_7_8_r3":true' "api ef"
contem "$(./bin/ara385 pagina)" "maquete" "página"
contem "$(./bin/ara385 ajuda)" "grafico" "ajuda"

# grafico.svg gerado pelo núcleo deve ser byte-idêntico ao versionado
./bin/ara385 grafico > build/grafico-teste.svg
total=$((total + 1))
if ! cmp -s build/grafico-teste.svg assets/grafico.svg; then
    falhas=$((falhas + 1)); echo "FALHOU: grafico.svg difere do gerado"
fi

# testes internos em Mercury (82 verificações)
./bin/ara385 testes > build/testes-teste.txt
contem "$(cat build/testes-teste.txt)" "82/82" "testes Mercury"

echo "Integração: $((total - falhas))/$total passaram"
[ "$falhas" -eq 0 ]
