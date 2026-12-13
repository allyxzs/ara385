# Makefile do ARA 385 — Teoria dos modelos em Mercury.

.PHONY: build test demo grafico serve clean

build:
	./bin/ara385 --version

test:
	sh tests/testes.sh

demo:
	./bin/ara385 demo

grafico:
	./bin/ara385 grafico > assets/grafico.svg

serve:
	python3 src/web.py 3850

clean:
	rm -rf build
