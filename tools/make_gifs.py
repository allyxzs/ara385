#!/usr/bin/env python3
"""Gera assets/demo.gif e assets/print.png (820x460) da demo real.

Estilo: maquete de arquitetura em papelão e madeira balsa — planta
baixa cotada, paredes desenhadas a nanquim, sem gradientes nem
efeitos. Os quadros revelam a saída real de `./bin/ara385 demo`.
"""
import subprocess
import sys
from pathlib import Path

from PIL import Image, ImageDraw, ImageFont

RAIZ = Path(__file__).resolve().parent.parent
LARG, ALT = 820, 460
PAPELAO = (227, 207, 163)
BALSA = (244, 232, 200)
BALSA_ESCURA = (232, 213, 174)
TINTA = (58, 46, 34)
AZUL_PLANTA = (46, 74, 98)
MADEIRA = (185, 141, 84)


def fonte(tamanho, negrito=False, mono=False):
    if mono:
        nomes = ["/usr/share/fonts/truetype/dejavu/DejaVuSansMono-Bold.ttf"
                 if negrito else
                 "/usr/share/fonts/truetype/dejavu/DejaVuSansMono.ttf"]
    else:
        nomes = ["/usr/share/fonts/truetype/dejavu/DejaVuSerif-Bold.ttf"
                 if negrito else
                 "/usr/share/fonts/truetype/dejavu/DejaVuSerif.ttf"]
    for nome in nomes:
        try:
            return ImageFont.truetype(nome, tamanho)
        except OSError:
            continue
    return ImageFont.load_default()


def planta(d, x0, y0):
    """Planta baixa miniatura: cômodos, portas em arco e cota."""
    comodos = [(0, 0, 92, 58, "ESTRUT."), (92, 0, 64, 58, "ŁOŚ"),
               (0, 58, 64, 40, "TIPOS"), (64, 58, 92, 40, "CATEG.")]
    for dx, dy, w, h, nome in comodos:
        d.rectangle([x0 + dx, y0 + dy, x0 + dx + w, y0 + dy + h],
                    fill=BALSA, outline=TINTA, width=2)
        d.text((x0 + dx + w // 2, y0 + dy + h // 2), nome,
               font=fonte(10, mono=True), fill=AZUL_PLANTA, anchor="mm")
    d.arc([x0 + 92, y0 + 30, x0 + 132, y0 + 70], 90, 180, fill=TINTA, width=2)
    d.arc([x0 + 34, y0 + 58, x0 + 74, y0 + 98], 180, 270, fill=TINTA, width=2)
    # cota superior tracejada
    for x in range(x0, x0 + 156, 8):
        d.line([x, y0 - 12, min(x + 5, x0 + 156), y0 - 12],
               fill=AZUL_PLANTA, width=1)
    d.line([x0, y0 - 17, x0, y0 - 7], fill=AZUL_PLANTA, width=1)
    d.line([x0 + 156, y0 - 17, x0 + 156, y0 - 7], fill=AZUL_PLANTA, width=1)
    d.text((x0 + 78, y0 - 24), "12,60 m", font=fonte(11, mono=True),
           fill=AZUL_PLANTA, anchor="mm")


def quadro(linhas, destaque=None):
    img = Image.new("RGB", (LARG, ALT), PAPELAO)
    d = ImageDraw.Draw(img)
    d.rectangle([14, 14, LARG - 15, ALT - 15], fill=BALSA_ESCURA,
                outline=TINTA, width=2)
    d.rectangle([22, 22, LARG - 23, ALT - 23], outline=MADEIRA, width=1)
    d.text((44, 40), "ARA 385 · TEORIA DOS MODELOS",
           font=fonte(17, negrito=True), fill=TINTA)
    d.text((44, 64), "A verdade, cômodo a cômodo — Mercury",
           font=fonte(14), fill=AZUL_PLANTA)
    planta(d, LARG - 220, 52)
    for x in range(44, LARG - 44, 8):
        d.line([x, 96, x + 5, 96], fill=AZUL_PLANTA, width=1)
    y = 112
    for i, linha in enumerate(linhas):
        if len(linha) > 104:
            linha = linha[:103] + "…"
        cor = AZUL_PLANTA if i == destaque else TINTA
        f = fonte(12, negrito=linha.startswith("CÔMODO"))
        d.text((44, y), linha, font=f, fill=cor)
        y += 22
        if y > ALT - 52:
            break
    d.text((LARG // 2, ALT - 32),
           "maquete em papelão e madeira balsa · escala 1:50 · 127.0.0.1:3850",
           font=fonte(12, mono=True), fill=AZUL_PLANTA, anchor="mm")
    return img


def main():
    demo = subprocess.run([str(RAIZ / "bin" / "ara385"), "demo"],
                          capture_output=True, text=True, check=True).stdout
    linhas = [l for l in demo.splitlines() if l.strip()]
    # print.png: primeira folha da planta (linhas iniciais da demo)
    quadro(linhas[2:16]).save(RAIZ / "assets" / "print.png")
    # demo.gif: folhas revelando os cômodos, ~15 s no total
    paginas = [linhas[i:i + 13] for i in range(0, len(linhas), 13)]
    quadros = []
    for pagina in paginas:
        for corte in range(2, len(pagina) + 1, 2):
            quadros.append(quadro(pagina[:corte], destaque=corte - 1))
        quadros.append(quadro(pagina))
    duracao = max(300, 15000 // len(quadros))
    quadros[0].save(RAIZ / "assets" / "demo.gif", save_all=True,
                    append_images=quadros[1:], duration=duracao, loop=0)
    print(f"{len(quadros)} quadros, {duracao} ms cada, "
          f"total {len(quadros) * duracao / 1000:.1f} s")
    return 0


if __name__ == "__main__":
    sys.exit(main())
