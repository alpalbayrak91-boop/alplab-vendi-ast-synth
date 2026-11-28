FROM python:3.12-slim
WORKDIR /app
COPY pyproject.toml README.md LICENSE ./
COPY src ./src
RUN pip install --no-cache-dir --no-deps .
USER 65534:65534
EXPOSE 8080
CMD ["python3", "-m", "alplab_vendi_ast_synth.evomem_vas_eqsat_v32", "--pbt-trials", "1000", "--num-seeds", "2"]
